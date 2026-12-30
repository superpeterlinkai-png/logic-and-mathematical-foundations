import SearchOuter
import SearchStore
import LassoStorage

set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Breakpoint.Engine
open Stack
variable {w : Nat}

abbrev State (w : Nat) := Outer.State w × Option (Stack.State w)

def dump (s : State w) :=
  Outer.encode s.1 ++ (s.2.map code).getD []

theorem nonempty_code (s : Stack.State w) : code s ≠ [] := by
  rcases s with ⟨q,l⟩
  cases q <;> simp [code]

theorem faithful (s t : State w) : dump s=dump t ↔ s=t := by
  unfold dump
  rw [Bits.split ((Outer.length _).trans (Outer.length _).symm),Outer.inj]
  rcases s with ⟨u,a⟩
  rcases t with ⟨v,b⟩
  cases a <;> cases b <;> simp [code_inj,nonempty_code,Ne.symm (nonempty_code _)]

def ok (s : State w) := (dump s).length ≤ (w+2)*frame w

theorem idle (u : Outer.State w) : ok (u,none) := by
  unfold ok dump
  simp only [List.length_append,Outer.length,Option.map_none,Option.getD_none,List.length_nil]
  rw [Nat.succ_mul]
  change Outer.bits w+0 ≤ _
  have h := Outer.fits (w:=w)
  exact Nat.le_trans h (Nat.le_add_left _ _)

theorem busy (u : Outer.State w) (s : Stack.State w) (e : s.2.length≤w) :
    ok (u,some s) := by
  unfold ok dump
  rw [List.length_append,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (fits s e) (by rw [Outer.length];exact Outer.fits)

variable (D : Search (Vertex w)) [DecidableRel D.edge] [DecidablePred D.start]
    [DecidablePred D.first] [DecidablePred D.second]

def step : State w → State w
  | (u,none) =>
    match Outer.query u with
    | .path x y => (u,some (.call (Fin.last w) x y,[]))
    | _ => (Outer.step D u,none)
  | (u,some (.ret b,[])) => (Outer.stepWith u b,none)
  | (u,some s) => (u,some (Stack.step D s))

theorem lift (u : Outer.State w) {s t : Stack.State w} (a : Runs D s t) :
    Path (step D) ok (u,some s) (u,some t) := by
  induction a with
  | stop h => exact .stop (busy _ _ h)
  | @push s t h _ ih =>
    rcases s with ⟨q,l⟩
    cases q with
    | ret b =>
      cases l with
      | nil => cases b <;> exact ih
      | cons => exact .push (busy _ _ h) ih
    | _ => exact .push (busy _ _ h) ih

theorem simulate (u : Outer.State w) :
    Path (step D) ok (u,none) (Outer.step D u,none) := by
  refine .push (idle _) ?_
  simp only [step]
  cases h : Outer.query u with
  | path x y =>
    refine (lift D u (execute D x y)).trans ?_
    rw [Outer.step,h,Outer.eval]
    exact .push (busy _ _ (Nat.zero_le _)) (.stop (idle _))
  | _ => exact .stop (idle _)

theorem many (u : Outer.State w) (n : Nat) :
    Path (step D) ok (u,none) (Outer.run D n u,none) := by
  induction n generalizing u with
  | zero => exact .stop (idle _)
  | succ n ih => exact (simulate D u).trans (ih _)

def Done (D : Search (Vertex w)) [DecidableRel D.edge] [DecidablePred D.start]
    [DecidablePred D.first] [DecidablePred D.second] (b : Bool) :=
  ∃ u : Outer.State w, Outer.query u = .stop b ∧
    Path (step D) ok (Outer.initial w,none) (u,none)

theorem halts : Done D D.check := by
  obtain ⟨n,_,e⟩ := Outer.run_check D
  exact ⟨_,e,many D _ n⟩

theorem PathEnds {S : Type} {f : S → S} {valid : S → Prop} {x y z : S}
    (a : Path f valid x y) (b : Path f valid x z) (u : f y=y) (v : f z=z) : y=z := by
  have fix {p q : S} (e : f p=p) (h : Path f valid p q) : p=q := by
    induction h with
    | stop => rfl
    | push _ _ ih =>
      rw [e] at ih
      exact ih e
  induction a generalizing z with
  | stop => exact fix u b
  | push _ r ih =>
    cases b with
    | stop =>
      rw [v] at r
      exact (fix v r).symm
    | push _ k => exact ih k u v

theorem terminal {u : Outer.State w} {b : Bool} (h : Outer.query u = .stop b) :
    step D (u,none) = (u,none) := by
  simp only [step,h,Outer.stopped D u b h]

theorem unique {a b : Bool} (p : Done D a) (q : Done D b) : a=b := by
  obtain ⟨x,h,e⟩ := p
  obtain ⟨y,k,g⟩ := q
  have d : x=y := congrArg Prod.fst (PathEnds e g (terminal D h) (terminal D k))
  subst y
  exact Outer.Query.stop.inj (h.symm.trans k)

theorem decides (b : Bool) : Done D b ↔ D.check=b := by
  exact ⟨fun q => unique D (halts D) q,fun h => h ▸ halts D⟩

end Foundations.Breakpoint.Engine
