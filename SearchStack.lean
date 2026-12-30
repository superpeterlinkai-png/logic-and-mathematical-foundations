import BreakpointSpace

set_option autoImplicit false
namespace Foundations.Breakpoint.Stack
variable {w : Nat}
abbrev Vertex (w : Nat) := Fin (2^w)

inductive Focus (w : Nat) where
  | call (depth : Fin (w+1)) (x y : Vertex w)
  | loop (depth : Fin (w+1)) (x y : Vertex w) (count : Fin (2^w+1))
  | ret (answer : Bool)

structure Wait (w : Nat) where
  depth : Fin (w+1)
  x : Vertex w
  y : Vertex w
  z : Vertex w
  right : Bool

abbrev State (w : Nat) := Focus w × List (Wait w)
variable (D : Search (Vertex w)) [DecidableRel D.edge]

/-- A transition enters one half of a bounded path, returns its answer, or
    decreases one of the two counters. Only depth zero asks for an edge. -/
def step : State w → State w
  | (.call ⟨0,_⟩ x y,l) => (.ret (decide (x=y ∨ D.edge x y)),l)
  | (.call ⟨j+1,h⟩ x y,l) => (.loop ⟨j,by omega⟩ x y (Fin.last _),l)
  | (.loop _ _ _ ⟨0,_⟩,l) => (.ret false,l)
  | (.loop j x y ⟨k+1,h⟩,l) =>
    let z : Vertex w := ⟨k,Nat.lt_of_succ_lt_succ h⟩
    (.call j x z,⟨j,x,y,z,false⟩::l)
  | (.ret b,[]) => (.ret b,[])
  | (.ret false,r::l) => (.loop r.depth r.x r.y ⟨r.z.val,Nat.lt_succ_of_lt r.z.isLt⟩,l)
  | (.ret true,r::l) =>
    if r.right then (.ret true,l) else (.call r.depth r.z r.y,{r with right:=true}::l)

/-- A finite execution. The bound applies at every intermediate state. -/
inductive Path {S : Type} (next : S → S) (ok : S → Prop) : S → S → Prop where
  | stop {a} : ok a → Path next ok a a
  | push {a b} : ok a → Path next ok (next a) b → Path next ok a b

theorem Path.trans {S : Type} {next : S → S} {ok : S → Prop} {a b c : S}
    (p : Path next ok a b) (q : Path next ok b c) : Path next ok a c := by
  induction p with
  | stop => exact q
  | push z _ ih => exact Path.push z (ih q)

abbrev Runs := Path (step D) (fun s => s.2.length ≤ w)

theorem run (x y : Vertex w) (j : Nat) (u : j ≤ w) (l : List (Wait w))
    (space : l.length+j ≤ w) :
    Runs D (.call ⟨j,Nat.lt_succ_of_le u⟩ x y,l) (.ret (D.reach j x y),l) := by
  induction j generalizing x y l with
  | zero => exact Path.push (by dsimp;omega) (Path.stop (show l.length≤w by omega))
  | succ j ih =>
    let d : Fin (w+1) := ⟨j,by omega⟩
    have cap : l.length ≤ w := by omega
    let test := fun z => if D.reach j x z then D.reach j z y else false
    have loop (n : Nat) (h : n < 2^w+1) :
        Runs D (.loop d x y ⟨n,h⟩,l) (.ret (below test n),l) := by
      induction n with
      | zero => exact Path.push cap (Path.stop cap)
      | succ n prev =>
        let z : Vertex w := ⟨n,Nat.lt_of_succ_lt_succ h⟩
        let back := fun b => (⟨d,x,y,z,b⟩ : Wait w)::l
        have a : (back false).length+(j:Nat) ≤ w := by dsimp [back];omega
        have b : (back true).length ≤ w := by dsimp [back];omega
        have retry := prev (Nat.lt_succ_of_lt z.isLt)
        refine Path.push cap ((ih x z (by omega) (back false) a).trans ?_)
        rw [below,dif_pos z.isLt]
        change Runs D _ (.ret (if (if D.reach j x z then D.reach j z y else false)
          then true else below test n),l)
        cases D.reach j x z with
        | false => exact Path.push b retry
        | true =>
          refine Path.push b ((ih z y (by omega) (back true) a).trans ?_)
          cases D.reach j z y with
          | false => exact Path.push b retry
          | true => exact Path.push b (Path.stop cap)
    exact Path.push cap (loop (2^w) (Nat.lt_succ_self _))

theorem execute (x y : Vertex w) :
    Runs D (.call (Fin.last w) x y,[]) (.ret (D.reach w x y),[]) :=
  run D x y w (Nat.le_refl _) [] (by simp)

end Foundations.Breakpoint.Stack
