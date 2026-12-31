import FrontGrammar
set_option autoImplicit false

namespace Foundations.Machine.Front
open BitSyntax Link
open Fetch (act_eq save)

variable {I : Type}

def oneAgent : Cmd (R I) := .act fun _ i => match i with
  | .old | .hist => .push true
  | .src => .pop
  | _ => .keep

def delimiter : Cmd (R I) := .act fun v i => match i with
  | .clock => .push true
  | .src => .pop
  | .hist => save (v .src)
  | .ans => if v .src = some false ∧ (v .old).isSome = true then .keep else .push true
  | _ => .keep

def header : Cmd (R I) := .seq (.loop Sweep.marker oneAgent) delimiter

theorem agent_run (I : Type) (m : Nat) (xs h : Word) :
    Exec oneAgent (ready I m 0 (true::xs) h false)
      (ready I (m+1) 0 xs (true::h) false) 1 := by
  apply act_eq; intro i; cases i <;> rfl

theorem header_run (I : Type) (r : Nat) (xs h : Word) :
    ∃ m ys g b, Within header (ready I r 0 xs h false) (ready I m 1 ys g b)
      (2*xs.length+3) ∧ m ≤ r+xs.length ∧ shifted xs h ys g ∧
      ∀ P : Nat → Word → Prop, b = false ∧ P m ys ↔
        ∃ k zs, xs = unary k zs ∧ 0 < r+k ∧ P (r+k) zs := by
  induction xs generalizing r h with
  | nil =>
    refine ⟨r,[],h,true,⟨_,.seq (.done rfl) (n:=1) (m:=1) ?_,by simp⟩,Nat.le_refl _,rfl,?_⟩
    · apply act_eq; intro i; cases i <;> rfl
    · intro P; constructor
      · simp
      · rintro ⟨k,zs,e,_⟩; cases k <;> contradiction
  | cons x xs ih =>
    cases x with
    | false =>
      refine ⟨r,xs,false::h,decide (r=0),⟨_,.seq (.done rfl) (n:=1) (m:=1) ?_,by omega⟩,
        by omega,consumed ..,?_⟩
      · apply act_eq; intro i; cases i <;> cases r <;> rfl
      · intro P; constructor
        · rintro ⟨e,a⟩
          simp at e
          exact ⟨0,xs,rfl,by omega,a⟩
        · rintro ⟨k,zs,e,l,a⟩
          cases k with
          | succ => simp [unary] at e
          | zero =>
            have q : xs=zs := (List.cons.inj e).2
            exact ⟨by simp;omega,q.symm ▸ a⟩
    | true =>
      obtain ⟨m,ys,g,b,w,a,z,u⟩ := ih (r+1) (true::h)
      have q := loop_seq (b:=Sweep.marker) (d:=ready I r 0 (true::xs) h false)
        rfl (agent_run I r xs h).within w
      refine ⟨m,ys,g,b,q.weaken (by simp;omega),by simp;omega,(consumed ..).trans z,?_⟩
      intro P; rw [u];constructor
      · rintro ⟨k,zs,e,l,p⟩
        refine ⟨k+1,zs,by rw [unary,e],by omega,?_⟩
        rw [show r+(k+1)=r+1+k by omega];exact p
      · rintro ⟨k,zs,e,l,p⟩
        cases k with
        | zero => simp [unary] at e
        | succ k =>
          refine ⟨k,zs,(List.cons.inj e).2,by omega,?_⟩
          rw [show r+1+k=r+(k+1) by omega];exact p

theorem valid_iff (xs : Word) :
    (∃ m zs, xs = unary m zs ∧ 0 < m ∧ Forest m 1 zs) ↔
      ∃ x, Parser.parse xs = some x := by
  constructor
  · rintro ⟨m,zs,e,l,h⟩
    cases m with
    | zero => contradiction
    | succ m =>
      obtain ⟨f,ys,rfl,t⟩ := h
      change ys = [] at t
      subst ys
      exact ⟨⟨m,f⟩,(Parser.parse_iff ..).mpr e⟩
  · rintro ⟨x,e⟩
    exact ⟨x.extra+1,write x.formula [],(Parser.parse_iff ..).mp e,
      Nat.succ_pos _,x.formula,[],rfl,rfl⟩

def budget (n : Nat) := (n+1)*(34*n+33)+2*n+5

theorem parse_run (I : Type) (xs : Word) :
    ∃ m d ys g b, Within (.seq header scan) (raw xs) (ready I m d ys g b)
      (budget xs.length) ∧ m ≤ xs.length ∧ d ≤ xs.length+2 ∧
      g.reverse ++ ys = xs ∧ (good d ys b ↔ ∃ x, Parser.parse xs = some x) := by
  obtain ⟨m,zs,h,b,w,a,z,u⟩ := header_run I 0 xs []
  have k := u (fun m => Forest m 1)
  simp only [Nat.zero_add] at k a
  rw [valid_iff] at k
  have l := z.bound
  simp only [List.length_nil,Nat.zero_add] at l
  cases b with
  | true =>
    have s : Exec scan (ready I m 1 zs h true) (ready I m 1 zs h true) 1 := .done rfl
    refine ⟨m,1,zs,h,true,(w.seq s.within).weaken ?_,a,by omega,z,by rw [← k];simp [good]⟩
    unfold budget
    have p := Nat.zero_le ((xs.length+1)*(34*xs.length+33))
    omega
  | false =>
    obtain ⟨ys,g,d,b,s,o,j,e⟩ := scan_run I m 1 zs h xs.length (by omega)
    refine ⟨m,d,ys,g,b,(w.seq s).weaken ?_,a,by omega,z.trans o,by rw [← k,e];simp⟩
    unfold budget
    have p := Nat.mul_le_mul (show zs.length+1 ≤ xs.length+1 by omega)
      (show 16*xs.length+18*m+33 ≤ 34*xs.length+33 by omega)
    omega


def busy : Test (R I) := fun v =>
  (v .old).isSome || (v .clock).isSome || (v .src).isSome || (v .ans).isSome

def wipe : Cmd (R I) := .loop busy (.act fun _ i => match i with
  | .old | .clock | .src | .ans => .pop
  | _ => .keep)

def banked (I : Type) (h a : Word) : Data (R I) :=
  Sweep.mem (fun i => match i with | none => a | some _ => []) [] [] [] h [] [] [] []

theorem empty_bank (I : Type) (h : Word) : banked I h [] = ready I 0 0 [] h false := by
  funext i;cases i with
  | aux r => cases r <;> rfl
  | _ => rfl

def rewind (keep : Bool) : Cmd (R I) := .loop (live .hist) (.act fun v i => match i with
  | .hist => .pop
  | .aux none => if keep then save (v .hist) else .keep
  | _ => .keep)

def accept : Test (R I) := fun v => (v .ans).isNone && (v .clock).isNone && (v .src).isNone

def finish : Cmd (R I) := .branch accept (.seq wipe (rewind true)) (.seq wipe (rewind false))

def validate : Cmd (R I) := .seq (.seq header scan) finish

theorem idle (I : Type) (m n : Nat) (xs h : Word) (bad : Bool) :
    busy (view (ready I m n xs h bad)) = false ↔ m=0 ∧ n=0 ∧ xs=[] ∧ bad=false := by
  cases m <;> cases n <;> cases xs <;> cases bad <;> simp [busy,view,ready,tape,
    Sweep.mem,bars,Fetch.flag]

theorem wiped (I : Type) (m n : Nat) (xs h : Word) (bad : Bool) (N : Nat)
    (a : m ≤ N) (b : n ≤ N) (c : xs.length ≤ N) (u : bad = true → 0 < N) :
    Within wipe (ready I m n xs h bad) (banked I h []) (2*N+1) := by
  induction N generalizing m n xs bad with
  | zero =>
    have hm : m=0 := by omega
    have hn : n=0 := by omega
    have he : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : bad=false := by cases bad <;> simp_all
    subst m n xs bad
    rw [empty_bank]
    exact ⟨1,.done rfl,Nat.le_refl _⟩
  | succ N ih =>
    cases t : busy (view (ready I m n xs h bad)) with
    | false =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := (idle ..).mp t
      rw [empty_bank]
      exact ⟨1,.done rfl,by omega⟩
    | true =>
      obtain ⟨k,w,l⟩ := ih (m-1) (n-1) (xs.drop 1) false (by omega) (by omega)
        (by cases xs <;> simp at c ⊢ <;> omega) (by simp)
      refine ⟨_,.more (n:=1) t ?_ w,by omega⟩
      apply act_eq; intro i; cases i with
      | clock => cases n <;> rfl
      | old => cases m <;> rfl
      | src => cases xs <;> rfl
      | ans => cases bad <;> rfl
      | _ => rfl

theorem rewound (I : Type) (h a : Word) (keep : Bool) :
    Exec (rewind keep) (banked I h a)
      (banked I [] (if keep then h.reverse ++ a else a)) (2*h.length+1) := by
  induction h generalizing a with
  | nil => cases keep <;> exact .done rfl
  | cons x h ih =>
    rw [List.length_cons,show 2*(h.length+1)+1=1+(2*h.length+1)+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    cases keep with
    | true =>
      refine .more rfl ?_ (ih (x::a))
      apply act_eq; intro i; cases i with
      | aux r => cases r <;> rfl
      | _ => rfl
    | false =>
      refine .more rfl ?_ (ih a)
      apply act_eq; intro i; cases i with
      | aux r => cases r <;> rfl
      | _ => rfl

theorem accepted (I : Type) (m n : Nat) (xs h : Word) (b : Bool) :
    accept (view (ready I m n xs h b)) = true ↔ good n xs b := by
  cases n <;> cases xs <;> cases b <;> simp [accept,view,ready,tape,
    Sweep.mem,bars,Fetch.flag,good]

def checked (xs : Word) : Data (R I) :=
  match Parser.parse xs with
  | none => raw []
  | some _ => banked I [] xs

def time (n : Nat) := budget n + 4*n+9

theorem validated (I : Type) (xs : Word) :
    Within validate (raw xs) (checked (I:=I) xs) (time xs.length) := by
  obtain ⟨m,d,ys,g,b,⟨k,a,kb⟩,u,w,e,f⟩ := parse_run I xs
  have l := congrArg List.length e
  simp only [List.length_append,List.length_reverse] at l
  obtain ⟨t,z,tb⟩ := wiped I m d ys g b (xs.length+2) (by omega) w (by omega) (by omega)
  have r := (accepted I m d ys g b).trans f
  unfold checked time
  cases h : Parser.parse xs with
  | none =>
    have p : accept (view (ready I m d ys g b)) = false := by
      cases h' : accept (view (ready I m d ys g b)) with
      | false => rfl
      | true => obtain ⟨v,hv⟩ := r.mp h'; rw [h] at hv; contradiction
    have o := rewound I g [] false
    simp only [Bool.false_eq_true,if_false,empty_bank] at o
    rw [empty_bank] at z
    exact ⟨_,.seq a (.no p (.seq z o)),by omega⟩
  | some x =>
    have p := r.mpr ⟨x,h⟩
    have hy := ((accepted ..).mp p).2.2
    have o := rewound I g [] true
    rw [hy] at e
    simp only [if_true,e] at o
    exact ⟨_,.seq a (.yes p (.seq z o)),by omega⟩

end Foundations.Machine.Front

