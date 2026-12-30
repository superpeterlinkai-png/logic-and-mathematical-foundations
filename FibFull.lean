import FibUniversal
set_option autoImplicit false
namespace Foundations.FibCompletion
open Recall Recall.BForm Encoding BinaryTree Blocks FibExt
variable {H : Type} {s : Slice H} {h : H} {v : Val H} {a : BForm}

def Full (s : Slice H) (h : H) :=
  ∀ w : Nat → H, s 0 h (w 0) → (∀ t, s t (w t) (w (t+1))) → ∃ g, ∀ t, s t g (w t)

def formula : BForm :=
  let p := atom 0
  box (conj (sometimes (always p)) (always (conj (neg (box (next p))) (implies p (box p)))))

theorem shape : (scopes formula).length=3 ∧ depth formula=2 ∧ BitSyntax.extent formula=1 :=
  ⟨rfl,rfl,rfl⟩

theorem impossible (m : Memory s) (d : Full s h) : ¬dst s v formula 0 h := by
  intro e
  let A := {g // s 0 h g}
  have f (g : A) (n : Nat) : ∃ w : A, s n g.val w.val ∧ ¬v 0 (n+1) w.val := by
    have q := ((glob ..).mp (e g.val g.property).2 n (Nat.zero_le _)).1
    apply Classical.byContradiction
    intro y
    exact q (fun w l => Classical.byContradiction
      (fun b => y ⟨⟨w,FibSplit.root m g.property l⟩,l,b⟩))
  let w : Nat → A := Nat.rec ⟨h,(m.eqv 0).refl _⟩ (fun n g => (f g n).choose)
  have x (t : Nat) : s t (w t).val (w (t+1)).val ∧ ¬v 0 (t+1) (w (t+1)).val :=
    (f (w t) t).choose_spec
  obtain ⟨g,z⟩ := d (fun i => (w i).val) (w 0).property (fun i => (x i).1)
  have r := e g ((m.eqv 0).trans (w 0).property ((m.eqv 0).symm (z 0)))
  obtain ⟨t,_,u⟩ := (eventually ..).mp r.1
  have y := ((glob ..).mp r.2 (t+1) (Nat.zero_le _)).2
  exact (x t).2 ((imp ..).mp y ((glob ..).mp u _ (Nat.le_succ t)) _ (z (t+1)))

theorem binary_full (h : Path) : Full through h := by
  intro w _ d
  refine ⟨fun i => w (i+1) i,fun t i l => ?_⟩
  induction l with
  | refl => rfl
  | step p ih => exact ih.trans (d _ _ p)

abbrev Run := {g : Path // ∃ t, ∀ i, t≤i → g i=true}

def r : Slice Run := Sample.pull through Subtype.val

def base : Run := ⟨fun _ => true,0,fun _ _ => rfl⟩

def val : Val Run
  | _,0,_ => True
  | _,t+1,g => g.val t=true

theorem distinct : Distinct r :=
  fun _ _ z => Subtype.eq (funext fun i => z (i+1) i (Nat.lt_succ_self _))

theorem model : dst r val formula 0 base := by
  intro g _
  obtain ⟨t,u⟩ := g.property
  refine ⟨(eventually ..).mpr ⟨t+1,Nat.zero_le _,(glob ..).mpr ?_⟩,(glob ..).mpr ?_⟩
  · intro j l
    cases j with
    | zero => omega
    | succ j => exact u j (by omega)
  intro j _
  refine ⟨?_,(imp ..).mpr ?_⟩
  · let y : Path := fun i => if i<j then g.val i else decide (j<i)
    have b : ∃ t, ∀ i, t≤i → y i=true := by
      refine ⟨j+1,fun i d => ?_⟩
      simp [y,show ¬i<j by omega,show j<i by omega]
    intro q
    have z : y j=true := q ⟨y,b⟩ (fun i l => (if_pos l).symm)
    simp [y] at z
  intro p w e
  cases j with
  | zero => trivial
  | succ j => exact (e j (Nat.lt_succ_self _)).symm.trans p

def Gap (a : BForm) :=
  (∃ (H : Type) (s : Slice H) (v : Val H) (h : H), Memory s ∧ Distinct s ∧ dst s v a 0 h) ∧
  ∀ {H : Type} {s : Slice H} {v : Val H} {h : H}, Memory s → Full s h → ¬dst s v a 0 h

theorem exact_gap (k : Nat) :
    (∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ Gap a ∧ (scopes a).length≤k) ↔ 3≤k := by
  constructor
  · rintro ⟨a,_,_,⟨⟨_,_,_,_,m,_,e⟩,x⟩,l⟩
    apply Nat.le_of_not_lt
    intro d
    let h : Path := fun _ => true
    obtain ⟨_,q⟩ := (binary_iff (a:=a) h (by omega)).mp ⟨_,_,_,_,m,e⟩
    exact x prefix_mem (binary_full h) q
  intro d
  exact ⟨formula,shape.2.2,shape.2.1,
    ⟨⟨_,r,val,base,Sample.memory prefix_mem Subtype.val,distinct,model⟩,
      fun m u => impossible m u⟩,shape.1.symm ▸ d⟩

/-- A fixed path is chosen before quantifying the formula. -/
theorem fixed_path (h : Path) (k : Nat) :
    (∃ a, BitSyntax.extent a=1 ∧ depth a=2 ∧ FibExt.Sat a ∧
      (¬∃ v, dst through v a 0 h) ∧ (scopes a).length≤k) ↔ 3≤k := by
  constructor
  · rintro ⟨a,_,_,m,z,b⟩
    exact Nat.le_of_not_lt fun l => z ((binary_iff (a:=a) h (by omega)).mp m)
  intro d
  exact ⟨formula,shape.2.2,shape.2.1,
    ⟨_,r,val,base,Sample.memory prefix_mem Subtype.val,model⟩,
    fun ⟨_,e⟩ => impossible prefix_mem (binary_full h) e,shape.1.symm ▸ d⟩

end Foundations.FibCompletion
