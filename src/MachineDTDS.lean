import MachineFinish
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.DTDS
open Tableau Tableau.LocalCost Tableau.Bound Agency
attribute [local instance] columnEnum Enum.eqDec
variable {A I : Type} [DecidableEq A] [Enum A] {d : Holders A} {f : Formula A}

def point (x : Point d f) : Word := Keys.row x.val.2 ++ Keys.vector x.val.1

theorem length (x : Point d f) : (point x).length = width f + size (Row f) := by
  rw [point,List.length_append,Keys.row_length,Keys.vector,List.length_map]
  rfl

theorem injective (x y : Point d f) : point x = point y ↔ x=y := by
  rw [point,point,Keys.split_at ((Keys.row_length x.val.2).trans
    (Keys.row_length y.val.2).symm),Keys.row_eq,Keys.vector_injective]
  exact ⟨fun z => Subtype.eq (Prod.ext z.2 z.1),fun z => by subst y;simp⟩

theorem first_col (f : Formula A) :
    ∃ l : List (Col f), Enum.vals = ⟨f,self_part f⟩::l := by
  change ∃ l, Enum.select (fun p => p ∈ parts f) (parts f) = ⟨f,self_part f⟩::l
  have m : ∃ ps, parts f = f::ps := by cases f <;> exact ⟨_,rfl⟩
  obtain ⟨ps,e⟩ := m
  have aux : ∀ l : List (Formula A), l = f::ps →
      ∃ z, Enum.select (fun p => p ∈ parts f) l = ⟨f,self_part f⟩::z := by
    intro l hl;rw [hl,Enum.select,dif_pos (self_part f)]
    exact ⟨_,rfl⟩
  exact aux _ e

theorem head (x : Point d f) : (point x).head? = some (bitCheck x).1 := by
  have b : x.val.2.1.1 ⟨f,self_part f⟩ = (bitCheck x).1 := by
    rw [Bool.eq_iff_iff,bitCheck_iff,readBit,dif_pos (self_part f)]
  obtain ⟨l,m⟩ := first_col f
  unfold point Keys.row Keys.vector
  rw [m,List.map_cons,b];rfl

def root : Cmd (Sweep.Reg I) := .act fun v i => match i with
  | .ans => Fetch.save (v .query)
  | _ => .keep

theorem root_test (u : Data I) :
    Sweep.Tests u (point (d:=d) (f:=f)) root [] bitCheck 1 := by
  intro x c s h a
  refine ⟨1,?_,by rw [Nat.one_mul];exact Nat.le_add_left _ _⟩
  apply Fetch.act_eq;intro i;cases i <;> try rfl
  change edit (Fetch.save (point x).head?) [] = [(bitCheck x).1]
  rw [head];rfl

def list (d : Holders A) (f : Formula A) := Sweep.pack point (points d f)

theorem points_small (d : Holders A) (f : Formula A) :
    (list d f).length ≤ (TotalCost.cap f)^5 := by
  have h := TotalCost.large f
  have n := TotalCost.row_count f
  have a : width f ≤ TotalCost.cap f := by
    rw [rows] at n;exact Nat.le_trans (two_pow _) n
  have k : ∀ x : Point d f, (point x).length ≤ 2*TotalCost.cap f := by
    intro x;rw [length];omega
  have z := Sweep.packed_size point (points d f) k
  refine Nat.le_trans z (feed (TotalCost.budget d f).count ?_)
  rw [← Nat.mul_assoc]
  exact combine h (by
    rw [show 3 = 2+1 by decide,Nat.pow_succ]
    exact Nat.mul_le_mul (constCap 2 h (by decide)) (Nat.le_refl _))
    (constCap 3 h (by decide))

theorem factor {r N L : Nat} (h : 2 ≤ N) (w : L ≤ N^5) :
    Sweep.total L (N^r) ≤ N^(r+13) := by
  have a : 38*L ≤ N^11 := by
    rw [show 11=6+5 by decide,Nat.pow_add]
    exact Nat.mul_le_mul (constCap 6 h (by decide)) w
  have b : 38*L + 26 ≤ N^12 := combine h a (constCap 11 h (by decide))
  have c : N^r + (38*L + 26) ≤ N^(r+12+1) := combine h
    (boost (r+12) h (Nat.le_refl (N^r)) (by omega)) (boost (r+12) h b (by omega))
  rw [show r+12+1=r+13 by omega] at c
  unfold Sweep.total Sweep.charge
  omega

theorem time (d : Holders A) (f : Formula A) (r : Nat) {T : Nat} (le : TotalCost.cap f ≤ T) :
    2*(Sweep.total (list d f).length (T ^ r) *
      (TotalCost.machine d f (points d f)).run.2) ≤ T ^ (r+74) := by
  have h := Nat.le_trans (TotalCost.large f) le
  apply feed h
  rw [show r+73 = (r+13)+60 by omega,Nat.pow_add]
  exact Nat.mul_le_mul (factor h (Nat.le_trans (points_small d f) (Nat.pow_le_pow_left le 5)))
    (Nat.le_trans (SearchCost.Graph.run_bound (TotalCost.budget d f)) (Nat.pow_le_pow_left le 60))

theorem answer (d : Holders A) (f : Formula A) :
    (TotalCost.machine d f (points d f)).run.1 = true ↔ Sat f := by
  have h := TotalCost.correct d f
  change (TotalCost.machine d f (pointList d f).1).run.1=true ↔ Sat f at h
  rw [pointList_eq] at h
  exact h

variable {m : Nat}

/-- Prepared data consists of the original packet and a single encoded point
    list. There are no guessed answer bits, extra relations or initial clocks. -/
def aux (f : Formula (Fin m)) : Data (Option I)
  | none => BitSyntax.packet f
  | some _ => []

def prepared (d : Holders (Fin m)) (f : Formula (Fin m)) :
    Data (Sweep.Reg (Option I)) := Sweep.loaded (aux f) point (points d f) [] 0

def Retains (p : Cmd (Sweep.Reg (Option I))) (r : Nat)
    (d : Holders (Fin m)) (f : Formula (Fin m)) : Prop :=
  Sweep.Implements (aux f) point p (points d f)
    (Sweep.retain (TotalCost.machine d f (points d f))) (Keys.limit f^r)

variable [Enum I] [DecidableEq I]

theorem prepared_decision (p : Cmd (Sweep.Reg (Option I))) (r j : Nat) (e : r+74 ≤ 2^j)
    (d : Holders (Fin m)) (f : Formula (Fin m)) (hp : Retains p r d f) :
    let P := Sweep.solve p root
    ∃ t ≤ TotalCost.tower (6*(BitSyntax.packet f).length+8+j),
      let z := iter P.machine.step t (Stacks.lift (P.entry,prepared d f))
      P.machine.halt z.1=true ∧ (z.2 .ans 0 = some true ↔ Sat f) := by
  have h := Sweep.decision (aux f) point (TotalCost.machine d f (points d f)) hp
    (root_test (aux f))
  have b := Nat.le_trans (time d f r (Keys.cap_limit f))
    (TotalCost.absorb (6*(BitSyntax.packet f).length+8) e)
  dsimp only [list,TotalCost.machine,prepared] at h b ⊢
  refine ⟨_,b,h.1,?_⟩
  exact (congrArg (fun c => c = some true) h.2).to_iff.trans
    (Option.some.injEq .. |>.to_iff |>.trans (answer d f))

end Foundations.Machine.DTDS
