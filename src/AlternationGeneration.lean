import AlternationAddress
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Alternation
open Tableau TurnOrder.Challenge Tape Meter Encoding

variable {A B : Type} {n r : Nat}

theorem Cases.emit_bound (f : A → Expr B) (s : Cases A n) (idx : Fin n → B)
    {bound : Nat} (h : ∀ a, (f a).weight ≤ bound) :
    (Cases.emit f s idx).weight ≤ Tape.budget n bound := by
  unfold Tape.budget
  induction s with
  | last a => simpa [Cases.emit] using h a
  | @more i a s ih =>
    have e := ih (fun i => idx i.succ)
    have q := h a
    rw [Cases.emit,cond_size,Expr.weight,Nat.succ_mul i]
    omega

namespace Fixed
variable (F : Fixed n)

theorem data_size (x : List Bool) : (F.data x).length ≤ x.length+1 := by
  cases x <;> simp [data] <;> omega

def sourceBound (n m r : Nat) :=
  let b := Tape.budget n 6
  b + m*(b+20+6*r) + Tape.budget n (22+6*r) + Tape.budget n b +
    Tape.budget n (Tape.budget n 22) + b + (r+(n+1)) + 1 + r + 1

theorem source_poly (n : Nat) {p : Nat → Nat} (hp : IsPoly p) :
    IsPoly (fun m => sourceBound n (m+1) (p m)) := by
  have e (m : Nat) : sourceBound n (m+1) (p m) = sourceBound n 0 0 +
      (m+1)*(Tape.budget n 6 + 20 + 6*p m) + (8 + n*6)*p m := by
    simp only [sourceBound,Tape.budget,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc]
    omega
  conv => arg 1;ext m;rw [e]
  exact .add (.add (.const (sourceBound n 0 0)) (.mul (.add .id (.const 1))
    (.add (.const (Tape.budget n 6+20)) (.mul (.const 6) hp)))) (.mul (.const (8+n*6)) hp)

theorem source_bound (x : List Bool) (r : Nat) :
    (F.input r x).length ≤ sourceBound n (x.length+1) r := by
  have i : (F.arena r x).initial.weight ≤ Tape.budget n 6 +
      (F.data x).length*(Tape.budget n 6+20+6*r) :=
    word_size _ _ _ _ _ _ (fun _ => Cases.emit_bound _ _ _ (fun _ => const_size _ _))
  have m := Nat.mul_le_mul_right (Tape.budget n 6+20+6*r) (F.data_size x)
  have c : (F.arena r x).cell.weight ≤ Tape.budget n (22+6*r) := by
    apply Cases.emit_bound
    intro t
    have a := lit_size (addr (address n r) 0 r) t.1
    have b := lit_size (ones (address n r) r) t.2.1
    have d := const_size (fallback n r) t.2.2
    have l := addr_size (address n r) 0 r
    have h := ones_size (address n r) r
    rw [checkCell,Expr.weight,Expr.weight]
    omega
  have s : (F.arena r x).across.weight ≤ Tape.budget n (Tape.budget n 6) :=
    Cases.emit_bound _ _ _ (fun _ => Cases.emit_bound _ _ _ (fun _ => const_size _ _))
  have v : (F.arena r x).update.weight ≤ Tape.budget n (Tape.budget n 22) := by
    apply Cases.emit_bound
    intro u
    apply Cases.emit_bound
    intro t
    let b : Bits n r ⊕ Bits n r ⊕ Fin 1 := .inl (fallback n r)
    have z := const_size b t.1
    have q := const_size b t.2
    dsimp only [b] at z q
    rw [checkStep,cond_size,Expr.weight]
    omega
  have g : (F.arena r x).target.weight ≤ Tape.budget n 6 :=
    Cases.emit_bound _ _ _ (fun _ => const_size _ _)
  simp only [Input.length,input,Arena.weight,sourceBound]
  omega

def cell (n r : Nat) (u : Bool × Bool × Bool) : Expr (Bits n r) :=
  .both (lit (Print.zeros (address n r) r) u.1)
    (.both (lit (ones (address n r) r) u.2.1) (constE (fallback n r) u.2.2))

theorem cell_eq (n r : Nat) : cell n r = checkCell n r := by
  funext t
  rw [cell,checkCell,Print.zeros_eq]

def build (r : Nat) (x : List Bool) : Run (Input (r+(n+1)) 1 r) :=
  let first := Print.word (address n r) r F.blank (initial r) 0 (F.data x)
  let out : Arena (r+(n+1)) 1 :=
    { initial := first.1
      cell := Cases.emit (cell n r) F.cells (slot r)
      across := Cases.emit
        (fun u => Cases.emit (constE (.inl (fallback n r))) u (fun i => .inr (slot r i)))
        F.across (fun i => .inl (slot r i))
      update := Cases.emit
        (fun u => Cases.emit (checkStep n r) u (fun i => .inr (.inl (slot r i))))
        F.update (fun i => .inl (slot r i))
      target := Cases.emit (constE (fallback n r)) F.target (slot r) }
  (⟨out,fallback n r,position n⟩,first.2)

def prep (m r : Nat) := 1+(m+1)*(Print.addressCost (m+1) r+1)

theorem build_eq (r : Nat) (x : List Bool) :
    (F.build r x).1=F.input r x ∧ (F.build r x).2 ≤ prep x.length r := by
  have z := Print.word_ok (address n r) r F.blank (initial r) (x.length+1) 0 (F.data x)
    (by rw [Nat.zero_add];exact F.data_size x)
  constructor
  · simp only [build,z.1,cell_eq];rfl
  · exact Nat.le_trans z.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (F.data_size x)) _)

end Fixed

theorem spec_poly : IsPoly Input.specBound :=
  .add (.add (.add (.mul .id (.add (.const 15) (.mul (.const 4) .id))) (.const 127))
    (.mul (.const 87) .id)) (.mul .id (.add (.const 52) (.mul (.const 8) .id)))

def visits {k r : Nat} (D : Input k 1 r) :=
  D.length + size D.output + 2*nodes (Three.main D.output) + 2*nodes (Three.full D.output) +
    (Three.bits D).length

def visitsBound (s : Nat) :=
  s + Input.specBound s + 2*Input.bound s + 2*(13*Input.bound s+400) + Three.cap s

theorem visits_poly : IsPoly visitsBound :=
  .add (.add (.add (.add .id spec_poly) (.mul (.const 2) IsPoly.input_bound))
    (.mul (.const 2) (.add (.mul (.const 13) IsPoly.input_bound) (.const 400)))) cap_poly

theorem visits_bound {k r s : Nat} (D : Input k 1 r) (h : D.length ≤ s) :
    visits D ≤ visitsBound s := by
  have a := Nat.le_trans D.output_size (spec_poly.mono h)
  have b := Nat.le_trans D.target_size.2 (IsPoly.input_bound.mono h)
  have c := (Three.main_bound D.output).2
  have d := (Three.node_bound D.output).2
  have e := Three.bit_bound D h
  unfold Input.target at b
  unfold visits visitsBound
  omega

/-- Pure finite data. The generated map has no function-valued parameters. -/
structure Generator where
  exponent : Arithmetic
  symbols : Nat
  tables : Fixed symbols

namespace Generator
variable (G : Generator)

def arena (x : List Bool) := G.tables.input (G.exponent.width x) x

def form (x : List Bool) := Three.full (G.arena x).output
def path (x : List Bool) := Three.path (G.arena x).output

/-- Counts unary polynomial evaluation, input-address work, input
    traversals, and constructor occurrences at the translation stages. -/
def generate (x : List Bool) : Run (List Bool) :=
  let z := Arithmetic.run (x.map (fun _ => ())) G.exponent
  let d := G.tables.build (z.1.length+x.length+2) x
  (Three.bits d.1,z.2+d.2+3*(x.length+1)+visits d.1)

def source (m : Nat) := Fixed.sourceBound G.symbols (m+1) (radius G.exponent.value m)

def limit (m : Nat) :=
  G.exponent.cost m + Fixed.prep m (radius G.exponent.value m) +
    3*(m+1) + visitsBound (G.source m)

theorem source_poly : IsPoly G.source :=
  Fixed.source_poly G.symbols (radius_poly G.exponent.polynomial)

theorem limit_poly : IsPoly G.limit := by
  have a : IsPoly (fun m => m+1) := .add .id (.const 1)
  have r := radius_poly G.exponent.polynomial
  have d : IsPoly (fun m => Print.addressCost (m+1) (radius G.exponent.value m)) :=
    .add (.const 1) (.mul r (.add (.mul (.add r (.const 1)) (.add a (.const 2))) (.const 1)))
  have b : IsPoly (fun m => Fixed.prep m (radius G.exponent.value m)) :=
    .add (.const 1) (.mul a (.add d (.const 1)))
  exact .add (.add (.add G.exponent.cost_poly b) (.mul (.const 3) a))
    (visits_poly.comp G.source_poly)

theorem emitted (x : List Bool) :
    (G.generate x).1=Three.bits (G.arena x) ∧ (G.generate x).2 ≤ G.limit x.length := by
  have z := G.tables.build_eq (G.exponent.width x) x
  have e : (Arithmetic.run (x.map (fun _ => ())) G.exponent).2=G.exponent.cost x.length :=
    by rw [(Arithmetic.evaluated ..).2,List.length_map]
  have h : (G.arena x).length ≤ G.source x.length := by
    unfold arena source
    rw [Arithmetic.width_eq]
    exact G.tables.source_bound _ _
  have u : (G.tables.build (G.exponent.width x) x).2 ≤
      Fixed.prep x.length (radius G.exponent.value x.length) := by
    rw [← Arithmetic.width_eq]
    exact z.2
  constructor
  · exact congrArg (fun d => Three.bits d) z.1
  · change (Arithmetic.run (x.map (fun _ => ())) G.exponent).2 +
      (G.tables.build (G.exponent.width x) x).2 + 3*(x.length+1) +
      visits (G.tables.build (G.exponent.width x) x).1 ≤ _
    rw [e,z.1]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left u _) _)
      (visits_bound _ h)

theorem length (x : List Bool) : (G.generate x).1.length ≤ G.limit x.length := by
  have e := G.emitted x
  rw [e.1]
  have h : (G.arena x).length ≤ G.source x.length := by
    unfold arena source
    rw [Arithmetic.width_eq]
    exact G.tables.source_bound _ _
  have b := Three.bit_bound _ h
  unfold limit visitsBound
  omega

end Generator
variable {Q Γ : Type} {p : Nat → Nat} {L : Language}

namespace Program
variable (M : Program Q Γ) [Enum Q] [Enum Γ] [DecidableEq Q] [DecidableEq Γ]

def generator (a : Arithmetic) : Generator := ⟨a,M.count,M.freeze⟩

theorem arena_eq (a : Arithmetic) (x : List Bool) :
    (M.generator a).arena x =
      M.instanceFor false x (a.width x) := M.frozen _ _

theorem generated (a : Arithmetic) (h : Decides M a.value L) (x : List Bool) :
    ReductionAt (L x) ((M.generator a).form x) ((M.generator a).path x)
      (((M.generator a).generate x).1) ((M.generator a).limit x.length) := by
  let G := M.generator a
  have e : (G.arena x).Wins ↔ L x=false := by
    change ((M.generator a).arena x).Wins ↔ _
    rw [arena_eq]
    exact (Iff.of_eq (congrArg (fun r => (M.instanceFor false x r).Wins)
      (a.width_eq x))).trans (M.rows_iff h false x)
  have t := from_input (G.arena x) _ _ e (Nat.le_refl _)
  have s : (G.generate x).1=Three.bits (G.arena x) := (G.emitted x).1
  have d : (Three.bits (G.arena x)).length ≤ G.limit x.length := by
    rw [← s]
    exact G.length _
  change ReductionAt _ _ _ (G.generate x).1 (G.limit x.length)
  rw [s]
  exact ⟨t.full,t.letters,t.scopesFull,t.scopesBody,t.scopesTree,t.systems,t.tree,
    t.packet,t.answer,d,Nat.le_trans (Pipeline.specification _).2 (TotalCost.mono (by omega))⟩

end Program

theorem finite_lower (h : DoubleTime L) :
    ∃ G : Generator, IsPoly G.limit ∧ ∀ x,
      (G.generate x).2 ≤ G.limit x.length ∧
      ReductionAt (L x) (G.form x) (G.path x) (G.generate x).1 (G.limit x.length) := by
  obtain ⟨Q,Γ,eq,eg,dq,dg,M,p,hp,d⟩ := h
  obtain ⟨a,rfl⟩ := Arithmetic.reify hp
  exact ⟨M.generator a,Generator.limit_poly _,fun x =>
    ⟨(Generator.emitted _ x).2,M.generated a d x⟩⟩

end Foundations.Alternation
