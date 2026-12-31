import ThreePolarity
set_option autoImplicit false
namespace Foundations.Tight.Exact
open Recall Recall.BForm BinaryTree ThreePolarity ThreeSingle

def weight (b : Bool) : List BForm → Nat
  | [] => 0
  | f::l => negCount b f + weight b l

theorem weight_append (b : Bool) (l r : List BForm) :
    weight b (l++r)=weight b l+weight b r := by
  induction l with
  | nil => simp [weight]
  | cons _ _ ih => simp [weight,ih,Nat.add_assoc]

theorem weigh (a : BForm) (b : Bool) :
    (inner b a).length = weight false (outer b a)+weight true (outer (!b) a) := by
  induction a generalizing b with
  | atom _ => rfl
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | box f _ => cases b <;> simp [inner,outer,ThreeSingle.length,weight]
  | conj f j ih jh | untilF f j ih jh =>
    rw [inner,List.length_append,ih,jh,outer,outer,weight_append,weight_append]
    omega

theorem counts (a : BForm) :
    negCount true a=(outer true a).length+weight false (outer true a)+weight true (outer false a) ∧
    negCount false a=(outer false a).length+weight false (outer false a)+weight true (outer true a) := by
  constructor
  · rw [count,weigh,Nat.add_assoc];rfl
  · rw [count,weigh,Nat.add_assoc];rfl

theorem singleton (l : List BForm) (h : l.length=1) : ∃ a, l=[a] := by
  cases l with
  | nil => cases h
  | cons x l => exact ⟨x,by rw [List.length_eq_zero.mp (show l.length=0 by simpa using h)]⟩

theorem pair (l : List BForm) (h : l.length=2) : ∃ a b, l=[a,b] := by
  cases l with
  | nil => cases h
  | cons x l =>
    obtain ⟨y,r⟩ := singleton l (Nat.succ.inj h)
    exact ⟨x,y,by rw [r]⟩

def Bare (a : BForm) := outer true a=[] ∧ outer false a=[]

theorem bare {a : BForm} (p : negCount true a=0) (q : negCount false a=0) : Bare a := by
  have c := counts a
  exact ⟨List.length_eq_zero.mp (by omega),List.length_eq_zero.mp (by omega)⟩

theorem only {a : BForm} (p : negCount true a=1) (q : negCount false a=0) :
    ∃ f, outer true a=[f] ∧ outer false a=[] ∧ Bare f := by
  have c := counts a
  have e := has_outer a true
  have d := total a true
  simp only [Bool.not_true] at e d
  obtain ⟨f,l⟩ := singleton (outer true a) (by omega)
  have r : outer false a=[] := List.length_eq_zero.mp (by omega)
  simp only [l,r,weight,List.length_nil,List.length_cons] at c
  exact ⟨f,l,r,bare (by omega) (by omega)⟩

/-- After the first negative box, there is at most one box of each sign.
    The negative request g either has no boxes, or contains the positive
    box. In the latter case f has no positive box at its outer level. -/
structure Body (f q g : BForm) : Prop where
  fp : All (· = q) (outer true f)
  fn : All (· = g) (outer false f)
  inside : (Bare g ∧ outer false q=[] ∧ All (· = g) (outer true q)) ∨
    (outer true f=[] ∧ Bare q ∧ outer false g=[] ∧ All (· = q) (outer true g))

structure Plan (a f q g : BForm) : Prop where
  body : Body f q g
  pos : outer false a=[]
  neg : All (fun r => r=f ∨ r=g) (outer true a)

theorem nil {p : BForm → Prop} {l : List BForm} (e : l=[]) : All p l := by
  rw [e]; exact fun _ b => by cases b

theorem one {q : BForm} {l : List BForm} (e : l=[q]) : All (· = q) l := by
  rw [e]; exact fun _ b => by simpa using b

theorem both (f : BForm) (p : negCount true f=1) (q : negCount false f=1) :
    ∃ a b, Body f a b := by
  have c := counts f
  have e := has_outer f true
  have t := total f true
  simp only [Bool.not_true] at e t
  by_cases l : (outer true f).length=0
  · have z := List.length_eq_zero.mp l
    obtain ⟨b,r⟩ := singleton (outer false f) (by omega)
    simp only [z,r,weight,List.length_nil,List.length_cons] at c
    obtain ⟨a,u,v,y⟩ := only (a:=b) (by omega) (by omega)
    exact ⟨a,b,nil z,one r,.inr ⟨z,y,v,one u⟩⟩
  obtain ⟨a,r⟩ := singleton (outer true f) (by omega)
  by_cases m : (outer false f).length=0
  · have z := List.length_eq_zero.mp m
    simp only [z,r,weight,List.length_nil,List.length_cons] at c
    obtain ⟨b,u,v,y⟩ := only (a:=a) (by omega) (by omega)
    exact ⟨a,b,one r,nil z,.inl ⟨y,v,one u⟩⟩
  obtain ⟨b,s⟩ := singleton (outer false f) (by omega)
  simp only [s,r,weight,List.length_nil,List.length_cons] at c
  have x : Bare a := bare (by omega) (by omega)
  have y : Bare b := bare (by omega) (by omega)
  exact ⟨a,b,one r,one s,.inl ⟨y,x.2,nil x.1⟩⟩

theorem two_outer {a f g : BForm} (z : outer false a=[])
    (y : All (fun r => r=f ∨ r=g) (outer true a))
    (p : negCount true f=1) (n : negCount false f=0) (b : Bare g) :
    ∃ q, Plan a f q g := by
  obtain ⟨q,r,l,h⟩ := only p n
  exact ⟨q,⟨one r,nil l,.inl ⟨b,h.2,nil h.1⟩⟩,z,y⟩

theorem classify_exact (a : BForm) (b : (scopes a).length ≤ 3) :
    FibExt.Admissible a ∨ negCount true a ≤ 1 ∨ ∃ f q g, Plan a f q g := by
  by_cases u : (inner false a).length = 0
  · exact .inl (.inl (negative_inner a true u))
  by_cases w : negCount true a ≤ 1
  · exact .inr (.inl w)
  have c := counts a
  have d := count a false
  have t := total a true
  have l := has_outer a true
  simp only [Bool.not_true] at t l d
  have z : outer false a = [] := List.length_eq_zero.mp (by omega)
  by_cases h : (outer true a).length = 1
  · obtain ⟨f,y⟩ := singleton (outer true a) h
    simp only [y,z,weight,List.length_nil,List.length_cons] at c
    obtain ⟨q,g,r⟩ := both f (by omega) (by omega)
    exact .inr (.inr ⟨f,q,g,r,z,fun _ k => Or.inl (one y _ k)⟩)
  obtain ⟨f,g,y⟩ := pair (outer true a) (by omega)
  simp only [y,z,weight,List.length_cons,List.length_nil] at c
  by_cases p : negCount true f=1
  · have e : All (fun r => r=f ∨ r=g) (outer true a) := by
      rw [y]; exact fun _ k => by simpa using k
    obtain ⟨q,r⟩ := two_outer z e p (by omega) (bare (by omega) (by omega))
    exact .inr (.inr ⟨f,q,g,r⟩)
  have e : All (fun r => r=g ∨ r=f) (outer true a) := by
    rw [y]; exact fun _ k => Or.symm (by simpa using k)
  obtain ⟨q,r⟩ := two_outer z e (by omega) (by omega) (bare (by omega) (by omega))
  exact .inr (.inr ⟨g,q,f,r⟩)

end Foundations.Tight.Exact
