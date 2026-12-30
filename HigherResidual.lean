import HigherFour
/-!
# What is still required on the third exit

Choose a negative occurrence with no negative occurrence in its argument.
On its exit the inherited obligations can come from that argument or from
the argument of any positive occurrence. A positive occurrence enclosing
a negative one may itself be omitted if it has no positive ancestor.
-/
set_option autoImplicit false
namespace Foundations.Higher
open Recall Recall.BForm ThreeSingle ThreePolarity
variable {a f g : BForm} {l : List BForm} {b : Bool}

def Leaf (f : BForm) := demand false f=[]

def trim : Bool → BForm → List BForm
  | _,atom _ => []
  | b,neg a => trim (!b) a
  | b,next a => trim b a
  | b,conj a f | b,untilF a f => trim b a ++ trim b f
  | b,box a => if b then
      (if demand true a=[] then a::demand false a else demand false a)
    else trim false a

theorem disjoin {L M : List BForm} (m : a∈L++M) : a∈L ∨ a∈M := by
  induction L with
  | nil => exact .inr m
  | cons _ _ ih =>
    cases m with
    | head => exact .inl (.head _)
    | tail _ p => exact (ih p).imp_left (.tail _)

theorem terminal (a : BForm) (b : Bool) (e : demand b a ≠ []) :
    ∃ f ∈ demand b a, Leaf f := by
  induction a generalizing b with
  | atom _ => exact False.elim (e rfl)
  | neg _ ih => exact ih _ e
  | next _ ih => exact ih _ e
  | conj f g ih jh | untilF f g ih jh =>
    rw [demand] at e ⊢
    by_cases d : demand b f=[]
    · rw [d,List.nil_append] at e ⊢;exact jh b e
    obtain ⟨x,p,u⟩ := ih b d
    exact ⟨x,List.mem_append_of_mem_left _ p,u⟩
  | box f ih =>
    cases b with
    | true => exact ih _ e
    | false =>
      by_cases d : demand false f=[]
      · exact ⟨f,.head _,d⟩
      obtain ⟨x,p,u⟩ := ih false d
      exact ⟨x,.tail _ p,u⟩

theorem inherit (a : BForm) (b : Bool) :
    (∀ f ∈ demand (!b) a, All (· ∈ trim b a) (demand false f)) ∧
    (∀ f ∈ demand b a, Leaf f → All (· ∈ trim b a) (demand true f)) ∧
    All (· ∈ demand (!b) a) (trim b a) ∧
    (trim b a).length ≤ (demand (!b) a).length ∧
    ((demand (!b) a).length ≤ (trim b a).length →
      ∀ f ∈ demand (!b) a, demand true f=[]) ∧
    (demand b a=[] → trim b a=demand (!b) a) := by
  induction a generalizing b with
  | atom _ =>
    exact ⟨(fun _ k => by cases k),(fun _ k => by cases k),(fun _ k => by cases k),
      Nat.le_refl _,(fun _ _ k => by cases k),fun _ => rfl⟩
  | neg _ ih => exact ih (!b)
  | next _ ih => exact ih b
  | conj a f ih jh | untilF a f ih jh =>
    obtain ⟨p,q,r,k,u,d⟩ := ih b
    obtain ⟨p',q',r',k',u',d'⟩ := jh b
    simp only [demand,trim,List.length_append]
    refine ⟨?_,?_,?_,by omega,?_,?_⟩
    · intro g m y j
      rcases disjoin m with l|l
      · exact List.mem_append_of_mem_left _ (p g l y j)
      exact List.mem_append_of_mem_right _ (p' g l y j)
    · intro g m z y j
      rcases disjoin m with l|l
      · exact List.mem_append_of_mem_left _ (q g l z y j)
      exact List.mem_append_of_mem_right _ (q' g l z y j)
    · intro g m
      rcases disjoin m with l|l
      · exact List.mem_append_of_mem_left _ (r g l)
      exact List.mem_append_of_mem_right _ (r' g l)
    · intro x g m
      rcases disjoin m with l|l
      · exact u (by omega) g l
      exact u' (by omega) g l
    · intro z
      have h := congrArg List.length z
      rw [List.length_append,List.length_nil] at h
      rw [d (List.length_eq_zero.mp (by omega)),d' (List.length_eq_zero.mp (by omega))]
  | box f ih =>
    cases b with
    | false =>
      obtain ⟨p,q,r,k,u,d⟩ := ih false
      refine ⟨p,?_,r,k,u,fun h => by cases h⟩
      intro x m z
      rcases List.mem_cons.mp m with eq|l
      · subst x
        rw [trim,d z]
        exact fun _ h => h
      exact q _ l z
    | true =>
      obtain ⟨p,q,r,_,u,d⟩ := ih true
      have pos : ∀ g ∈ demand false f, g ∈ trim true (box f) := by
        intro g h
        rw [trim,if_pos rfl]
        split
        · exact .tail _ h
        exact h
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro g h i e
        rcases List.mem_cons.mp h with eq|l
        · subst g;exact pos i e
        exact pos i (r i (p g l i e))
      · exact fun g h z i e => pos i (r i (q g h z i e))
      · intro g h
        rw [trim,if_pos rfl] at h
        split at h
        · exact h
        exact .tail _ h
      · by_cases e : demand true f=[] <;> simp [demand,trim,e] <;> omega
      · intro k g h
        by_cases e : demand true f=[]
        · rcases List.mem_cons.mp h with eq|l
          · exact eq.symm ▸ e
          exact u (by rw [d e];exact Nat.le_refl _) g l
        simp [demand,trim,e] at k;omega
      · intro z
        change demand true f=[] at z
        exact if_pos z

def Covers (P N : List BForm) (b : Bool) (a : BForm) :=
  All (· ∈ P) (demand (!b) a) ∧ All (· ∈ N) (demand b a)

/-- On the chosen exit either no negative scope or at most one positive
    scope needs to be handled locally. -/
theorem residual (p : (demand false a).length≤2) (l : f ∈ demand true a) (e : Leaf f) :
    ∃ P N, (P.length≤1 ∨ N.length≤1) ∧ Covers P N false f ∧
      (∀ g ∈ demand false a, Covers P N true g) := by
  obtain ⟨x,y,_,_,u,_⟩ := inherit a true
  let P := trim true a
  have f' (N : List BForm) : Covers P N false f := by
    refine ⟨y _ l e,?_⟩
    rw [show demand false f=[] from e]
    exact fun _ h => by cases h
  by_cases b : P.length≤1
  · let N := ((demand false a).map (demand true)).join
    refine ⟨P,N,.inl b,f' N,fun g h => ⟨x _ h,?_⟩⟩
    exact fun _ t => FoundationsCheck.stack_mem (List.mem_map_of_mem _ h) t
  refine ⟨P,[],.inr (Nat.zero_le _),f' [],fun g h => ⟨x _ h,?_⟩⟩
  have d : (demand false a).length ≤ (trim true a).length := by
    change ¬(trim true a).length≤1 at b
    omega
  rw [u d g h]
  exact fun _ j => j

theorem two_more (e : f∈l) (b : l.length≤3) :
    ∃ x y, All (fun g => g=x ∨ g=y ∨ g=f) l := by
  suffices ∃ L : List BForm, L.length+1=l.length ∧ All (fun g => g ∈ L ∨ g=f) l by
    obtain ⟨L,j,k⟩ := this
    obtain ⟨x,y,h⟩ := at_most_two L (by omega)
    exact ⟨x,y,fun g p => (k g p).elim (fun d => (h g d).imp_right Or.inl)
      (fun z => Or.inr (Or.inr z))⟩
  clear b
  induction e with
  | head => exact ⟨_,rfl,fun _ d => (List.mem_cons.mp d).symm⟩
  | @tail a l _ ih =>
    obtain ⟨L,j,k⟩ := ih
    refine ⟨a::L,by simp only [List.length_cons];omega,fun g p => ?_⟩
    rcases List.mem_cons.mp p with rfl|h
    · exact .inl (.head _)
    exact (k g h).imp_left (List.Mem.tail _)

end Foundations.Higher
