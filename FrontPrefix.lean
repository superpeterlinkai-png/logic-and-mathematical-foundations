import FrontPacket
set_option autoImplicit false
namespace Foundations.Machine.Front
open BitSyntax Agency Tableau Link
variable {m : Nat}

theorem unary_cat (k : Nat) (xs : Word) : unary k xs = unary k [] ++ xs := by
  induction k <;> simp [unary, *]

theorem put_cat (k : Nat) (xs : Word) : put k xs = put k [] ++ xs := by
  induction k using Nat.strongInductionOn with
  | ind k ih =>
    conv => lhs; rw [put]
    conv => rhs; lhs; rw [put]
    split
    · rfl
    · rw [ih (k/2) (Nat.div_lt_self (by omega) (by decide : 1<2))];rfl

theorem write_cat (f : Formula (Fin m)) (xs : Word) : write f xs = Keys.key f ++ xs := by
  induction f generalizing xs with
  | atom a => rw [write,put_cat];rfl
  | neg f ih | next f ih => rw [write,ih];rfl
  | both f g ih jh | untilF f g ih jh =>
    simp only [Keys.key,write]
    rw [ih,ih (write g []),jh,← List.append_assoc];rfl
  | modal a f ih =>
    simp only [Keys.key,write]
    rw [put_cat,put_cat _ (write f []),ih,← List.append_assoc];rfl

theorem split_history {u x y h g : Word} (z : shifted x h y g) (e : x = u ++ y) :
    g = u.reverse ++ h := by
  unfold shifted at z
  rw [e,← List.append_assoc] at z
  have q := List.append_cancel_right z
  simpa using congrArg List.reverse q

theorem field_hit (I : Type) (m n k : Nat) (xs h : Word) (modal : Bool)
    (l : modal = true → k < 2*m+2) :
    Within (field modal) (ready I m n (put k xs) h false)
      (ready I m n xs ((put k []).reverse ++ h) false)
      (16*(put k xs).length+18*m+28) := by
  obtain ⟨ys,g,b,w,a,_,r⟩ := field_run I m n (put k xs) h modal
  obtain ⟨rfl,rfl⟩ := (r (fun z => z=xs)).mpr ⟨k,xs,rfl,l,rfl⟩
  rw [split_history a (put_cat ..)] at w
  exact w

theorem tree_hit (I : Type) (m n j k p d t : Nat) (xs ys h g : Word)
    (a : j < k) (e : k+p=6)
    (w : Within (body (j+p)) (ready I m (n+1) xs ((unary j []).reverse ++ h) false)
      (ready I m d ys g false) t) :
    Within (tree k) (ready I m (n+1) (unary j xs) h false)
      (ready I m d ys g false) (4*(j+1)+t) := by
  induction j generalizing k p h with
  | zero =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [show 0+p=5-k by omega] at w
      obtain ⟨_,z,l⟩ := w
      exact ⟨_,.yes rfl (.no rfl (.seq (taken ..) z)),by omega⟩
  | succ j ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      simp only [unary,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] at w
      rw [show j+1+p=j+(p+1) by omega] at w
      obtain ⟨_,z,l⟩ := ih k (p+1) (true::h) (by omega) (by omega) w
      exact ⟨_,.yes rfl (.yes rfl (.seq (taken ..) z)),by omega⟩

def arity : Formula (Fin m) → Nat
  | .atom _ => 0
  | .both _ _ | .untilF _ _ => 2
  | _ => 1

def token : Formula (Fin m) → Word
  | .atom a => unary 0 (put a [])
  | .neg _ => unary 1 []
  | .both _ _ => unary 2 []
  | .modal a _ => unary 3 (put (mode a) [])
  | .next _ => unary 4 []
  | .untilF _ _ => unary 5 []

def rest : Formula (Fin m) → Word → Word
  | .atom _,xs => xs
  | .neg f,xs | .modal _ f,xs | .next f,xs => write f xs
  | .both f g,xs | .untilF f g,xs => write f (write g xs)

theorem token_cat (f : Formula (Fin m)) (xs : Word) :
    write f xs = token f ++ rest f xs := by
  cases f <;> simp only [write,token,rest] <;> try rfl
  all_goals rw [put_cat];rfl

theorem token_length (f : Formula (Fin m)) (xs : Word) :
    (write f xs).length = (token f).length + (rest f xs).length := by
  rw [token_cat,List.length_append]

theorem peel (I : Type) (n : Nat) (f : Formula (Fin m)) (xs h : Word) :
    Within (tree 6) (ready I m (n+1) (write f xs) h false)
      (ready I m (n+arity f) (rest f xs) ((token f).reverse ++ h) false)
      (16*(write f xs).length+18*m+60) := by
  cases f with
  | atom k =>
    have a := adjusted I m n (put k xs) ((unary 0 []).reverse ++ h) .pop n rfl
    have b := field_hit I m n k xs ((unary 0 []).reverse ++ h) false (by simp)
    have z := tree_hit I m n 0 6 0 n _ (put k xs) xs h _ (by decide) rfl (a.within.seq b)
    simp only [token]
    rw [unary_cat,List.reverse_append,List.append_assoc]
    exact z.weaken (by rw [write,unary_length];omega)
  | modal a f =>
    have b := field_hit I m (n+1) (mode a) (write f xs) ((unary 3 []).reverse ++ h)
      true (fun _ => Nat.lt_succ_of_le (mode_bound a))
    have z := tree_hit I m n 3 6 0 (n+1) _ (put (mode a) (write f xs)) (write f xs) h _
      (by decide) rfl b
    simp only [token]
    rw [unary_cat,List.reverse_append,List.append_assoc]
    exact z.weaken (by rw [write,unary_length];omega)
  | neg f =>
    exact (tree_hit I m n 1 6 0 (n+1) 1 (write f xs) _ h _ (by decide) rfl
      (adjusted I m n _ _ .keep _ rfl).within).weaken (by omega)
  | next f =>
    exact (tree_hit I m n 4 6 0 (n+1) 1 (write f xs) _ h _ (by decide) rfl
      (adjusted I m n _ _ .keep _ rfl).within).weaken (by omega)
  | both f g =>
    exact (tree_hit I m n 2 6 0 (n+2) 1 (write f (write g xs)) _ h _ (by decide) rfl
      (adjusted I m n _ _ (.push true) (n+2) rfl).within).weaken (by omega)
  | untilF f g =>
    exact (tree_hit I m n 5 6 0 (n+2) 1 (write f (write g xs)) _ h _ (by decide) rfl
      (adjusted I m n _ _ (.push true) (n+2) rfl).within).weaken (by omega)


variable {I : Type}

/-- A quantified continuation permits a subroutine to execute an arbitrary
    positive number of loop iterations without testing the final guard. -/
def Span (p : Cmd I) (x y : Data I) (t : Nat) :=
  ∀ (e : Data I) (k : Nat), Within p y e k → Within p x e (t+k)

theorem Span.trans {p : Cmd I} {x y z : Data I} {a b : Nat}
    (u : Span p x y a) (v : Span p y z b) : Span p x z (a+b) := by
  intro e k w;rw [Nat.add_assoc];exact u _ _ (v _ _ w)

theorem Span.step {p : Cmd I} {b : Test I} {x y : Data I} {a : Nat}
    (h : Within p x y a) (hb : b (view x) = true) :
    Span (.loop b p) x y (a+1) := by
  intro e k w
  exact (more hb h w).weaken (by omega)

def charge (m N : Nat) := 16*N+18*m+61

theorem through (I : Type) (n N : Nat) (f : Formula (Fin m)) (xs h : Word)
    (le : (write f xs).length ≤ N) :
    ∃ g, Span scan (ready I m (n+1) (write f xs) h false)
      (ready I m n xs g false) ((parts f).length * charge m N) ∧ shifted (write f xs) h xs g := by
  induction f generalizing n xs h with
  | atom k =>
    have a := peel I n (.atom k) xs h (m:=m)
    refine ⟨(token (m:=m) (.atom k)).reverse ++ h,?_,?_⟩
    · rw [parts,List.length_cons,List.length_nil,Nat.one_mul]
      exact Span.step (b:=active) (a.weaken (l:=16*N+18*m+60) (by omega)) rfl
    · simp [shifted,token,rest,write,List.reverse_append,put_cat k xs,
        List.reverse_cons,List.append_assoc,unary]
  | neg f ih | next f ih | modal _ f ih =>
    have step : ∀ (p : Formula (Fin m)), arity p = 1 → rest p xs = write f xs →
        (write p xs).length ≤ N →
        ∃ g, Span scan (ready I m (n+1) (write p xs) h false)
          (ready I m n xs g false) ((1+(parts f).length)*charge m N) ∧
          shifted (write p xs) h xs g := by
      intro p ar re lo
      have z := token_length p xs
      rw [re] at z
      have a := peel I n p xs h
      rw [ar,re] at a
      obtain ⟨g,w,s⟩ := ih n xs ((token p).reverse ++ h) (by omega)
      refine ⟨g,?_,?_⟩
      · rw [Nat.add_mul,Nat.one_mul]
        exact (Span.step (b:=active) (a.weaken (l:=16*N+18*m+60) (by omega)) rfl).trans w
      · apply shifted.trans _ s
        simp [shifted,token_cat p xs,re,List.reverse_append,List.append_assoc]
    simp only [parts,List.length_cons,Nat.succ_eq_add_one,Nat.add_comm (parts f).length 1]
    apply step _ _ _ le <;> rfl
  | both f g ih jh | untilF f g ih jh =>
    have step : ∀ (p : Formula (Fin m)), arity p = 2 → rest p xs = write f (write g xs) →
        (write p xs).length ≤ N →
        ∃ u, Span scan (ready I m (n+1) (write p xs) h false)
          (ready I m n xs u false) ((1+((parts f).length+(parts g).length))*charge m N) ∧
          shifted (write p xs) h xs u := by
      intro p ar re lo
      have z := token_length p xs
      rw [re] at z
      have a := peel I n p xs h
      rw [ar,re] at a
      have lt := Keys.key_size f (write g xs)
      obtain ⟨v,w,s⟩ := ih (n+1) (write g xs) ((token p).reverse ++ h) (by omega)
      obtain ⟨u,w',s'⟩ := jh n xs v (by omega)
      refine ⟨u,?_,?_⟩
      · rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
        exact (Span.step (b:=active) (a.weaken (l:=16*N+18*m+60) (by omega)) rfl).trans
          (w.trans w')
      · apply shifted.trans _ (s.trans s')
        simp [shifted,token_cat p xs,re,List.reverse_append,List.append_assoc]
    simp only [parts,List.length_cons,List.length_append,Nat.succ_eq_add_one,Nat.add_comm ((parts f).length+(parts g).length) 1]
    apply step _ _ _ le <;> rfl

theorem prefix_run (I : Type) (N : Nat) (f : Formula (Fin m)) (xs : Word)
    (le : (write f xs).length ≤ N) :
    Within scan (ready I m 1 (write f xs) [] false)
      (ready I m 0 xs (Keys.key f).reverse false) ((parts f).length * charge m N + 1) := by
  obtain ⟨g,w,s⟩ := through I 0 N f xs [] le
  rw [split_history s (write_cat ..),List.append_nil] at w
  exact w _ 1 ⟨1,.done rfl,Nat.le_refl _⟩

end Foundations.Machine.Front

