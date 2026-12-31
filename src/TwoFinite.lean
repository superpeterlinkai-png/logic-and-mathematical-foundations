import TwoImage
set_option autoImplicit false
namespace Foundations.Layers
open Recall Recall.BForm Encoding BinaryTree Polarity
variable {H I : Type} {f : BForm}

def parts : BForm → List BForm
  | .atom j => [atom j]
  | .neg a => neg a :: parts a
  | .conj a b => conj a b :: (parts a ++ parts b)
  | .next a => next a :: parts a
  | .box a => box a :: parts a
  | .untilF b a => untilF b a :: (parts b ++ parts a)

theorem size (a : BForm) : (parts a).length=nodes a := by
  induction a <;> simp [parts,nodes,List.length_append, *]

def tables : List BForm → List (BForm → Prop)
  | [] => [fun _ => False]
  | a :: l => tables l ++ (tables l).map (fun v x => x=a ∨ v x)

theorem amount (l : List BForm) : (tables l).length=2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [tables,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

def clip (l : List BForm) (v : BForm → Prop) := fun a => a ∈ l ∧ v a

theorem complete (l : List BForm) (v : BForm → Prop) : clip l v ∈ tables l := by
  induction l with
  | nil =>
    have e : clip [] v = (fun _ => False) := by funext a;simp [clip]
    rw [e,tables];exact List.Mem.head _
  | cons a l ih =>
    rw [tables]
    by_cases b : v a
    · apply List.mem_append_of_mem_right
      refine List.mem_map.mpr ⟨_,ih,?_⟩
      funext x
      apply propext
      simp only [clip,List.mem_cons]
      constructor
      · rintro (rfl|⟨m,d⟩)
        · exact ⟨.inl rfl,b⟩
        exact ⟨.inr m,d⟩
      · rintro ⟨e|m,d⟩
        exact .inl e
        exact .inr ⟨m,d⟩
    · have e : clip (a::l) v=clip l v := by
        funext x
        apply propext
        simp only [clip,List.mem_cons]
        exact ⟨fun ⟨h,d⟩ => ⟨h.resolve_left (fun u => b (u ▸ d)),d⟩,fun ⟨e,d⟩ => ⟨.inr e,d⟩⟩
      rw [e]
      exact List.mem_append_of_mem_left _ ih

abbrev Model (H : Type) := Graph (H → Prop) (View H)
variable (G : Model H) (s : List BForm)

def shrink (q : View H) : View H := (G.color q,clip s (G.lab q))

noncomputable def compress : Model H where
  color := Prod.fst
  lab := Prod.snd
  live := fun n x => ∃ q, G.live n q ∧ x=shrink G s q
  edge := fun n x y => ∃ q u, G.edge n q u ∧ x=shrink G s q ∧ y=shrink G s u
  parent := by
    rintro n _ _ _ _ ⟨p,q,z,rfl,rfl⟩ ⟨u,v,e,rfl,rfl⟩ h
    exact G.parent _ _ _ _ _ z e h
  prev := by
    rintro n _ ⟨u,y,rfl⟩
    obtain ⟨q,b,z⟩ := G.prev _ _ y
    exact ⟨_,⟨_,b,rfl⟩,q,u,z,rfl,rfl⟩

def In (s : List BForm) (a : BForm) : Prop := ∀ x, x ∈ parts a → x ∈ s
theorem own {s : List BForm} {a : BForm} (e : In s a) : a ∈ s :=
  e a (by cases a <;> exact .head _)

theorem bit {a : BForm} (e : In s a) (q : View H) :
    (compress G s).lab (shrink G s q) a ↔ G.lab q a :=
  ⟨And.right,fun b => ⟨own e,b⟩⟩

theorem small_check (a : BForm) (e : In s a) (z : G.Check a) : (compress G s).Check a := by
  induction a with
  | atom _ => trivial
  | neg a ih =>
    have l : In s a := fun x b => e x (.tail _ b)
    refine ⟨ih l z.1,?_⟩
    rintro n _ ⟨q,h,rfl⟩
    exact (bit G s e _).trans ((z.2 n q h).trans (not_congr (bit G s l _).symm))
  | conj a b ih jh =>
    have l : In s a := fun x b => e x (.tail _ (List.mem_append_of_mem_left _ b))
    have r : In s b := fun x b => e x (.tail _ (List.mem_append_of_mem_right _ b))
    refine ⟨ih l z.1,jh r z.2.1,?_⟩
    rintro n _ ⟨q,h,rfl⟩
    exact (bit G s e _).trans ((z.2.2 n q h).trans
      (and_congr (bit G s l _).symm (bit G s r _).symm))
  | next a ih =>
    have l : In s a := fun x b => e x (.tail _ b)
    refine ⟨ih l z.1,?_⟩
    rintro n _ _ ⟨q,u,h,rfl,rfl⟩
    exact (bit G s e _).trans ((z.2 n q u h).trans (bit G s l _).symm)
  | box a ih =>
    have l : In s a := fun x b => e x (.tail _ b)
    refine ⟨ih l z.1,?_⟩
    rintro n _ ⟨q,h,rfl⟩
    refine ((bit G s e q).trans (z.2 n q h)).trans ?_
    constructor
    · rintro y _ ⟨u,v,rfl⟩ d
      exact (bit G s l _).mpr (y u v d)
    · exact fun y u v d => (bit G s l _).mp (y _ ⟨_,v,rfl⟩ d)
  | untilF a b ih jh =>
    have l : In s a := fun x b => e x (.tail _ (List.mem_append_of_mem_left _ b))
    have r : In s b := fun x b => e x (.tail _ (List.mem_append_of_mem_right _ b))
    refine ⟨ih l z.1,jh r z.2.1,?_⟩
    rintro n _ _ ⟨q,u,h,rfl,rfl⟩
    exact (bit G s e _).trans ((z.2.2 n q u h).trans
      (or_congr (bit G s l _).symm (and_congr (bit G s r _).symm (bit G s e _).symm)))

theorem small_good (p : Nat → View H) (a : BForm) (e : In s a) (n : Nat) (z : G.Good a p n) :
    (compress G s).Good a (fun j => shrink G s (p j)) n := by
  refine ⟨fun j d => ⟨⟨_,(z.1 _ d).1,rfl⟩,_,_,(z.1 _ d).2,rfl,rfl⟩,?_⟩
  have u := z.2
  clear z
  induction a with
  | atom _ => trivial
  | neg a ih | next a ih | box a ih => exact ih (fun x b => e x (.tail _ b)) u
  | conj a b ih jh =>
    exact ⟨ih (fun x b => e x (.tail _ (List.mem_append_of_mem_left _ b))) u.1,
      jh (fun x b => e x (.tail _ (List.mem_append_of_mem_right _ b))) u.2⟩
  | untilF a b ih jh =>
    have l : In s a := fun x b => e x (.tail _ (List.mem_append_of_mem_left _ b))
    have r : In s b := fun x b => e x (.tail _ (List.mem_append_of_mem_right _ b))
    refine ⟨ih l u.1,jh r u.2.1,fun t => ?_⟩
    obtain ⟨j,d,w⟩ := u.2.2 t
    exact ⟨j,d,(or_congr (not_congr (bit G s e (p j))) (bit G s l (p j))).mpr w⟩

theorem finite_certificate_signed [DecidableEq I] [Tableau.Enum I] (i : I)
    (z : ∃ b, inside b true f) :
    Tableau.Sat (embed I f) ↔ ∃ (H : Type) (G : Model H) (p : Nat → View H)
      (L : List (BForm → Prop)), L.length=2^nodes f ∧
      (∀ n q, G.live n q → q.2 ∈ L ∧ G.color q=q.1 ∧ G.lab q=q.2) ∧
      Stationary G p ∧ G.Check f ∧ G.Cover f ∧ G.Good f p 0 ∧ G.lab (p 0) f := by
  constructor
  · intro y
    obtain ⟨S,U,p,r,l,c,a,b⟩ := (certificate_signed i z).mp y
    have m : In (parts f) f := fun _ => id
    refine ⟨S,compress U (parts f),fun t => shrink U (parts f) (p t),tables (parts f),
      (amount _).trans (congrArg (fun n => 2^n) (size f)),?_,?_,small_check U _ f m l,?_,
      small_good U _ p f m 0 a,(bit U _ m _).mpr b⟩
    · rintro n _ ⟨q,_,rfl⟩
      exact ⟨complete _ _,rfl,rfl⟩
    · rintro n _ _ ⟨x,w,e,rfl,rfl⟩ d
      exact r n _ _ e d
    · rintro n _ ⟨q,d,rfl⟩
      obtain ⟨w,v,rfl⟩ := c _ _ d
      exact ⟨_,small_good U _ w f m n v,rfl⟩
  · rintro ⟨S,U,p,_,_,_,_,l,c,a,b⟩
    exact Graph.realize i c l (a.1 0 (Nat.le_refl _)).1 b

theorem finite_certificate [DecidableEq I] [Tableau.Enum I] (i : I)
    (z : (scopes f).length ≤ 2) :
    Tableau.Sat (embed I f) ↔ ∃ (H : Type) (G : Model H) (p : Nat → View H)
      (L : List (BForm → Prop)), L.length=2^nodes f ∧
      (∀ n q, G.live n q → q.2 ∈ L ∧ G.color q=q.1 ∧ G.lab q=q.2) ∧
      Stationary G p ∧ G.Check f ∧ G.Cover f ∧ G.Good f p 0 ∧ G.lab (p 0) f :=
  finite_certificate_signed i (unique_sign z true)
end Foundations.Layers
