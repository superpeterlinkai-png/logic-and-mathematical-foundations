import MachineFetch
import Pipeline
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Foundations.Machine.Keys
open Tableau Tableau.Bound Tableau.LocalCost Tableau.LocalCost.Storage
open Agency TotalCost
attribute [local instance] columnEnum Enum.eqDec
variable {I A : Type} {m N : Nat}

def vector [Enum A] (u : A → Bool) := Enum.vals.map u

theorem vector_injective [Enum A] (u v : A → Bool) :
    vector u = vector v ↔ u = v := by
  refine ⟨?_,fun h => h ▸ rfl⟩
  intro e
  have aux : ∀ l : List A, l.map u = l.map v → ∀ i ∈ l, u i = v i := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.cons.injEq,List.mem_cons]
      rintro ⟨h,w⟩ i (rfl|m)
      · exact h
      · exact ih w i m
  exact funext (fun i => aux Enum.vals e i (Enum.all i))

theorem split_at {xs ys u v : Word} (h : xs.length = ys.length) :
    xs ++ u = ys ++ v ↔ xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.cons_append,List.cons.injEq,ih h,and_assoc]

section
variable [DecidableEq I] [Enum I] {f : Formula I}

def row (x : Row f) : Word :=
  vector x.1.1 ++ (vector x.1.2 ++ (vector x.2.1 ++ vector x.2.2))

theorem row_length (x : Row f) : (row x).length = Bound.width f := by
  simp only [row,vector,List.length_append,List.length_map,Bound.width,size,Nat.add_assoc]

theorem row_eq (x y : Row f) : row x = row y ↔ x = y := by
  have len {A : Type} [Enum A] (a b : A → Bool) :
      (vector a).length = (vector b).length := by simp [vector]
  rw [row,row,split_at (len _ _),split_at (len _ _),split_at (len _ _)]
  simp only [vector_injective]
  exact ⟨fun h => Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2),
    fun h => by subst y;simp⟩

def table (t : PackedTable f) : Word := Fetch.encode row (asKeys expand t.val)

theorem table_size (t : PackedTable f) :
    (table t).length ≤ size (Row f) * (2*Bound.width f+2) := by
  have b := Fetch.length_le row (asKeys expand t.val) (k := Bound.width f)
    (fun x => Nat.le_of_eq (row_length x))
  rw [asKeys,List.length_map,t.property] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_of_eq (packedRows_length f)))

theorem lookup (t : PackedTable f) (x : PackedRow f) :
    let w := table t
    let q := row (expand x)
    iter Fetch.lookup.machine.step (16*w.length+10)
      (Stacks.lift (Fetch.lookup.entry,Fetch.start w q)) =
      Stacks.lift (Fetch.lookup.exit,Fetch.result w q (lookupAt t x).1) := by
  rw [lookupAt_eq]
  exact Fetch.simulation row row_eq _ _

theorem scale {n k t : Nat} (h : 2 ≤ N) (a : n ≤ N) (b : k ≤ N)
    (s : t ≤ n * (2*k+2)) : 16*t+10 ≤ N^9 := by
  have u : t ≤ N^4 := Nat.le_trans s (feed a
    (combine h (feed h (base b)) (constCap 2 h (by decide))))
  have w : 16*t ≤ N^8 := by
    rw [show 8=4+4 by decide,Nat.pow_add]
    exact Nat.mul_le_mul (constCap 4 h (by decide)) u
  exact combine h w (constCap 8 h (by decide))

theorem table_time (t : PackedTable f) : 16*(table t).length+10 ≤ (cap f)^9 := by
  have b := row_count f
  refine scale (large f) b ?_ (table_size t)
  rw [rows] at b
  exact Nat.le_trans (two_pow _) b

end

def key (p : Formula (Fin m)) : Word := BitSyntax.write p []

theorem key_eq (p q : Formula (Fin m)) : key p = key q ↔ p=q := by
  simp [key,BitSyntax.unique]

theorem put_add (n : Nat) (w : Word) :
    (BitSyntax.put n w).length = (BitSyntax.put n []).length+w.length := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    conv => lhs;arg 1;rw [BitSyntax.put]
    conv => rhs;arg 1;arg 1;rw [BitSyntax.put]
    split
    · simp;omega
    · have z := ih (n/2) (Nat.div_lt_self (by omega) (by decide : 1 < 2))
      simp only [List.length_cons];omega

theorem key_size (f : Formula (Fin m)) (w : Word) :
    (BitSyntax.write f w).length = (key f).length+w.length := by
  induction f generalizing w with
  | atom p =>
    simp only [key,BitSyntax.write,BitSyntax.unary_length]
    rw [put_add p w];omega
  | neg p ih | next p ih =>
    have z := ih w
    simp only [key,BitSyntax.write,BitSyntax.unary_length] at *
    omega
  | both p q ih jh | untilF p q ih jh =>
    have b := jh w
    have a := ih (BitSyntax.write q w)
    have c := ih (BitSyntax.write q [])
    simp only [key,BitSyntax.write,BitSyntax.unary_length] at *
    omega
  | modal a p ih =>
    have z := ih w
    simp only [key,BitSyntax.write,BitSyntax.unary_length] at *
    rw [put_add _ (BitSyntax.write p w),put_add _ (BitSyntax.write p [])]
    omega

theorem part_size (p f : Formula (Fin m)) (e : p ∈ parts f) :
    (key p).length ≤ (key f).length := by
  induction f with
  | atom a =>
    simp [parts] at e
    subst p;exact Nat.le_refl _
  | neg a ih | next a ih =>
    rw [parts,List.mem_cons] at e
    rcases e with h|h
    · subst p;exact Nat.le_refl _
    · apply Nat.le_trans (ih h)
      simp only [key,BitSyntax.write,BitSyntax.unary_length];omega
  | both a b ih jh | untilF a b ih jh =>
    rw [parts,List.mem_cons] at e
    rcases e with h|h
    · subst p;exact Nat.le_refl _
    · have z := key_size a (BitSyntax.write b [])
      rcases Cmd.split_mem h with u|u
      · apply Nat.le_trans (ih u)
        simp only [key,BitSyntax.write,BitSyntax.unary_length] at *
        omega
      · apply Nat.le_trans (jh u)
        simp only [key,BitSyntax.write,BitSyntax.unary_length] at *
        omega
  | modal a b ih =>
    rw [parts,List.mem_cons] at e
    rcases e with h|h
    · subst p;exact Nat.le_refl _
    · apply Nat.le_trans (ih h)
      have z := (BitSyntax.put_length (BitSyntax.mode a) (BitSyntax.write b [])).1
      simp only [key,BitSyntax.write,BitSyntax.unary_length];omega

section
variable {f : Formula (Fin m)}

def bits (t : StoredBits f) := Fetch.encode key (asKeys Subtype.val t.val)

theorem bits_size (t : StoredBits f) :
    (bits t).length ≤ size (Col f)*(2*(key f).length+2) := by
  have e : ∀ xs : List (Col f × Bool),
      Fetch.encode key (asKeys Subtype.val xs) = Fetch.encode (key ∘ Subtype.val) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨x,v⟩ := p
      change Fetch.field (key x.val) ++ v::Fetch.encode key (asKeys Subtype.val xs) = _
      rw [ih];rfl
  rw [bits,e]
  have w := Fetch.length_le (key ∘ Subtype.val) t.val (k := (key f).length)
    (fun x => part_size x.val f x.property)
  exact Nat.le_trans w (Nat.mul_le_mul_right _ (Nat.le_of_eq t.property))

theorem decode_column (xs : List (Col f × Bool)) (p : Formula (Fin m)) :
    decode (asKeys Subtype.val xs) p =
      if h : p ∈ parts f then decode xs ⟨p,h⟩ else false := by
  induction xs with
  | nil => split <;> rfl
  | cons z xs ih =>
    obtain ⟨⟨x,h⟩,v⟩ := z
    change decode ((x,v)::asKeys Subtype.val xs) p = _
    by_cases e : p = x
    · subst p;simp [decode,h]
    · rw [decode,if_neg e,ih]
      split
      · rename_i hp
        have z : (⟨p,hp⟩ : Col f) ≠ ⟨x,h⟩ := fun u => e (congrArg Subtype.val u)
        rw [decode,if_neg z]
      · rfl

theorem decode_read (t : StoredBits f) (p : Formula (Fin m)) :
    decode (asKeys Subtype.val t.val) p = (readAt t p).1 := by
  let x : Row f := ((decode t.val,fun _ => false),fun _ => false,fun _ => false)
  rw [Bool.eq_iff_iff,readAt_iff x t rfl,decode_column]
  exact Iff.rfl

theorem read (t : StoredBits f) (p : Formula (Fin m)) :
    let w := bits t
    iter Fetch.lookup.machine.step (16*w.length+10)
      (Stacks.lift (Fetch.lookup.entry,Fetch.start w (key p))) =
      Stacks.lift (Fetch.lookup.exit,Fetch.result w (key p) (readAt t p).1) := by
  rw [← decode_read]
  exact Fetch.simulation key key_eq _ _

def limit (f : Formula (Fin m)) := tower (6*(BitSyntax.packet f).length+8)

theorem cap_limit (f : Formula (Fin m)) : cap f ≤ limit f := by
  unfold cap limit
  apply TotalCost.mono
  unfold span
  rw [BitSyntax.count,BitSyntax.packet,BitSyntax.unary_length]
  have h := (BitSyntax.bytes f [] (Nat.le_refl _)).1
  omega

theorem packet_limit (f : Formula (Fin m)) : (BitSyntax.packet f).length ≤ limit f := by
  unfold limit
  apply Nat.le_trans (two_pow _)
  apply Nat.le_trans (two_pow _)
  exact TotalCost.mono (by omega)

theorem read_time (t : StoredBits f) : 16*(bits t).length+10 ≤ (limit f)^9 := by
  refine scale (Nat.le_trans (large f) (cap_limit f))
    (Nat.le_trans (cols f) (cap_limit f)) ?_ (bits_size t)
  apply Nat.le_trans _ (packet_limit f)
  rw [BitSyntax.packet,BitSyntax.unary_length]
  unfold key;omega

theorem combined_time (xs : Word) (steps : Nat) (h : steps ≤ (tower (6*xs.length+8))^9) :
    (Pipeline.decideBits xs).2 * steps ≤ tower (6*xs.length+12) := by
  have a := (Pipeline.specification xs).2
  have b := absorb (6*xs.length+8) (by decide : 10 ≤ 2^4)
  rw [show 6*xs.length+8+4 = 6*xs.length+12 by omega] at b
  exact Nat.le_trans (feed a h) b

theorem lookup_total (t : PackedTable f) :
    (Pipeline.decideBits (BitSyntax.packet f)).2 * (16*(table t).length+10) ≤
      tower (6*(BitSyntax.packet f).length+12) := by
  apply combined_time
  exact Nat.le_trans (table_time t) (Nat.pow_le_pow_left (cap_limit f) _)

theorem read_total (t : StoredBits f) :
    (Pipeline.decideBits (BitSyntax.packet f)).2 * (16*(bits t).length+10) ≤
      tower (6*(BitSyntax.packet f).length+12) := combined_time _ _ (read_time t)

end
end Foundations.Machine.Keys
