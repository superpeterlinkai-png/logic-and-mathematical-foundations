import FrontMasks
import RetainZip
import SourceWrites

set_option autoImplicit false
namespace Foundations.Machine.Front
open Tableau Sweep
open Retain (add high promote positive)
variable {I A : Type} {T r s : Nat}

theorem Writes.raise {p : Retain.Test I} {d : Data I} {x : Word}
    (a : Writes p d x (T^r)) (h : 64 ≤ T) (e : r ≤ s) : Writes p d x (T^s) :=
  a.weaken (promote h e)

theorem Writes.chain {p : Retain.Test I} {q : Retain.Test (Option I)}
    {d : Data I} {x y : Word} (a : Writes p d x (T^r))
    (b : Writes q (add d x) y (T^s)) (h : 64 ≤ T) :
    Writes (bind p q) d y (T^(max r s+1)) := by
  have z := a.length
  have u := promote h (Nat.le_max_left r s)
  have v := promote h (Nat.le_max_right r s)
  have w := high h (max r s)
  have l := positive h (max r s)
  exact (a.bind_run b).weaken (by omega)

theorem Writes.cat {p q : Retain.Test I} {d : Data I} {x y : Word}
    (a : Writes p d x (T^r)) (b : Writes q d y (T^s)) (h : 64 ≤ T) :
    Writes (append p q) d (x++y) (T^(max r s+1)) := by
  have z := a.length
  have u := promote h (Nat.le_max_left r s)
  have v := promote h (Nat.le_max_right r s)
  have w := high h (max r s)
  have l := positive h (max r s)
  exact (a.append_run b).weaken (by omega)

theorem Writes.field {p : Retain.Test I} {d : Data I} {x : Word}
    (a : Writes p d x (T^r)) (h : 64 ≤ T) :
    Writes (wrap p) d (Fetch.field x) (T^(r+1)) := by
  have z := a.length
  have w := high h r
  have l := positive h r
  exact a.wrap_run.weaken (by omega)

theorem flat_high [DecidableEq I] (h : 64 ≤ T) (d : Data I) (k : I)
    (key f : A → Word) (xs : List A) (a : d k = pack key xs) (l : (d k).length ≤ T^r)
    {p : Retain.Test (Option I)} (w : ∀ x ∈ xs, Writes p (add d (key x)) (f x) (T^s)) :
    Writes (flat k p) d (concat f xs) (T^(s+r+1)) := by
  have b : xs.length ≤ T^r := by rw [a] at l;exact Nat.le_trans (Retain.packed_count ..) l
  have c := Nat.mul_le_mul_left (T^s) b
  rw [← Nat.pow_add] at c
  have u := promote h (show r ≤ s+r by omega)
  have v := high h (s+r)
  have e := positive h (s+r)
  exact (flat_run d k key f xs p _ a w).weaken (by rw [Nat.mul_assoc 5];omega)

theorem pack_map {B : Type} (key : B → Word) (f : A → B) (xs : List A) :
    pack key (xs.map f) = pack (fun x => key (f x)) xs := by
  induction xs <;> simp [pack, *]

theorem pack_cons (key : A → Word) (xs : List A) :
    concat (fun x => Fetch.field (key x)) xs = pack key xs := by
  induction xs <;> simp [pack,concat, *]

theorem pack_key_bound (key : A → Word) (xs : List A) (x : A) (a : x ∈ xs) :
    (key x).length ≤ (pack key xs).length := by
  induction xs with
  | nil => cases a
  | cons y ys ih =>
    rw [pack,List.length_append,Fetch.width]
    rcases List.mem_cons.mp a with e|e
    · rw [e];omega
    · have z := ih e;omega

namespace Masks
open Tableau.LocalCost.Storage
open Retain (zipped)

def bits {n : Nat} (t : LocalCost.Storage.Tape A Bool n) := t.val.map Prod.snd

theorem tapes_words (xs : List A) :
    (tapes (B:=Bool) xs).map bits = words xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [tapes,List.length_cons,words,← ih]
    have z := cross_map (LocalCost.Storage.push (n:=xs.length) x) bits
      (fun (b : Bool) (v : Word) => b::v) bits (by intros;rfl)
      Enum.vals (tapes (B:=Bool) xs)
    rw [z]
    change _ ++ (_ ++ []) = _
    rw [List.append_nil]

theorem labels (xs : List A) (t : LocalCost.Storage.Tape A Bool xs.length)
    (h : t ∈ tapes xs) : t.val.map Prod.fst = xs := by
  induction xs with
  | nil => simp [tapes] at h;rw [h];rfl
  | cons x xs ih =>
    rw [tapes] at h
    have eq : Enum.vals (A:=Bool) = [false,true] := rfl
    simp only [eq,Enum.cross,List.append_nil] at h
    rcases Cmd.split_mem h with e|e
    all_goals
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp e
      simp [LocalCost.Storage.push,ih v m]

theorem encoded (key : A → Word) (xs : List (A × Bool)) :
    Fetch.encode (fun z : A × Bool => key z.1) (zipped xs Prod.snd) =
      Fetch.encode key xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    cases z
    simp only [zipped,List.map_cons,Fetch.encode] at ih ⊢
    rw [ih]

theorem zipped_size (key : A → Word) (xs : List (A × Bool)) :
    (Fetch.encode key xs).length ≤ 2*(pack key (xs.map Prod.fst)).length := by
  rw [← encoded,Retain.zip_size,pack_map]
  have h := Retain.packed_count (fun z : A × Bool => key z.1) xs
  omega

theorem zipped_run [DecidableEq A] (key : A → Word) (inj : ∀ x y, key x = key y ↔ x=y)
    (l : List (A × Bool)) (x : A) :
    Within Retain.zipRead
      (Fetch.state (pack key (l.map Prod.fst)) (key x) [] (l.map Prod.snd) false none)
      (Fetch.result (Fetch.encode key l) (key x) (decode l x))
      (27*(pack key (l.map Prod.fst)).length+11) := by
  let s := Fetch.encode key l
  have z := Retain.zip_list (fun z : A × Bool => key z.1) l Prod.snd (key x) [] []
  rw [encoded,List.append_nil,List.append_nil] at z
  have g := Fetch.rewoundTable [] (key x) s.reverse none
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have e : s.length ≤ 2*(pack key (l.map Prod.fst)).length := zipped_size key l
  rw [pack_map] at e ⊢
  exact (z.seq ((Retain.zip_end ..).within.seq (g.within.seq (Fetch.correct key inj l x)))).weaken
    (by simp only [List.length_nil];dsimp only [s] at e ⊢;omega)


open Retain (copied work_zero work zero read via via_eq erase erase_run)
variable [DecidableEq I] [DecidableEq A]

theorem read_run (d : Data I) (k i j : I) (key : A → Word)
    (inj : ∀ x y, key x = key y ↔ x=y) (l : List (A × Bool)) (x : A)
    (a : d k = pack key (l.map Prod.fst)) (b : d i = l.map Prod.snd) (c : d j = key x) :
    Writes (Retain.read k i j) d [decode l x]
      (35*(d k).length+6*(d i).length+6*(d j).length+28) := by
  have f₁ := Retain.copied d j []
  rw [work_zero,List.append_nil] at f₁
  have f₂ : Exec (Retain.copy k Fetch.Reg.tmp .table (by decide))
      (Retain.bank d (work (d j)) []) (Retain.bank d (Fetch.start (d k) (d j)) [])
      (4*(d k).length+3) := by
    apply Retain.copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have f₃ : Exec (Retain.copy i Fetch.Reg.back .tmp (by decide))
      (Retain.bank d (Fetch.start (d k) (d j)) [])
      (Retain.bank d (Fetch.state (d k) (d j) [] (d i) false none) [])
      (4*(d i).length+3) := by
    apply Retain.copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have z := via.bounded (Retain.bank d zero []) (zipped_run key inj l x)
  rw [Fetch.result,via_eq,via_eq,← a,← b,← c] at z
  let s := Fetch.encode key l
  let v := decode l x
  have e₁ : Exec (erase Fetch.Reg.table)
      (Retain.bank d (Fetch.start s (d j)) [v]) (Retain.bank d (work (d j)) [v])
      (2*s.length+1) := by
    apply erase_run
    · rfl
    · intro r hr;cases r <;> first | rfl | contradiction
  have e₂ : Exec (erase Fetch.Reg.query)
      (Retain.bank d (work (d j)) [v]) (Retain.bank d zero [v]) (2*(d j).length+1) := by
    apply erase_run
    · rfl
    · intro r hr;cases r <;> first | rfl | contradiction
  obtain ⟨n,h,w⟩ := z
  have le : s.length ≤ 2*(d k).length := by rw [a];exact zipped_size key l
  exact ⟨_,.seq f₁ (.seq f₂ (.seq f₃ (.seq h (.seq e₁ e₂)))),by omega⟩

def normalize (k i : I) := flat k (Retain.read (some k) (some i) none)

theorem normalized (d : Data I) (k i : I) (key : A → Word) (inj : ∀ x y, key x = key y ↔ x=y)
    (l : List (A × Bool)) (a : d k = pack key (l.map Prod.fst)) (b : d i = l.map Prod.snd)
    (h : 256 ≤ T) (u : (d k).length ≤ T) :
    Writes (normalize k i) d ((l.map Prod.fst).map (decode l)) (T^4) := by
  have eq (xs : List A) : concat (fun x => [decode l x]) xs = xs.map (decode l) := by
    induction xs <;> simp [concat, *]
  have w := Retain.packed_count key (l.map Prod.fst)
  rw [← a,List.length_map] at w
  have v : (d i).length ≤ T := by rw [b,List.length_map];omega
  rw [← eq]
  apply flat_high (r:=1) (s:=2) (by omega) d k key _ _ a (by rw [Nat.pow_one];exact u)
  intro x hx
  have f := read_run (add d (key x)) (some k) (some i) none key inj l x a b rfl
  have z := pack_key_bound key (l.map Prod.fst) x hx
  rw [← a] at z
  have p : 256*T ≤ T^2 := by rw [Nat.pow_two,Nat.mul_comm 256];exact Nat.mul_le_mul_left _ h
  exact f.weaken (by simp only [add];omega)

def all (k : I) := bind (raw k) (flat none (wrap (normalize (some (some k)) none)))

theorem all_run (d : Data I) (k : I) (key : A → Word) (inj : ∀ x y, key x = key y ↔ x=y)
    (xs : List A) (a : d k = pack key xs)
    (h : 256 ≤ T) (u : (d k).length ≤ T) (b : 2^xs.length ≤ T) :
    Writes (all k) d (pack (fun f => xs.map f) (Enum.assignments (B:=Bool) xs)) (T^13) := by
  have small : 64 ≤ T := by omega
  have q := (raw_run d k key xs a).weaken (cost_bound _ _ _ h u b)
  let g := add d (packed xs.length)
  have e : g none = pack bits (tapes (B:=Bool) xs) := by
    change pack id (words xs.length) = _
    rw [← tapes_words,pack_map];rfl
  rw [← tapes_exact,pack_map,← pack_cons]
  refine q.chain (s:=12) ?_ small
  apply flat_high (r:=6) (s:=5) small g none bits _ _ e q.length
  intro t ht
  have l := labels xs t ht
  have v : add g (bits t) (some (some k)) = pack key (t.val.map Prod.fst) := by rw [l];exact a
  have r := normalized (add g (bits t)) (some (some k)) none key inj t.val v rfl h u
  rw [l] at r
  exact r.field small

theorem vectors [Enum A] (d : Data I) (k : I) (key : A → Word)
    (inj : ∀ x y, key x = key y ↔ x=y) (a : d k = pack key Enum.vals)
    (h : 256 ≤ T) (u : (d k).length ≤ T) (b : 2^Bound.size A ≤ T) :
    Writes (all k) d (pack Keys.vector (Enum.vals (A:=A → Bool))) (T^13) :=
  all_run d k key inj Enum.vals a h u b

end Masks
end Foundations.Machine.Front

