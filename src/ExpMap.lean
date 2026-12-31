import ExpBit
import CellSearchBits
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
namespace Foundations.Machine.Bounded
open Tableau Alternation Tiny
open Retain (Port zero)
variable {X Y : Type} {n : X → Nat} {a b c f g : X → Word} {u v : X → Nat}

open Front Sweep
variable {A : X → Type} {l : (x:X) → List (A x)} {k o : (x:X) → A x → Word}

def Listed (n : X → Nat) (a : X → Word) (k : (x:X) → A x → Word) (l : (x:X) → List (A x)) :=
  K n a (fun x => pack (k x) (l x))

theorem Listed.pull (h : Listed n a k l) (p : Y → X) :
    Listed (fun y => n (p y)) (fun y => a (p y)) (A:=fun y => A (p y))
      (fun y => k (p y)) (fun y => l (p y)) := K.pull h p

abbrev Item (l : (x:X) → List (A x)) := (x:X) × {i // i ∈ l x}
def withItem (a : X → Word) (k : (x:X) → A x → Word) (z : Item l) :=
  pair (a z.1) (k z.1 z.2.val)

theorem part_le {B : Type} {i : B} {s : List B} (j : B → Word) (h : i ∈ s) :
    (j i).length ≤ (pack j s).length := by
  induction h with
  | head r =>
    change _ ≤ (pair (j _) (pack j r)).length
    rw [pair_length];omega
  | tail b _ ih =>
    rw [pack,List.length_append];omega

theorem Listed.item (h : Listed n a k l) :
    K (fun z : Item l => n z.1) (withItem a k)
      (fun z => pair (a z.1) (k z.1 z.2.val)) := by
  have g := (K.size h).pull (fun z : Item l => z.1)
  exact K.source (Small.pair (l:=fun z : Item l => a z.1)
    (r:=fun z : Item l => k z.1 z.2.val) ((K.input h).pull Sigma.fst)
    (g.le (fun z => part_le _ z.2.property)))

namespace Traverse

structure Cursor (k o : (x:X) → A x → Word) (l : (x:X) → List (A x)) where
  x : X
  pre : List (A x)
  rem : List (A x)
  eq : pre ++ rem = l x

variable (a : X → Word)
def env (z : Cursor k o l) :=
  pair (a z.x) (pair (concat (o z.x) z.pre) (pack (k z.x) z.rem))
def tick (z : Cursor k o l) :=
  match z.rem with
  | [] => false :: concat (o z.x) z.pre
  | i::r => true :: pair (a z.x) (pair (concat (o z.x) z.pre ++ o z.x i) (pack (k z.x) r))

theorem route (x:X) (p r : List (A x)) (e : p ++ r=l x) :
    Reach Cursor.x (env (k:=k) (o:=o) (l:=l) a) (tick a) x
      (pair (a x) (pair (concat (o x) p) (pack (k x) r))) (concat (o x) (l x)) := by
  induction r generalizing p with
  | nil =>
    refine Route.last ⟨⟨x,p,[],e⟩,rfl,rfl,?_⟩
    simp only [List.append_nil] at e
    change false::concat (o x) p=_
    rw [e]
  | cons i r ih =>
    refine Route.more ⟨⟨x,p,i::r,e⟩,rfl,rfl,?_⟩
      (ih (p++[i]) (by rw [List.append_assoc];exact e))
    simp [tick,concat_append,concat]
end Traverse
open Traverse

theorem pack_append {B : Type} (key : B → Word) (p r : List B) :
    pack key (p++r)=pack key p ++ pack key r := by
  induction p <;> simp [pack, *]

theorem Listed.flat (h : Listed n a k l)
    (m : K (fun z : Item l => n z.1) (withItem a k) (fun z => o z.1 z.2.val)) :
    K n a (fun x => concat (o x) (l x)) := by
  let ix := fun z : Cursor k o l => z.x
  have s : Small n (fun x => (concat (o x) (l x)).length) := by
    obtain ⟨p,q,t,d⟩ := m.fixed
    have u : Small n (fun x => 2^q (n x)) := ⟨_,t,fun _ => Nat.le_refl _⟩
    exact (u.mul (K.size h)).le (fun x => Nat.le_trans
      (concat_size (o x) (l x) _ (fun i hi => (d ⟨x,i,hi⟩).output))
      (Nat.mul_le_mul_left _ (Retain.packed_count _ _)))
  have src : K (fun z => n (ix z)) (env a)
      (fun z => pair (a z.x) (pair (concat (o z.x) z.pre) (pack (k z.x) z.rem))) := by
    refine K.source (Small.pair (l:=fun z : Cursor k o l => a z.x)
      (r:=fun z : Cursor k o l => pair (concat (o z.x) z.pre) (pack (k z.x) z.rem))
      ((K.input h).pull ix) (Small.pair (l:=fun z : Cursor k o l => concat (o z.x) z.pre)
      (r:=fun z : Cursor k o l => pack (k z.x) z.rem) ((s.pull ix).le ?_) (((K.size h).pull ix).le ?_)))
    · intro z
      change _ ≤ (concat (o z.x) (l z.x)).length
      rw [← z.eq,concat_append,List.length_append];exact Nat.le_add_right _ _
    · intro z
      change _ ≤ (pack (k z.x) (l z.x)).length
      rw [← z.eq,pack_append,List.length_append];exact Nat.le_add_left _ _
  have start := (K.source (K.input h)).pair ((K.lit h []).pair h)
  refine start.thenK (iterate (i:=ix) (s:=env a) (t:=Traverse.tick a) ?_
    (fun x => route a x [] _ rfl))
  apply K.byCases src.snd.snd.empty
  · exact ((src.snd.fst.mark false).pull Subtype.val).eq (by
      rintro ⟨⟨x,p,r,e⟩,b⟩
      change (pack (k x) r).isEmpty=true at b
      cases r with
      | nil => rfl
      | cons i r => cases j : k x i <;> simp [pack,j,Fetch.field,List.isEmpty] at b)
  · let D := {z : Cursor k o l // (pack (k z.x) z.rem).isEmpty=false}
    have decomp (z:D) : ∃ i r, z.val.rem=i::r := by
      cases e : z.val.rem with
      | cons i r => exact ⟨i,r,rfl⟩
      | nil =>
        have u := z.property
        rw [e] at u
        contradiction
    let i := fun z => (decomp z).choose
    let r := fun z => (decomp z).choose_spec.choose
    have er (z:D) : z.val.rem=i z :: r z := (decomp z).choose_spec.choose_spec
    let arg : D → Item l := fun z => ⟨z.val.x,i z,by
      rw [← z.val.eq,er]
      exact List.mem_append_of_mem_right _ (.head _)⟩
    have sub := src.pull (fun z:D => z.val)
    have data : K (fun z:D => n z.val.x) (fun z => env a z.val)
        (fun z => pair (k z.val.x (i z)) (pack (k z.val.x) (r z))) :=
      sub.snd.snd.eq (fun z => by rw [er];rfl)
    have v := (sub.fst.pair data.fst).thenK (m.pull arg)
    exact ((sub.fst.pair ((sub.snd.fst.cat v).pair data.snd)).mark true).eq
      (fun z => by unfold Traverse.tick;rw [er])

end Foundations.Machine.Bounded
