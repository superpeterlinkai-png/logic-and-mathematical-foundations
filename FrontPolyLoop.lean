import FrontPoly
import FrontGrammar
import SourceAgents
set_option autoImplicit false
namespace Foundations.Machine.Poly
open Alternation Front Sweep
open Retain (Port add zero copy copy_run erase erase_run)
open SourceCols (Pad numbered register agents enumerated)
variable {I S : Type}
variable {c : Ctx} {f g : c.X → Word} {n m : c.X → Nat}

theorem Can.source : Can input (fun x => x) :=
  Can.arg input () .id (fun _ => Nat.le_refl _)

theorem Can.bind (a : Can c f) (p : Retain.Test (Option c.I)) {q : Nat → Nat}
    (h : IsPoly q) (w : ∀ x, Writes p (add (c.data x) (f x)) (g x) (q (c.size x))) :
    Can c g := by
  obtain ⟨u,_,v,z⟩ := a
  refine ⟨Front.bind u p,_,.add (.add (.add v h) (.mul (.const 2) v)) (.const 3),?_⟩
  intro x
  exact ((z x).bind_run (w x)).weaken (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (z x).length) _) _)

def reverseProg [DecidableEq I] (k : I) : Retain.Test I :=
  ⟨Area Bool Bool,inferInstance,inferInstance,.seq (copy k .saved .rev (by decide)) releaseWord⟩

theorem reverse_run [DecidableEq I] (d : Data I) (k : I) :
    Writes (reverseProg k) d (d k).reverse (6*(d k).length+5) := by
  have u : Exec (copy k (Area.saved (S:=Bool) (T:=Bool)) .rev (by decide))
      (Retain.bank d zero []) (Retain.bank d (room [] (d k)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro j ne;cases j <;> first | rfl | contradiction
  have v := word_run (S:=Bool) (T:=Bool) d (d k) []
  rw [List.append_nil] at v
  exact ⟨_,.seq u v,by omega⟩

theorem Can.reverse (a : Can c f) : Can c (fun x => (f x).reverse) := by
  obtain ⟨_,h,l⟩ := a.size
  refine a.bind (reverseProg none) (.add (.mul (.const 6) h) (.const 5)) ?_
  intro x
  exact (reverse_run _ _).weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (l x)) 5)

theorem agents_unary [DecidableEq I] (d : Data I) (k : I) (m : Nat)
    (h : d k=BitSyntax.unary m []) :
    Writes (agents k) d (numbered m) (6*(d k).length + m*(6*m+8)+10) := by
  have a : Exec (copy k (Reg.tmp (I:=Bool)) .src (by decide))
      (Retain.bank d zero []) (Retain.bank d (register 0 0 (d k)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro i ne;cases i <;> first | rfl | contradiction
  have b := enumerated d [] 0 m m (by omega)
  rw [Nat.zero_add] at b
  have c : Exec (erase (Reg.old (I:=Bool)))
      (Retain.bank d (register m 0 [false]) (numbered m))
      (Retain.bank d (register 0 0 [false]) (numbered m)) (2*(bars m).length+1) := by
    apply erase_run
    · rfl
    · intro i ne;cases i <;> first | rfl | contradiction
  have r : Exec (erase (Reg.src (I:=Bool)))
      (Retain.bank d (register 0 0 [false]) (numbered m))
      (Retain.bank d zero (numbered m)) 3 := by
    apply erase_run
    · rfl
    · intro i ne;cases i <;> first | rfl | contradiction
  rw [h] at a ⊢
  obtain ⟨_,e,l⟩ := b
  refine ⟨_,.seq a (.seq e (.seq c r)),?_⟩
  simp only [bars_len,BitSyntax.unary_length,List.length_nil]
  omega

theorem Num.enumerate (a : Num c n) : Can c (fun x => numbered (n x)) := by
  obtain ⟨q,h,l⟩ := a.bound
  have e : Can c (fun x => BitSyntax.unary (n x) []) :=
    Can.eq (Can.cat a (Can.lit c [false])) (fun x => tag_stop _ [])
  refine e.bind (agents none)
    (.add (.add (.mul (.const 6) (.add h (.const 1)))
      (.mul h (.add (.mul (.const 6) h) (.const 8)))) (.const 10)) ?_
  intro x
  apply Writes.weaken (agents_unary (Retain.add (c.data x) (BitSyntax.unary (n x) [])) none (n x) rfl)
  have u := l x
  have w : n x*(6*n x+8) ≤ q (c.size x)*(6*q (c.size x)+8) :=
    Nat.mul_le_mul u (by omega)
  change 6*(BitSyntax.unary (n x) []).length+_+10 ≤ _
  rw [BitSyntax.unary_length,List.length_nil]
  omega

def insertWire : Wiring (Port (Option I) S) (Port (Option (Option I)) S) where
  read i := match i with
    | .arg none => .arg none
    | .arg (some j) => .arg (some (some j))
    | .pad s => .pad s
    | .out => .out
  write i := match i with
    | .arg none => some (.arg none)
    | .arg (some none) => none
    | .arg (some (some j)) => some (.arg (some j))
    | .pad s => some (.pad s)
    | .out => some .out
  law i := by cases i with
    | arg j => cases j <;> rfl
    | _ => rfl

def under (p : Retain.Test (Option I)) : Retain.Test (Option (Option I)) :=
  ⟨p.Space,p.enum,p.dec,insertWire.link p.code⟩

theorem under_run {p : Retain.Test (Option I)} {d : Data I} {x t : Word} {k : Nat}
    (h : Writes p (add d t) x k) (y : Word) : Writes (under p) (add (add d y) t) x k := by
  have e (w : Word) : (insertWire (S:=p.Space)).embed (Retain.bank (add (add d y) t) zero [])
      (Retain.bank (add d t) zero w) = Retain.bank (add (add d y) t) zero w := by
    funext i;cases i with
    | arg j => cases j with
      | none => rfl
      | some k => cases k <;> rfl
    | _ => rfl
  have z := insertWire.bounded (Retain.bank (add (add d y) t) zero []) h
  rw [e,e] at z
  exact z

theorem Can.desc (a : Num c n) {w : (child c n).X → Word} (v : Can (child c n) w) :
    Can c (down c n w) := by
  obtain ⟨p,q,h,l⟩ := v
  obtain ⟨_,u,t⟩ := a.enumerate.size
  refine a.enumerate.bind (flat none (under p))
    (.add (.add (.mul (.const 20) u) (.mul (.mul (.const 5) h) u)) (.const 13)) ?_
  intro x
  have b := flat_run (add (c.data x) (numbered (n x))) none SourceCols.number
    (fun i => w ⟨x,i⟩) (BitSyntax.agentsList (n x)) (under p) (q (c.size x)) rfl
    (fun i _ => under_run (l ⟨x,i⟩) _)
  have s := t x
  have k := Nat.le_trans (Retain.packed_count SourceCols.number _) s
  exact b.weaken (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 20 s)
    (Nat.mul_le_mul_left _ k)) _)

theorem reverse_concat {A : Type} (xs : List A) (g : A → Word) :
    (concat (fun i => (g i).reverse) xs).reverse = concat g xs.reverse := by
  induction xs <;> simp [concat,concat_append, *]

theorem Can.asc (a : Num c n) {w : (child c n).X → Word} (v : Can (child c n) w) :
    Can c (upRows c n w) := by
  apply (Can.desc a v.reverse).reverse.eq
  exact fun x => reverse_concat (BitSyntax.agentsList (n x)) (fun i => w ⟨x,i⟩)

theorem concat_copies {A : Type} (xs : List A) (w : Word) :
    concat (fun _ => w) xs = copies xs.length w := by
  induction xs <;> simp [concat,copies, *]

theorem Can.repeat (a : Can c f) (j : Num c n) : Can c (fun x => copies (n x) (f x)) := by
  apply (Can.desc j (a.up n)).eq
  intro x
  have l : (BitSyntax.agentsList (n x)).length = n x := BitSyntax.count
  exact (concat_copies (BitSyntax.agentsList (n x)) (f x)).trans (by rw [l])

theorem copies_bars (i j : Nat) : copies i (bars j) = bars (i*j) := by
  induction i with
  | zero => rw [Nat.zero_mul];rfl
  | succ i ih => rw [copies,ih,bars_cat,Nat.succ_mul,Nat.add_comm j]

theorem Num.mul (a : Num c n) (u : Num c m) : Num c (fun x => n x*m x) :=
  Can.eq (Can.repeat u a) (fun x => copies_bars (n x) (m x))

theorem Num.arithmetic (a : Arithmetic) (u : Num c n) :
    Num c (fun x => a.value (n x)) := by
  induction a with
  | constant k => exact .const c k
  | input => exact u
  | plus _ _ l r => exact l.add r
  | times _ _ l r => exact l.mul r

theorem Num.poly {p : Nat → Nat} (h : IsPoly p) (u : Num c n) :
    Num c (fun x => p (n x)) := by
  obtain ⟨a,rfl⟩ := Arithmetic.reify h
  exact u.arithmetic a

end Foundations.Machine.Poly

