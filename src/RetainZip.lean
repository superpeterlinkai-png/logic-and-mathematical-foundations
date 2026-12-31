import RetainQuant
set_option autoImplicit false

namespace Foundations.Machine.Retain
open Tableau Tableau.LocalCost.Storage Fetch
variable {I A : Type}

def zipKey : Cmd Reg :=
  .loop (fun v => decide (v .table = some true)) (.seq (.act shift) (.act shift))

def zipTag : Cmd Reg := .act fun v i => match i with
  | .tmp => .pop
  | .back => save (v .tmp)
  | _ => .keep

def zipAll : Cmd Reg :=
  .loop (fun v => (v .table).isSome) (.seq zipKey (.seq (.act shift) zipTag))

def zipEnd : Cmd Reg :=
  .loop (fun v => (v .tmp).isSome) (.act fun _ i => match i with
    | .tmp => .pop
    | _ => .keep)

def zipRead : Cmd Reg :=
  .seq zipAll (.seq zipEnd (.seq rewindTable lookup))

def zipped (l : List A) (f : A → Bool) := l.map fun x => (x,f x)

theorem zip_size (key : A → Word) (l : List A) (f : A → Bool) :
    (encode key (zipped l f)).length = (Sweep.pack key l).length + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [zipped,List.map_cons,encode,Sweep.pack,List.length_append,List.length_cons] at *
    omega

theorem zip_one (k w q b t : Word) :
    Exec zipKey (Fetch.state (field k ++ w) q b t false none)
      (Fetch.state (false::w) q (((field k).reverse ++ b).drop 1) t false none)
      (4*k.length+1) := by
  induction k generalizing b with
  | nil => exact .done rfl
  | cons x k ih =>
    have rev : ((field (x::k)).reverse ++ b).drop 1 =
        ((field k).reverse ++ x::true::b).drop 1 := by
      simp [field,List.reverse_cons,List.append_assoc]
    rw [rev,List.length_cons,show 4*k.length.succ+1=3+(4*k.length+1)+1 by omega]
    exact .more rfl (.seq (shifted ..) (shifted ..)) (ih (x::true::b))

theorem zip_tag (w q b t : Word) (v : Bool) :
    Exec zipTag (Fetch.state w q b (v::t) false none) (Fetch.state w q (v::b) t false none) 1 := by
  apply act_eq;intro i;cases i <;> rfl

theorem zip_list (key : A → Word) (l : List A) (f : A → Bool) (q b t : Word) :
    Within zipAll (Fetch.state (Sweep.pack key l) q b (l.map f ++ t) false none)
      (Fetch.state [] q ((encode key (zipped l f)).reverse ++ b) t false none)
      (7*(Sweep.pack key l).length+1) := by
  induction l generalizing b with
  | nil => exact ⟨1,.done rfl,Nat.le_refl _⟩
  | cons x l ih =>
    have h := shifted false (Sweep.pack key l) q (((field (key x)).reverse ++ b).drop 1)
      (f x::(l.map f ++ t)) false none
    rw [mark_back] at h
    obtain ⟨n,e,z⟩ := ih (f x :: ((field (key x)).reverse ++ b))
    change Within zipAll _ (Fetch.state [] q
      (((field (key x)) ++ f x :: encode key (zipped l f)).reverse ++ b) t false none) _
    rw [Sweep.pack,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.length_append,width]
    exact ⟨_,.more (nonempty _ _) (.seq (zip_one ..) (.seq h (zip_tag ..))) e,by omega⟩

theorem zip_end (q b t : Word) :
    Exec zipEnd (Fetch.state [] q b t false none) (Fetch.state [] q b [] false none) (2*t.length+1) := by
  induction t with
  | nil => exact .done rfl
  | cons x t ih =>
    rw [List.length_cons,show 2*t.length.succ+1=1+(2*t.length+1)+1 by omega]
    refine .more rfl ?_ ih
    apply act_eq;intro i;cases i <;> rfl

theorem zip_correct [DecidableEq A] (key : A → Word) (inj : ∀ x y, key x = key y ↔ x=y)
    (l : List A) (f : A → Bool) (x : A) (t : Word) :
    Within zipRead (Fetch.state (Sweep.pack key l) (key x) [] (l.map f ++ t) false none)
      (result (encode key (zipped l f)) (key x) (decode (zipped l f) x))
      (27*(Sweep.pack key l).length+2*t.length+11) := by
  let s := encode key (zipped l f)
  obtain ⟨a,ha,la⟩ := zip_list key l f (key x) [] t
  rw [List.append_nil] at ha
  have g := rewoundTable [] (key x) s.reverse none
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  obtain ⟨b,hb,lb⟩ := correct key inj (zipped l f) x
  have e : s.length ≤ 2*(Sweep.pack key l).length := by
    dsimp only [s];rw [zip_size];have z := packed_count key l;omega
  change b ≤ 8*s.length+5 at lb
  exact ⟨_,.seq ha (.seq (zip_end ..) (.seq g hb)),by omega⟩

def via : Wiring Reg (Port I Reg) where
  read j := match j with
    | .ans => .out
    | r => .pad r
  write j := match j with
    | .arg _ => none
    | .pad .ans => none
    | .pad r => some r
    | .out => some .ans
  law j := by cases j <;> rfl

theorem via_eq (d : Data I) (w q b t : Word) (a : Cell) :
    via.embed (bank d zero []) (Fetch.state w q b t false a) =
      bank d (Fetch.state w q b t false none) (slot a) := by
  funext i;cases i with
  | pad j => cases j <;> rfl
  | _ => rfl

variable [DecidableEq I]

def read (k i j : I) : Test I :=
  ⟨Reg,inferInstance,inferInstance,.seq (copy j .tmp .query (by decide))
    (.seq (copy k .tmp .table (by decide))
      (.seq (copy i .back .tmp (by decide)) (.seq (via.link zipRead)
        (.seq (erase .table) (erase .query)))))⟩

theorem read_run [DecidableEq A] (d : Data I) (k i j : I) (key : A → Word)
    (inj : ∀ x y, key x = key y ↔ x=y) (l : List A) (f : A → Bool) (x : A) (t : Word)
    (a : d k = Sweep.pack key l) (b : d i = l.map f ++ t) (c : d j = key x) :
    Eval (read k i j) d (decode (zipped l f) x)
      (35*(d k).length+6*(d i).length+6*(d j).length+28) := by
  have f₁ := copied d j []
  rw [work_zero,List.append_nil] at f₁
  have f₂ : Exec (copy k Reg.tmp .table (by decide)) (bank d (work (d j)) [])
      (bank d (start (d k) (d j)) []) (4*(d k).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have f₃ : Exec (copy i Reg.back .tmp (by decide)) (bank d (start (d k) (d j)) [])
      (bank d (Fetch.state (d k) (d j) [] (d i) false none) []) (4*(d i).length+3) := by
    apply copy_run
    · rfl
    · exact (List.append_nil _).symm
    · intro r hr;cases r <;> first | rfl | contradiction
  have z := via.bounded (bank d zero []) (zip_correct key inj l f x t)
  rw [result,via_eq,via_eq,← a,← b,← c] at z
  let s := encode key (zipped l f)
  let v := decode (zipped l f) x
  have e₁ : Exec (erase Reg.table) (bank d (start s (d j)) [v])
      (bank d (work (d j)) [v]) (2*s.length+1) := by
    apply erase_run
    · rfl
    · intro r hr;cases r <;> first | rfl | contradiction
  have e₂ : Exec (erase Reg.query) (bank d (work (d j)) [v]) (bank d zero [v])
      (2*(d j).length+1) := by
    apply erase_run
    · rfl
    · intro r hr;cases r <;> first | rfl | contradiction
  obtain ⟨n,h,w⟩ := z
  have le : s.length ≤ 2*(d k).length := by
    dsimp only [s];rw [a,zip_size];have e := packed_count key l;omega
  have lt : t.length ≤ (d i).length := by rw [b,List.length_append];omega
  exact ⟨_,.seq f₁ (.seq f₂ (.seq f₃ (.seq h (.seq e₁ e₂)))),by omega⟩

end Foundations.Machine.Retain
