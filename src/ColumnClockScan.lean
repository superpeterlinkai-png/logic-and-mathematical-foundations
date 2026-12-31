import ColumnClockIndex

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
variable {X : Type} {n : X → Nat} {a b c : X → Word}

namespace ClockScan

def hit (w : Word) := (!(w.head?.getD false)) || (w.drop 1).head?.getD false

def scan : Word → Word → Word
  | [],_ => []
  | false::l,w => scan l (w.drop 1)
  | true::l,w => hit w :: scan l (w.drop 1)

structure Cursor (b c : X → Word) where
  x : X
  tags : Word
  row : Word
  out : Word
  space : tags.length + out.length ≤ (b x).length
  left : row.length ≤ (c x).length

def code (y : Cursor b c) := pair y.tags (pair y.row y.out)

def step (y : Cursor b c) :=
  if y.tags.isEmpty then false::y.out else
    true::pair (y.tags.drop 1) (pair (y.row.drop 1)
      (if y.tags.head?.getD false then y.out ++ [hit y.row] else y.out))

theorem path (x : X) (l r w : Word)
    (hl : l.length + w.length ≤ (b x).length) (hr : r.length ≤ (c x).length) :
    Reach (Cursor.x (b:=b) (c:=c)) code step x (pair l (pair r w)) (w ++ scan l r) := by
  induction l generalizing r w with
  | nil =>
    rw [scan,List.append_nil]
    exact Route.last ⟨⟨x,[],r,w,hl,hr⟩,rfl,rfl,rfl⟩
  | cons t l ih =>
    have s : (r.drop 1).length ≤ (c x).length := by rw [List.length_drop];omega
    cases t with
    | false =>
      exact Route.more ⟨⟨x,false::l,r,w,hl,hr⟩,rfl,rfl,rfl⟩
        (ih (r.drop 1) w (by rw [List.length_cons] at hl;omega) s)
    | true =>
      have z := ih (r.drop 1) (w++[hit r]) (by
        simp only [List.length_cons,List.length_append,List.length_nil] at hl ⊢;omega) s
      rw [List.append_assoc,List.singleton_append] at z
      exact Route.more ⟨⟨x,true::l,r,w,hl,hr⟩,rfl,rfl,rfl⟩ z

theorem machine (h : K n a b) (j : K n a c) :
    K n a (fun x => scan (b x) (c x)) := by
  let ix := Cursor.x (b:=b) (c:=c)
  have hs := h.size.pull ix
  have rs := j.size.pull ix
  have ts : Small (fun y => n (ix y)) (fun y => y.tags.length) :=
    hs.le (fun y => Nat.le_trans (Nat.le_add_right _ _) y.space)
  have ws : Small (fun y => n (ix y)) (fun y => y.out.length) :=
    hs.le (fun y => Nat.le_trans (Nat.le_add_left _ _) y.space)
  have src : K (fun y => n (ix y)) (code (b:=b) (c:=c))
      (fun y => pair y.tags (pair y.row y.out)) :=
    K.source (Small.pair (l:=Cursor.tags) (r:=fun y => pair y.row y.out) ts
      (Small.pair (l:=Cursor.row) (r:=Cursor.out) (rs.le Cursor.left) ws))
  have hit_ok : Bit (fun y => n (ix y)) code (fun y => hit y.row) :=
    src.snd.fst.head.not.or src.snd.fst.tail.head
  have e : K (fun y => n (ix y)) (code (b:=b) (c:=c)) step :=
    src.fst.empty.ite (src.snd.snd.mark false)
      ((src.fst.tail.pair (src.snd.fst.tail.pair
        (src.fst.head.ite (src.snd.snd.cat hit_ok) src.snd.snd))).mark true)
  exact (h.pair (j.pair (h.lit []))).thenK (iterate (i:=ix) e
    (fun x => path x (b x) (c x) [] (Nat.le_refl _) (Nat.le_refl _)))

end ClockScan
end Foundations.Machine.Bounded
