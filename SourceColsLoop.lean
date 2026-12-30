import SourceColsShape
set_option autoImplicit false
namespace Foundations.Machine.SourceCols
open Tableau Agency Sweep Fetch
variable {I : Type} {m : Nat}

/-- 查询栈容纳一条子式的完整键。命中或失配后都先清空查询，再写入本列。 -/
def pop : Cmd (Sweep.Reg I) := .act fun _ i => match i with
  | .query => .pop
  | _ => .keep

def drain : Cmd (Sweep.Reg I) := .loop (fun v => (v .query).isSome) pop

def push (b : Bool) : Cmd (Sweep.Reg I) := .act fun _ i => match i with
  | .dst => .push b
  | _ => .keep

def output (size b : Bool) : Cmd (Sweep.Reg I) :=
  if size && b then .seq (push true) (.seq (push true) (push true)) else push (size || b)

def finish (size b : Bool) : Cmd (Sweep.Reg I) := .seq drain (output size b)

def probe (size : Bool) : Word → Cmd (Sweep.Reg I)
  | [] => finish size true
  | b::bs => .branch (fun v => decide (v .query = some b)) (.seq pop (probe size bs))
      (finish size false)

def loop (size : Bool) : Cmd (Sweep.Reg I) :=
  .loop source (.seq Sweep.next (probe size (signature size)))

def publish : Cmd (Sweep.Reg I) := .loop (fun v => (v .dst).isSome) (.act fun v i =>
  match i with
  | .dst => .pop
  | .ans => save (v .dst)
  | _ => .keep)

def mapKeys (size : Bool) : Cmd (Sweep.Reg I) :=
  .seq (loop size) (.seq (restore false) publish)

variable (u : Data I) (s h d q : Word)

abbrev cell := mem u [] [] s h [] d q []

theorem pop_run (x : Bool) : Exec pop (cell u s h d (x::q)) (cell u s h d q) 1 := by
  apply act_eq
  intro i;cases i <;> rfl

theorem drained : Exec drain (cell u s h d q) (cell u s h d []) (2*q.length+1) := by
  induction q with
  | nil => exact .done rfl
  | cons x q ih =>
    rw [List.length_cons,show 2*q.length.succ+1=1+(2*q.length+1)+1 by omega]
    exact .more rfl (pop_run ..) ih

theorem push_run (x : Bool) : Exec (push x) (cell u s h d []) (cell u s h (x::d) []) 1 := by
  apply act_eq
  intro i;cases i <;> rfl

theorem finished (size b : Bool) : Within (finish size b) (cell u s h d q)
    (cell u s h ((block size b).reverse ++ d) []) (2*q.length+7) := by
  cases size <;> cases b
  · exact ⟨_,.seq (drained ..) (push_run _ _ _ _ false),by omega⟩
  · exact ⟨_,.seq (drained ..) (push_run _ _ _ _ true),by omega⟩
  · exact ⟨_,.seq (drained ..) (push_run _ _ _ _ true),by omega⟩
  · exact ⟨_,.seq (drained ..) (.seq (push_run _ _ _ _ true)
      (.seq (push_run _ _ _ _ true) (push_run _ _ _ _ true))),by omega⟩

theorem probed (size : Bool) (xs : Word) : Within (probe size xs) (cell u s h d q)
    (cell u s h ((block size (matchesHead xs q)).reverse ++ d) [])
    (2*q.length+3*xs.length+7) := by
  induction xs generalizing q with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.add_zero] using finished u s h d q size true
  | cons b bs ih =>
    cases q with
    | nil =>
      obtain ⟨_,e,l⟩ := finished u s h d [] size false
      rw [List.length_cons]
      exact ⟨_,.no rfl e,by omega⟩
    | cons x q =>
      rw [List.length_cons,List.length_cons,matchesHead]
      by_cases a : b=x
      · subst x
        rw [if_pos rfl]
        obtain ⟨_,e,l⟩ := ih q
        exact ⟨_,.yes (decide_eq_true rfl) (.seq (pop_run ..) e),by omega⟩
      · rw [if_neg a]
        obtain ⟨_,e,l⟩ := finished u s h d (x::q) size false
        rw [List.length_cons] at l
        refine ⟨_,.no ?_ e,by omega⟩
        exact decide_eq_false (fun z => a (Option.some.inj z).symm)

theorem processed (size : Bool) (xs : List (Formula (Fin m))) :
    Within (loop size) (cell u (pack Keys.key xs) h d [])
      (cell u [] ((pack Keys.key xs).reverse ++ h) ((stream size xs).reverse ++ d) [])
      (36*(pack Keys.key xs).length+1) := by
  induction xs generalizing d h with
  | nil => exact ⟨1,.done rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    let tail := pack Keys.key xs
    let hist := (field (Keys.key x)).reverse ++ h
    have a := next_key u [] [] tail h d (Keys.key x)
    have b := probed u tail hist d (Keys.key x) size (signature size)
    rw [code_label] at b
    obtain ⟨j,p,l⟩ := b
    obtain ⟨k,e,z⟩ := ih hist ((block size (label size x)).reverse ++ d)
    rw [pack,stream,List.reverse_append,List.reverse_append,List.append_assoc,List.append_assoc,
      List.length_append,Fetch.width]
    have g : (signature size).length ≤ 7 := by cases size <;> decide
    exact ⟨_,.more (Fetch.nonempty ..) (.seq a p) e,by omega⟩

theorem published (a : Word) :
    Exec publish (mem u [] [] s [] [] d [] a) (mem u [] [] s [] [] [] [] (d.reverse ++ a))
      (2*d.length+1) := by
  induction d generalizing a with
  | nil => exact .done rfl
  | cons x d ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons,
      show 2*d.length.succ+1=1+(2*d.length+1)+1 by omega]
    refine .more rfl ?_ (ih (x::a))
    apply act_eq
    intro i;cases i <;> rfl

theorem map_run (size : Bool) (xs : List (Formula (Fin m))) :
    Within (mapKeys size) (cell u (pack Keys.key xs) [] [] [])
      (mem u [] [] (pack Keys.key xs) [] [] [] [] (stream size xs))
      (38*(pack Keys.key xs).length+6*xs.length+5) := by
  let w := pack Keys.key xs
  let a := stream size xs
  have p := processed u [] [] size xs
  simp only [List.append_nil] at p
  have e := restored u [] [] [] w.reverse a.reverse false
  have r := published u w a.reverse []
  simp only [Bool.false_eq_true,if_false,List.reverse_reverse,List.append_nil,List.length_reverse] at e r
  have b : a.length ≤ 3*xs.length := length_stream size xs
  exact (p.seq (e.within.seq r.within)).weaken (by dsimp only [w]; omega)

end Foundations.Machine.SourceCols
