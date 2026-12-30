import FrontOutput
import RetainCopy
set_option autoImplicit false
namespace Foundations.Machine.Front
open Tableau Retain
variable {I S T : Type}

def constants : Word → Cmd (Port I Bool)
  | [] => .act fun _ _ => .keep
  | b::bs => .seq (constants bs) (Retain.put b)

def literal (I : Type) (x : Word) : Retain.Test I :=
  ⟨Bool,inferInstance,inferInstance,constants x⟩

theorem literal_run (d : Data I) (x : Word) : Writes (literal I x) d x (2*x.length+1) := by
  induction x with
  | nil => exact (Exec.act _ _).within
  | cons x xs ih =>
    have a : Exec (Retain.put (S:=Bool) x) (Retain.bank d zero xs)
        (Retain.bank d zero (x::xs)) 1 := by
      apply Fetch.act_eq;intro i;cases i <;> rfl
    exact (Within.seq ih a.within).weaken (by rw [List.length_cons];omega)

def sourceWire [DecidableEq I] (k : I) : Wiring Trio (Port I Bool) where
  read i := match i with
    | .src => .arg k
    | .tmp => .pad false
    | .dst => .out
  write i := match i with
    | .arg j => if j=k then some .src else none
    | .pad false => some .tmp
    | .pad true => none
    | .out => some .dst
  law i := by cases i <;> simp

def var [DecidableEq I] (k : I) : Retain.Test I :=
  ⟨Bool,inferInstance,inferInstance,(sourceWire k).link (.seq pull returnCopy)⟩

theorem var_run [DecidableEq I] (d : Data I) (k : I) :
    Writes (var k) d (d k) (4*(d k).length+3) := by
  have e (w : Word) :
      (sourceWire k).embed (Retain.bank d zero []) (trio (d k) [] w)=Retain.bank d zero w := by
    funext i;cases i with
    | arg j => by_cases h : j=k <;> simp [Wiring.embed,sourceWire,h,trio,Retain.bank]
    | pad b => cases b <;> rfl
    | out => rfl
  have a := (sourceWire k).run (Retain.bank d zero []) (duplicate (d k) [])
  rw [List.append_nil,e,e] at a
  exact a.within

/-- 两个子程序各有独立的工作带，保留的中间词与倒序缓冲区另列。 -/
inductive Area (S T : Type) where
  | a (x : S)
  | b (x : T)
  | saved
  | rev
  deriving DecidableEq

instance areas [Enum S] [Enum T] : Enum (Area S T) where
  vals := .saved :: .rev :: (Enum.vals.map Area.a ++ Enum.vals.map Area.b)
  all i := by
    cases i with
    | saved => exact .head _
    | rev => exact .tail _ (.head _)
    | a x => exact .tail _ (.tail _ (List.mem_append_of_mem_left _
        (List.mem_map.mpr ⟨x,Enum.all x,rfl⟩)))
    | b x => exact .tail _ (.tail _ (List.mem_append_of_mem_right _
        (List.mem_map.mpr ⟨x,Enum.all x,rfl⟩)))

def room (x y : Word) : Data (Area S T)
  | .saved => x
  | .rev => y
  | _ => []

def storeWire : Wiring (Port I S) (Port I (Area S T)) where
  read i := match i with
    | .arg j => .arg j
    | .pad s => .pad (.a s)
    | .out => .pad .saved
  write i := match i with
    | .arg j => some (.arg j)
    | .pad (.a s) => some (.pad s)
    | .pad .saved => some .out
    | _ => none
  law i := by cases i <;> rfl

def bindWire : Wiring (Port (Option I) T) (Port I (Area S T)) where
  read i := match i with
    | .arg (some j) => .arg j
    | .arg none => .pad .saved
    | .pad t => .pad (.b t)
    | .out => .out
  write i := match i with
    | .arg j => some (.arg (some j))
    | .pad .saved => some (.arg none)
    | .pad (.b t) => some (.pad t)
    | .out => some .out
    | _ => none
  law i := by cases i with
    | arg j => cases j <;> rfl
    | _ => rfl

def tailWire : Wiring (Port I T) (Port I (Area S T)) where
  read i := match i with
    | .arg j => .arg j
    | .pad t => .pad (.b t)
    | .out => .out
  write i := match i with
    | .arg j => some (.arg j)
    | .pad (.b t) => some (.pad t)
    | .out => some .out
    | _ => none
  law i := by cases i <;> rfl

variable {d : Data I} {x y : Word} {m n : Nat}

theorem stored {p : Cmd (Port I S)}
    (a : Within p (Retain.bank d zero []) (Retain.bank d zero x) m) :
    Within ((storeWire (T:=T)).link p) (Retain.bank d zero [])
      (Retain.bank d (room x []) []) m := by
  have u := (storeWire (T:=T)).bounded zero a
  have e : (storeWire (T:=T)).embed zero (Retain.bank d (zero (S:=S)) [])=Retain.bank d zero [] := by
    funext i; cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  have r : (storeWire (T:=T)).embed zero (Retain.bank d (zero (S:=S)) x)=
      Retain.bank d (room x []) [] := by
    funext i; cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [e,r] at u
  exact u

theorem used {p : Cmd (Port (Option I) T)}
    (a : Within p (Retain.bank (add d x) zero []) (Retain.bank (add d x) zero y) n) :
    Within ((bindWire (S:=S)).link p) (Retain.bank d (room x []) [])
      (Retain.bank d (room x []) y) n := by
  have e (w : Word) : (bindWire (S:=S)).embed zero (Retain.bank (add d x) (zero (S:=T)) w)=
      Retain.bank d (room x []) w := by
    funext i; cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e y]
  exact bindWire.bounded zero a

theorem tail_run {p : Cmd (Port I T)}
    (a : Within p (Retain.bank d zero []) (Retain.bank d zero y) n) :
    Within ((tailWire (S:=S)).link p) (Retain.bank d (room x []) [])
      (Retain.bank d (room x []) y) n := by
  let b := Retain.bank d (room (S:=S) (T:=T) x []) []
  have e (w : Word) : tailWire.embed b (Retain.bank d (zero (S:=T)) w)=
      Retain.bank d (room x []) w := by
    funext i; cases i with
    | pad j => cases j <;> rfl
    | _ => rfl
  rw [← e [],← e y]
  exact tailWire.bounded b a

def bind (p : Retain.Test I) (q : Retain.Test (Option I)) : Retain.Test I :=
  letI := p.dec
  letI := q.dec
  letI := p.enum
  letI := q.enum
  ⟨Area p.Space q.Space,inferInstance,inferInstance,
    .seq (storeWire.link p.code) (.seq (bindWire.link q.code) (erase .saved))⟩

theorem Writes.bind_run {p : Retain.Test I} {q : Retain.Test (Option I)}
    (a : Writes p d x m) (b : Writes q (add d x) y n) :
    Writes (bind p q) d y (m+n+2*x.length+3) := by
  letI := p.dec
  letI := q.dec
  have z : Exec (erase (Area.saved (S:=p.Space) (T:=q.Space)))
      (Retain.bank d (room x []) y) (Retain.bank d zero y) (2*x.length+1) := by
    apply erase_run
    · rfl
    · intro i h;cases i <;> first | rfl | contradiction
  exact ((stored a).seq ((used b).seq z.within)).weaken (by omega)

end Foundations.Machine.Front
