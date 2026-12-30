import RetainPorts
set_option autoImplicit false

namespace Foundations.Machine.Front
variable {I : Type}

def Writes (p : Retain.Test I) (d : Data I) (w : Word) (n : Nat) :=
  Within p.code (Retain.bank d Retain.zero []) (Retain.bank d Retain.zero w) n

theorem Writes.weaken {p : Retain.Test I} {d : Data I} {w : Word} {n m : Nat}
    (a : Writes p d w n) (e : n ≤ m) : Writes p d w m := Within.weaken a e

end Foundations.Machine.Front

