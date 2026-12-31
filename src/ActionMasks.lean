import RetainMask
import RetainBits
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.Masks
open Tableau Agency
attribute [local instance] columnEnum
variable {m : Nat} {f : Formula (Fin m)}

def actionRow (f : Formula (Fin m)) (d : Holders (Fin m)) (i : Fin m) : Row f :=
  ((fun j => decide (top j.val=some (.stit i)),fun j => decide (j=i)),
   (fun _ => decide (i=d.l),fun _ => decide (i=d.r)))

def idealRow (f : Formula (Fin m)) (i : Fin m) : Row f :=
  ((fun _ => false,fun j => decide (j=i)), (fun _ => false,fun _ => false))

def actMask (f : Formula (Fin m)) (d : Holders (Fin m)) (i : Fin m) :=
  Keys.row (actionRow f d i)

def idealMask (f : Formula (Fin m)) (i : Fin m) := Keys.row (idealRow f i)

def tag (a : Mode (Fin m)) := BitSyntax.put (BitSyntax.mode a) []

def decorated (k : Fin m → Word) (a : Fin m → Mode (Fin m)) (i : Fin m) :=
  k i ++ tag (a i)

end Foundations.Machine.Masks
