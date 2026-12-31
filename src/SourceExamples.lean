import SourceMasks
import MachineEval
set_option autoImplicit false

namespace Foundations.Machine.SourceExamples
open Tableau Agency Retain

/-- 在可执行栈机上跑至预算末，比较每条带，包括参数和已清空的工作带。 -/
def checked (p : Retain.Test Bool) (d : Data Bool) (n : Nat) (expected : Word) :=
  letI := p.dec
  letI := p.enum
  let start := (p.code.entry,Retain.bank d zero [])
  let z := thaw (iter (advance p.code.stack) n (freeze start))
  p.code.stack.halt z.1 &&
    (Enum.vals (A:=Port Bool p.Space)).all (fun r => z.2 r == Retain.bank d zero expected r)

def sample : Formula (Fin 2) :=
  .both (.modal (.stit 1) (.atom 0)) (.modal .grand (.atom 0))

def data (b : Bool) := if b then BitSyntax.packet sample else Retain.columns sample

def agentsTest :=
  checked (SourceCols.agents true) data (8*(data true).length+80) (SourceCols.numbered 2)

def stitTest :=
  checked (SourceCols.stitBits false) data (44*(data false).length+64)
    [false,true,false,false,false]

def widthTest :=
  checked (SourceCols.rowMarks false true) data
    (44*(data false).length+6*(data true).length+64) (Sweep.marks 9)

def tagTest (b : Bool) (n : Nat) :=
  checked (SourceMasks.tagger b true)
    (fun j => if j then Front.bars n else [false,true]) (40*n+60)
    (BitSyntax.put (2*n + if b then 3 else 2) [])

def tagCases :=
  [0,1,2,3,4,7,8,15,16].map (fun n => tagTest false n && tagTest true n)

def positions : Nat → Word → List Nat
  | _,[] => []
  | n,x::xs => if x then n::positions (n+1) xs else positions (n+1) xs

def masks :=
  let h := holders (0 : Fin 2)
  [Masks.actMask sample h 0,Masks.actMask sample h 1,
   Masks.idealMask sample 0,Masks.idealMask sample 1].map (positions 0)

end Foundations.Machine.SourceExamples
