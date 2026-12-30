import QueryBounds
import SourceMasks
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
namespace Foundations.Machine.Query
open Tableau Agency Retain Masks
attribute [local instance] columnEnum Enum.eqDec
variable {I : Type} {m N : Nat} {f : Formula (Fin m)} {T : Table f} {a : Holders (Fin m)}
  {d : Data I} {b : Fields I} {r k t l x y j p q : I} {v : Row f} {u s : Col f}
  [DecidableEq I]

abbrev O8 (I : Type) := Option (Option (O3 (O3 I)))

def finalFields (live : I) : Fields (O8 I) :=
  ⟨(some (some (some (some (some (some (some (some live)))))))),
   (some (some (some (some (some (some (some none))))))),
   (some (some (some (some (some none))))),
   (some (some (some (some none)))),
   (some (some (some none))),
   (some (some none)),
   (some none),
   none⟩

def goodAt (k live : I) : Retain.Test I :=
  Front.bind (Front.columns k) <|
  Front.bind (SourceCols.agents (some k)) <|
  Front.bind (SourceMasks.act (some none) none) <|
  Front.bind (SourceMasks.ideal (some (some none)) (some none)) <|
  Front.bind (SourceMasks.st (some (some none))) <|
  Front.bind (SourceMasks.ot (some (some (some none)))) <|
  Front.bind (SourceMasks.actionPair (some (some (some (some (some none))))) (some (some (some (some none))))) <|
  Front.bind (SourceMasks.idealPair (some (some (some (some (some (some none)))))) (some (some (some (some (some none)))))) <|
  (good (finalFields live)).prog

def cost := 5308

attribute [local instance] goodDec

theorem goodAt_run (d : Data I) (k live : I) (f : Formula (Fin (m+1))) (T : Table f)
    (hk : d k=BitSyntax.packet f) (ha : d live=Sweep.pack Keys.row (Enum.vals.filter T)) :
    Fast (Keys.limit f) cost (goodAt k live) d (decide (Good (holders (0 : Fin (m+1))) T)) := by
  have h := large_limit f
  let holder := holders (0 : Fin (m+1))
  let d₁ := add d (Retain.columns f)
  let d₂ := add d₁ (SourceCols.numbered (m+1))
  have a := Front.columns_run d k f hk
  have b := SourceCols.agents_run d₁ (some k) f hk
  let w1 := Sweep.pack (actMask f holder) (BitSyntax.agentsList (m+1))
  have e1 := SourceMasks.act_run d₂ (some none) none f rfl rfl
  let d₃ := add d₂ w1
  let w2 := Sweep.pack (idealMask f) (BitSyntax.agentsList (m+1))
  have e2 := SourceMasks.ideal_run d₃ (some (some none)) (some none) f rfl rfl
  let d₄ := add d₃ w2
  let w3 := Sweep.pack (fun i => Masks.tag (.stit i)) (BitSyntax.agentsList (m+1))
  have e3 := SourceMasks.st_run d₄ (some (some none)) f rfl
  let d₅ := add d₄ w3
  let w4 := Sweep.pack (fun i => Masks.tag (.ought i)) (BitSyntax.agentsList (m+1))
  have e4 := SourceMasks.ot_run d₅ (some (some (some none))) f rfl
  let d₆ := add d₅ w4
  let w5 := Sweep.pack (decorated (actMask f holder) Mode.stit) (BitSyntax.agentsList (m+1))
  have e5 := SourceMasks.actionPair_run d₆ (some (some (some (some (some none))))) (some (some (some (some none)))) f rfl rfl
  let d₇ := add d₆ w5
  let w6 := Sweep.pack (decorated (idealMask f) Mode.ought) (BitSyntax.agentsList (m+1))
  have e6 := SourceMasks.idealPair_run d₇ (some (some (some (some (some (some none)))))) (some (some (some (some (some none))))) f rfl rfl
  let d₈ := add d₇ w6
  have g := assembled (finalFields live) holder T d₈ ha rfl rfl rfl rfl rfl rfl rfl
    e1.length e2.length e3.length e4.length e5.length e6.length
  have z₆ := use_one e6 g h
  have z₅ := use_one e5 z₆ h
  have z₄ := use_one e4 z₅ h
  have z₃ := use_one e3 z₄ h
  have z₂ := use_one e2 z₃ h
  have z₁ := use_one e1 z₂ h
  have y := use_one b z₁ h
  have w := use_one a y h
  exact w

end Foundations.Machine.Query
