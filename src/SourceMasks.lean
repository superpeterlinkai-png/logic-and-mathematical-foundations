import SourceSections
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Foundations.Machine.SourceMasks
open Agency Tableau Front Retain Sweep
open SourceCols (number numbered)
variable {I : Type} {m : Nat} [DecidableEq I]

/-- 子式位、主体位、左侧和右侧的 grand 位严格沿 Keys.row 的次序拼接。 -/
def mask (action : Bool) (k j z : I) : Retain.Test I :=
  Front.append (formulaBits action k z) (Front.append (position j z)
    (Front.append (grandBits action false k j z) (grandBits action true k j z)))

def target (action : Bool) (f : Formula (Fin (m+1))) (i : Fin (m+1)) :=
  if action then Masks.actMask f (holders 0) i else Masks.idealMask f i

theorem mask_run {d : Data I} {k j z : I} {f : Formula (Fin (m+1))} {i : Fin (m+1)}
    (action : Bool) (a : d k=Retain.columns f) (u : d j=numbered (m+1)) (e : d z=number i) :
    Out (scale f) 11 (mask action k j z) d (target action f i) := by
  have h := scaled f
  have t := (grand_run action false a u e).pair (grand_run action true a u e) h
  have c := (position_run f u e).pair t h
  have z := (formula_run action a e).pair c h
  cases action <;> exact z

def allMasks (action : Bool) (k j : I) : Retain.Test I :=
  flat j (Front.wrap (mask action (some k) (some j) none))

def allTags (ought : Bool) (j : I) : Retain.Test I :=
  flat j (Front.wrap (tagger ought none))

def allPairs (action : Bool) (k j : I) : Retain.Test I :=
  flat j (Front.wrap (Front.append (mask action (some k) (some j) none) (tagger (!action) none)))

variable (d : Data I) (k j : I) (f : Formula (Fin (m+1)))

theorem allMasks_run (action : Bool) (a : d k=Retain.columns f) (u : d j=numbered (m+1)) :
    Writes (allMasks action k j) d (pack (target action f) (BitSyntax.agentsList (m+1)))
      (Keys.limit f ^ 100) := by
  apply arrive (r:=14) (f:=f) _ (by decide)
  rw [allMasks]
  apply packed (r:=11) (key:=number) _ _ _ _ (scaled f) u (num_range f u).fits
  intro i
  exact mask_run (d:=add d (number i)) (k:=some k) (j:=some j) (z:=none) (i:=i) action a u rfl

theorem allTags_run (ought : Bool) (u : d j=numbered (m+1)) :
    Writes (allTags ought j) d
      (pack (fun i => Masks.tag (mode ought i)) (BitSyntax.agentsList (m+1)))
      (Keys.limit f ^ 100) := by
  apply arrive (r:=5) (f:=f) _ (by decide)
  rw [allTags]
  apply packed (r:=2) (key:=number) _ _ _ _ (scaled f) u (num_range f u).fits
  intro i
  exact liftTag f _ ought none i rfl

theorem allPairs_run (action : Bool) (a : d k=Retain.columns f) (u : d j=numbered (m+1)) :
    Writes (allPairs action k j) d
      (pack (Masks.decorated (target action f) (mode (!action))) (BitSyntax.agentsList (m+1)))
      (Keys.limit f ^ 100) := by
  apply arrive (r:=15) (f:=f) _ (by decide)
  rw [allPairs]
  apply packed (r:=12) (key:=number) _ _ _ _ (scaled f) u (num_range f u).fits
  intro i
  have b := mask_run (d:=add d (number i)) (k:=some k) (j:=some j)
    (z:=none) (i:=i) action a u rfl
  have c := liftTag f (add d (number i)) (!action) none i rfl
  rw [Masks.decorated]
  exact Out.pair (r:=11) (s:=2) b c (scaled f)

def act (k j : I) := allMasks true k j
def ideal (k j : I) := allMasks false k j
def st (j : I) := allTags false j
def ot (j : I) := allTags true j
def actionPair (k j : I) := allPairs true k j
def idealPair (k j : I) := allPairs false k j

theorem act_run (col : d k=Retain.columns f) (num : d j=numbered (m+1)) :
    Writes (act k j) d
      (pack (Masks.actMask f (holders 0)) (BitSyntax.agentsList (m+1))) (Keys.limit f ^ 100) :=
  allMasks_run d k j f true col num

theorem ideal_run (col : d k=Retain.columns f) (num : d j=numbered (m+1)) :
    Writes (ideal k j) d
      (pack (Masks.idealMask f) (BitSyntax.agentsList (m+1))) (Keys.limit f ^ 100) :=
  allMasks_run d k j f false col num

theorem st_run (num : d j=numbered (m+1)) :
    Writes (st j) d
      (pack (fun i => Masks.tag (.stit i)) (BitSyntax.agentsList (m+1))) (Keys.limit f ^ 100) :=
  allTags_run d j f false num

theorem ot_run (num : d j=numbered (m+1)) :
    Writes (ot j) d
      (pack (fun i => Masks.tag (.ought i)) (BitSyntax.agentsList (m+1))) (Keys.limit f ^ 100) :=
  allTags_run d j f true num

theorem actionPair_run (col : d k=Retain.columns f) (num : d j=numbered (m+1)) :
    Writes (actionPair k j) d
      (pack (Masks.decorated (Masks.actMask f (holders 0)) .stit)
        (BitSyntax.agentsList (m+1))) (Keys.limit f ^ 100) :=
  allPairs_run d k j f true col num

theorem idealPair_run (col : d k=Retain.columns f) (num : d j=numbered (m+1)) :
    Writes (idealPair k j) d
      (pack (Masks.decorated (Masks.idealMask f) .ought)
        (BitSyntax.agentsList (m+1))) (Keys.limit f ^ 100) :=
  allPairs_run d k j f false col num

end Foundations.Machine.SourceMasks
