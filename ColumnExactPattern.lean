import ColumnExactLocal

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

namespace Foundations.Machine.Bounded
open Alternation Encoding Recall BitSyntax BinaryTree PrintLower
variable {X : Type} {n : X → Nat} {a : X → Word} {f g : X → BForm}

namespace Safety
open Blocks Two.Grid

def build (x y z a b t : BForm) :=
  query (.conj (.conj x (.conj y (always z))) (.conj a (always b))) t

def unG (u : BForm) := left (left (left u))
def vx (u : BForm) := left (left (left (left u)))
def vy (u : BForm) := left (right (left (left (left u))))
def vz (u : BForm) := unG (right (right (left (left (left u)))))
def va (u : BForm) := left (right (left (left u)))
def vb (u : BForm) := unG (right (right (left (left u))))
def vt (u : BForm) := left (left (unG (right (left u))))

def check (u : BForm) :=
  localCheck (vx u) && (localCheck (vy u) && (localCheck (vz u) &&
    (localCheck (va u) && (localCheck (vb u) && (localCheck (vt u) &&
      decide (raw u=raw (build (vx u) (vy u) (vz u) (va u) (vb u) (vt u))))))))

theorem check_iff (f : BForm) : check f=true ↔ TwoColumn.SafetyShape f := by
  simp only [check,Bool.and_eq_true,local_iff,decide_eq_true_eq,Fragment.raw_inj]
  constructor
  · rintro ⟨hx,hy,hz,ha,hb,ht,e⟩
    exact ⟨_,_,_,_,_,_,hx,hy,hz,ha,hb,ht,e⟩
  · rintro ⟨x,y,z,a,b,t,hx,hy,hz,ha,hb,ht,rfl⟩
    exact ⟨hx,hy,hz,ha,hb,ht,rfl⟩

theorem local_profile {f : BForm} (h : TwoColumn.Local f) : depth f=0 ∧ extent f=1 := by
  induction h with
  | p => exact ⟨rfl,rfl⟩
  | step _ ih | no _ ih => exact ih
  | @both p q _ _ ih jh =>
    change max (depth p) (depth q)=0 ∧ max (extent p) (extent q)=1
    rw [ih.1,ih.2,jh.1,jh.2]
    decide

theorem profile {f : BForm} (h : TwoColumn.SafetyShape f) :
    (scopes f).length=2 ∧ depth f=2 ∧ extent f=1 := by
  obtain ⟨x,y,z,a,b,t,hx,hy,hz,ha,hb,ht,rfl⟩ := h
  obtain ⟨dx,ex⟩ := local_profile hx
  obtain ⟨dy,ey⟩ := local_profile hy
  obtain ⟨dz,ez⟩ := local_profile hz
  obtain ⟨da,ea⟩ := local_profile ha
  obtain ⟨db,eb⟩ := local_profile hb
  obtain ⟨dt,et⟩ := local_profile ht
  refine shape ?_ dt ?_ et
  · simp only [always,implies,sometimes,truth,depth,dx,dy,dz,da,db];rfl
  · unfold extent at *
    simp only [always,implies,sometimes,truth,embed,Definitions.limit,ex,ey,ez,ea,eb];rfl

end Safety

end Foundations.Machine.Bounded
