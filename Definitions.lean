import Fine
set_option autoImplicit false
namespace Foundations.Definitions
open Agency Agency.Formula Tableau Recall
variable {I H : Type} [DecidableEq I]
variable {a f : Formula I} {t : Nat} {h : H}

def limit : Formula I → Nat
  | .atom p => p+1
  | .neg b | .modal _ b | .next b => limit b
  | .both b c | .untilF b c => max (limit b) (limit c)

theorem bounded (m : a ∈ parts f) : limit a ≤ limit f := by
  have mem {l r : List (Formula I)} (e : a ∈ l ++ r) : a ∈ l ∨ a ∈ r := by
    induction l with
    | nil => exact .inr e
    | cons b l ih =>
      cases e with
      | head => exact .inl (.head _)
      | tail _ w => exact (ih w).elim (fun k => .inl (.tail _ k)) Or.inr
  induction f with
  | atom p => simp [parts] at m;subst a;exact Nat.le_refl _
  | neg b ih | modal _ b ih | next b ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact Nat.le_refl _
    · exact ih e
  | both b c ih jh | untilF b c ih jh =>
    rcases List.mem_cons.mp m with rfl|e
    · exact Nat.le_refl _
    · rcases mem e with l|r
      · exact Nat.le_trans (ih l) (Nat.le_max_left _ _)
      · exact Nat.le_trans (jh r) (Nat.le_max_right _ _)

def index (a : Formula I) : List (Formula I) → Nat
  | [] => 0
  | b::bs => if a=b then 0 else index a bs+1

def fetch : List (Formula I) → Nat → Formula I
  | [],_ => atom 0
  | b::_,0 => b
  | _::bs,n+1 => fetch bs n

theorem located {xs : List (Formula I)} (m : a ∈ xs) :
    fetch xs (index a xs)=a ∧ index a xs < xs.length := by
  induction xs with
  | nil => cases m
  | cons b bs ih =>
    rw [index,List.length_cons]
    split
    · rename_i e;subst b;exact ⟨rfl,Nat.succ_pos _⟩
    · rename_i e;obtain ⟨p,q⟩ := ih ((List.mem_cons.mp m).resolve_left e)
      exact ⟨p,Nat.succ_lt_succ q⟩

def name (f a : Formula I) := limit f + index a (parts f)
def tag (f a : Formula I) : Formula I := atom (name f a)

theorem fresh (m : a ∈ parts f) :
    limit f ≤ name f a ∧ name f a < limit f + (parts f).length ∧
    fetch (parts f) (name f a - limit f)=a := by
  obtain ⟨u,l⟩ := located m
  unfold name
  exact ⟨by omega,by omega,by rw [Nat.add_sub_cancel_left,u]⟩

def rhs (f : Formula I) : Formula I → Formula I
  | .atom p => atom p
  | .neg b => neg (tag f b)
  | .next b => next (tag f b)
  | .modal k b => modal k (tag f b)
  | .both b c => both (tag f b) (tag f c)
  | .untilF b c => untilF (tag f b) (tag f c)

def imp (b c : Formula I) := neg (both b (neg c))
def rule (f a : Formula I) := both (imp (tag f a) (rhs f a)) (imp (rhs f a) (tag f a))
def yes : Formula I := imp (atom 0) (atom 0)
def rules (f : Formula I) : List (Formula I) → Formula I
  | [] => yes
  | b::bs => both (rule f b) (rules f bs)
def everywhere (a : Formula I) := modal .box (neg (untilF (neg a) yes))
def compile (f : Formula I) := both (tag f f) (everywhere (rules f (parts f)))

def shallow : Formula I → Prop
  | .atom _ => True
  | .neg b => shallow b
  | .both b c => shallow b ∧ shallow c
  | .modal _ b | .next b => ∃ p, b=atom p
  | .untilF b c => (∃ p, b=atom p) ∧ ∃ q, c=atom q

theorem shape (f : Formula I) (xs : List (Formula I)) :
    shallow (rules f xs) ∧ (parts (rules f xs)).length ≤ 16 * xs.length + 5 := by
  induction xs with
  | nil => simp [rules,yes,imp,shallow,parts]
  | cons a xs ih =>
    have h : shallow (rule f a) ∧ (parts (rule f a)).length ≤ 15 := by
      cases a <;> simp [shallow,rule,imp,rhs,tag,parts]
    refine ⟨⟨h.1,ih.1⟩,?_⟩
    change ((parts (rule f a) ++ parts (rules f xs)).length+1) ≤ 16*(xs.length+1)+5
    rw [List.length_append]
    omega

theorem length (f : Formula I) :
    (parts (compile f)).length ≤ 16 * (parts f).length + 16 := by
  have h := (shape f (parts f)).2
  simp only [compile,everywhere,tag,yes,imp,parts,List.length_cons,List.length_append,List.length_nil]
  omega

def setVal (M : Model I H) (w : Val H) : Model I H := ⟨M.slice,M.frame,w⟩
def agrees (M : Model I H) (f : Formula I) (w : Val H) :=
  ∀ p, p < limit f → w p = M.atom p

def annotate (M : Model I H) (f : Formula I) : Val H :=
  fun j s g => if j < limit f ∨ limit f + (parts f).length ≤ j then M.atom j s g
    else M.Holds (fetch (parts f) (j-limit f)) g s

theorem unchanged (M : Model I H) : agrees M f (annotate M f) :=
  fun _ l => by funext s g;simp [annotate,l]

theorem outside (M : Model I H) (p : Nat) (k : limit f + (parts f).length ≤ p) :
    annotate M f p=M.atom p := by funext s g;simp [annotate,k]

theorem value (M : Model I H) (m : a ∈ parts f) (s : Nat) (g : H) :
    annotate M f (name f a) s g ↔ M.Holds a g s := by
  have new : ¬(name f a < limit f ∨ limit f + (parts f).length ≤ name f a) := by
    have b := fresh m; omega
  simp only [annotate,if_neg new,(fresh m).2.2]

theorem rightValue (M : Model I H) (m : a ∈ parts f) (s : Nat) (g : H) :
    (setVal M (annotate M f)).Holds (rhs f a) g s ↔ M.Holds a g s := by
  cases a with
  | atom p =>
    have e : p < limit f := bounded m
    simp [setVal,rhs,Model.Holds,annotate,e]
  | next b | neg b | modal _ b =>
    have l := downward m b (.tail _ (self_part b))
    simp only [rhs,tag,Model.Holds,setVal,value M l]
    <;> exact Iff.rfl
  | both b c | untilF b c =>
    have l := downward m b (.tail _ (List.mem_append_of_mem_left _ (self_part b)))
    have r := downward m c (.tail _ (List.mem_append_of_mem_right _ (self_part c)))
    simp only [rhs,tag,Model.Holds,setVal,Until,value M l,value M r]

theorem laws (M : Model I H) (f : Formula I) (xs : List (Formula I)) (s : Nat) (g : H) :
    M.Holds (rules f xs) g s ↔ ∀ b ∈ xs, (M.atom (name f b) s g ↔ M.Holds (rhs f b) g s) := by
  induction xs with
  | nil => simp [rules,yes,imp,Model.Holds]
  | cons b bs ih =>
    simp [rules,rule,imp,tag,Model.Holds,ih,iff_def,and_assoc]

def available (M : Model I H) (f : Formula I) (h : H) (t : Nat) :=
  ∀ g, M.slice t h g → ∀ s, t ≤ s → ∀ b ∈ parts f,
    M.atom (name f b) s g ↔ M.Holds (rhs f b) g s

theorem globally (M : Model I H) (f : Formula I) :
    M.Holds (everywhere (rules f (parts f))) h t ↔ available M f h t := by
  simp [available,everywhere,Model.Holds,Model.Rel,Until,yes,imp,laws]

theorem build (M : Model I H) (f : Formula I) :
    available (setVal M (annotate M f)) f h t :=
  fun _ _ _ _ _ m => (value M m _ _).trans (rightValue M m _ _).symm

theorem inside (M : Model I H) (i : I) (s : Nat) (k : Mode I) (g z : H)
    (e : M.Rel s k g z) : M.slice s g z := by
  cases k with
  | box => exact e
  | stit j => exact M.frame.d1 j _ _ _ e
  | grand => exact M.frame.d1 i _ _ _ (e i)
  | ought j => exact M.frame.d5 j _ _ _ e

theorem read (i : I) (M : Model I H) {w : Val H} (ag : agrees M f w)
    (ok : available (setVal M w) f h t) (a : Formula I) (m : a ∈ parts f)
    (s : Nat) (le : t ≤ s) (g : H) (rel : M.slice t h g) :
    w (name f a) s g ↔ M.Holds a g s := by
  induction a generalizing s g with
  | atom p =>
    apply (ok g rel s le _ m).trans
    change w p s g ↔ M.atom p s g
    rw [ag p (bounded m)]
  | neg a ih =>
    exact (ok g rel s le _ m).trans (not_congr (ih (downward m _ (.tail _ (self_part a))) s le g rel))
  | next a ih =>
    exact (ok g rel s le _ m).trans
      (ih (downward m _ (.tail _ (self_part a))) (s+1) (Nat.le.step le) g rel)
  | modal k a ih =>
    apply (ok g rel s le _ m).trans
    change (∀ z, M.Rel s k g z → w (name f a) s z) ↔ ∀ z, M.Rel s k g z → M.Holds a z s
    have e (z : H) (u : M.Rel s k g z) :=
      ih (downward m _ (.tail _ (self_part a))) s le z ((M.frame.boxEq t).trans rel
        (past (forget i M.frame) t s g z le (inside M i s k g z u)))
    exact ⟨fun b z u => (e z u).mp (b z u),fun b z u => (e z u).mpr (b z u)⟩
  | both a b ih jh =>
    have l := downward m a (.tail _ (List.mem_append_of_mem_left _ (self_part a)))
    have r := downward m b (.tail _ (List.mem_append_of_mem_right _ (self_part b)))
    exact (ok g rel s le _ m).trans (and_congr (ih l s le g rel) (jh r s le g rel))
  | untilF a b ih jh =>
    have l := downward m a (.tail _ (List.mem_append_of_mem_left _ (self_part a)))
    have r := downward m b (.tail _ (List.mem_append_of_mem_right _ (self_part b)))
    apply (ok g rel s le _ m).trans
    simp only [rhs,tag,Model.Holds,Until,setVal]
    constructor
    · rintro ⟨n,lo,hit,pre⟩
      exact ⟨n,lo,(ih l n (Nat.le_trans le lo) g rel).mp hit,fun j x y =>
        (jh r j (Nat.le_trans le x) g rel).mp (pre j x y)⟩
    · rintro ⟨n,lo,hit,pre⟩
      exact ⟨n,lo,(ih l n (Nat.le_trans le lo) g rel).mpr hit,fun j x y =>
        (jh r j (Nat.le_trans le x) g rel).mpr (pre j x y)⟩

theorem unique (i : I) (M : Model I H) {w u : Val H} (aw : agrees M f w) (au : agrees M f u)
    (lw : available (setVal M w) f h t) (lu : available (setVal M u) f h t)
    (m : a ∈ parts f) {s : Nat} (le : t ≤ s) {g : H} (rel : M.slice t h g) :
    w (name f a) s g ↔ u (name f a) s g :=
  (read i M aw lw a m s le g rel).trans (read i M au lu a m s le g rel).symm

theorem conservative (i : I) (M : Model I H) (f : Formula I) (h : H) (t : Nat) :
    M.Holds f h t ↔ ∃ w, agrees M f w ∧ (setVal M w).Holds (compile f) h t := by
  constructor
  · intro p
    exact ⟨annotate M f,unchanged _,(value M (self_part f) t h).mpr p,
      (globally _ _).mpr (build _ _)⟩
  · rintro ⟨w,e,b,l⟩
    exact (read i M e ((globally _ _).mp l) f (self_part f) t (Nat.le_refl _)
      h ((M.frame.boxEq t).refl _)).mp b

theorem sat_iff (i : I) (f : Formula I) : Sat (compile f) ↔ Sat f := by
  constructor
  · rintro ⟨S,M,g,s,b,l⟩
    exact ⟨S,M,g,s,(read i M (w:=M.atom) (fun _ _ => rfl)
      (f:=f) (h:=g) (t:=s) ((globally M f).mp l) f (self_part f) s (Nat.le_refl _)
      g ((M.frame.boxEq s).refl _)).mp b⟩
  · rintro ⟨S,M,g,s,e⟩
    obtain ⟨w,_,l⟩ := (conservative i M f g s).mp e
    exact ⟨S,setVal M w,g,s,l⟩

def challenge (a : Formula I) := both (neg (tag a a)) (everywhere (rules a (parts a)))

theorem invalid_iff (i : I) (a : Formula I) : Sat (challenge a) ↔ Sat (neg a) := by
  constructor
  · rintro ⟨S,M,g,s,b,l⟩
    exact ⟨S,M,g,s,fun e => b ((read i M (w:=M.atom) (fun _ _ => rfl)
      (f:=a) (h:=g) (t:=s) ((globally M a).mp l) a (self_part a) s (Nat.le_refl _)
      g ((M.frame.boxEq s).refl _)).mpr e)⟩
  · rintro ⟨S,M,g,s,e⟩
    exact ⟨S,setVal M (annotate M a),g,s,
      fun b => e ((value M (self_part a) s g).mp b),(globally _ _).mpr (build _ _)⟩

theorem check_iff [Enum I] (i : I) (f : Formula I) :
    decideDTDS i (compile f) = true ↔ Sat f :=
  (decideDTDS_iff i _).trans (sat_iff i f)
theorem refute_check [Enum I] (i : I) (a : Formula I) :
    decideDTDS i (challenge a) = decideDTDS i (neg a) := by
  have e := ((decideDTDS_iff i _).trans (invalid_iff i a)).trans (decideDTDS_iff i _).symm
  simpa using e

theorem old (a : Singleton.F) : Singleton.Provable a ↔
    decideDTDS false (challenge (Fine.keep a)) = false := by
  rw [refute_check];exact Fine.decide_iff a

theorem repaired (a : Singleton.F) : Repair.Repaired a ↔
    decideDTDS false (challenge (Repair.Pair.up a)) = false := by
  rw [refute_check];exact Fine.repaired_decide_iff a

/-- A single incorrectly labelled subformula in the accessible region
    forces some explicit local clause to fail in that region. -/
theorem locate (i : I) (M : Model I H) {w : Val H} (ag : agrees M f w)
    (m : a ∈ parts f) {s : Nat} (le : t ≤ s) {g : H} (rel : M.slice t h g)
    (bad : ¬(w (name f a) s g ↔ M.Holds a g s)) :
    ∃ z, M.slice t h z ∧ ∃ u, t ≤ u ∧ ∃ b ∈ parts f, ¬ (setVal M w).Holds (rule f b) z u := by
  apply Classical.byContradiction
  intro n
  apply bad
  apply read i M ag (h:=h) (t:=t) _ a m s le g rel
  intro z hz u hu b mb
  have e : (setVal M w).Holds (rule f b) z u :=
    Classical.byContradiction fun r => n ⟨z,hz,u,hu,b,mb,r⟩
  simpa [rule,imp,tag,Model.Holds,iff_def] using e
end Foundations.Definitions
