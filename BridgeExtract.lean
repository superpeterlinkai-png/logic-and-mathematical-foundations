import Bridge
set_option autoImplicit false
namespace Foundations.Bridge
open Recall Recall.BForm Layers Encoding Lasso
variable {f : BForm} {H I : Type} {s : Slice H} {v : Val H} {g : H}

/-- Every class separated from g is stable from its separation on. -/
def Stable (s : Slice H) (g : H) :=
  ∀ w t, ¬s t g w → ∀ j, t ≤ j → s j w=s t w

theorem fixed_good (f : BForm) (m : Memory s) (v : Val H) (g w : H) (base t : Nat)
    (e : ∀ i, t ≤ i → s (base+i) g w) :
    (graph bit R _ (previous f m v g base)).Good f (track f s v w base) t :=
  ⟨fun i b => ⟨⟨w,e i b,rfl⟩,connects f s v w (base+i)⟩,
    actualFair _ _ _ _ _ _ _ _ (whole f)⟩

def mainPool (f : BForm) (s : Slice H) (v : Val H) (g : H) (n : Nat) : Pool f :=
  fun q => ∃ w, s n g w ∧ q=row f s v w n

theorem static_exit (f : BForm) (m : Memory s) (v : Val H) (z : Stable s g)
    (w : H) (j : Nat) (a : s j g w) (b : ¬s (j+1) g w) :
    Exit (mainPool f s v g j) (row f s v w j) := by
  refine ⟨_,previous f m v w (j+1),_,locally f m v w (j+1),?_,
    fixed_good f m v w w (j+1) 0 (fun i _ => (m.eqv _).refl _),connects f s v w j,?_⟩
  · rintro t _ ⟨u,d,rfl⟩
    refine ⟨track f s v u (j+1),rfl,.inr (fixed_good f m v w u (j+1) t ?_)⟩
    intro i _
    rw [z w _ b _ (by omega)]
    rw [z w _ b _ (by omega)] at d
    exact d
  · rintro _ ⟨u,d,rfl⟩
    exact ⟨_,⟨u,(m.eqv j).trans a (m.back j w u d),rfl⟩,connects f s v u j⟩

theorem extract (m : Memory s) (z : Stable s g) (e : dst s v f 0 g) : Accept f := by
  let U := mainPool f s v g
  have p : Prev R U := by
    rintro t _ ⟨w,a,rfl⟩
    exact ⟨_,⟨w,m.back _ _ _ a,rfl⟩,connects f s v w t⟩
  have good (w : H) (t : Nat) (d : ∀ i, t ≤ i → s i g w) :
      (graph bit R U p).Good f (row f s v w) t := by
    refine ⟨fun i b => ⟨⟨w,d i b,rfl⟩,connects f s v w i⟩,?_⟩
    rw [show row f s v w=track f s v w 0 by funext i; rw [track,Nat.zero_add]]
    exact actualFair f s v w 0 U p f (whole f)
  refine ⟨U,p,_,?_,?_,good g 0 (fun _ _ => (m.eqv _).refl _),(lookup (whole f) ..).mpr e⟩
  · intro t
    rw [show U t=pools f s v g 0 t by funext q; simp only [U,mainPool,pools,Nat.zero_add]]
    exact locally f m v g 0 t
  · rintro t _ ⟨w,a,rfl⟩
    refine ⟨row f s v w,rfl,?_⟩
    by_cases d : ∃ n, t ≤ n ∧ ¬s n g w
    · obtain ⟨n,⟨l,b⟩,k⟩ := Breakpoint.least _ d
      have ne : n ≠ t := fun u => b (u.symm ▸ a)
      have stay (i : Nat) (x : t ≤ i) (y : i<n) : s i g w :=
        Classical.byContradiction fun h => Nat.not_lt.mpr (k i ⟨x,h⟩) y
      cases n with
      | zero => omega
      | succ j =>
        exact .inl ⟨j,by omega,fun i x y =>
          ⟨connects f s v w i,w,stay _ (by omega) (by omega),rfl⟩,
          static_exit f m v z w j (stay j (by omega) (by omega)) b⟩
    · exact .inr (good w t (fun i l => Classical.byContradiction fun h => d ⟨i,l,h⟩))

theorem necessary [DecidableEq I] [Tableau.Enum I] (i : I)
    (z : ∃ b, Polarity.inside b true f) (e : Tableau.Sat (embed I f)) : Accept f := by
  obtain ⟨H,s,v,h,b,m,a⟩ := (Polarity.normal_signed i z).mp e
  exact extract (Polarity.spine_mem m h b) (fun w t u =>
    Polarity.departure m h w t (fun d => u ((Polarity.spine_root m h b t w).mpr d)) b) a

end Foundations.Bridge
