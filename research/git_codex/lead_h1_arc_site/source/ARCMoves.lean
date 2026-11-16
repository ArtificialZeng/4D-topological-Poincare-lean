import ARCBump
noncomputable section
open Set Function Metric
open scoped ContDiff
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E]

/-- Smooth ambient changes supported in O and fixing an entire neighbourhood of p. -/
structure AmbientMove (O : Set E) (p : E) where
  homeo : E ≃ₜ E
  smooth : ContDiff ℝ ∞ (homeo : E → E)
  smooth_symm : ContDiff ℝ ∞ (homeo.symm : E → E)
  outside : ∀ z, z ∉ O → homeo z = z
  germ : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ ball p ε, homeo z = z

namespace AmbientMove
variable {O : Set E} {p : E}

def refl (O : Set E) (p : E) : AmbientMove O p where
  homeo := Homeomorph.refl E
  smooth := contDiff_id
  smooth_symm := contDiff_id
  outside := fun _ _ => rfl
  germ := ⟨1, zero_lt_one, fun _ _ => rfl⟩

def trans (f g : AmbientMove O p) : AmbientMove O p where
  homeo := f.homeo.trans g.homeo
  smooth := g.smooth.comp f.smooth
  smooth_symm := f.smooth_symm.comp g.smooth_symm
  outside := by
    intro z hz
    change g.homeo (f.homeo z) = z
    rw [f.outside z hz, g.outside z hz]
  germ := by
    obtain ⟨a, ha, hfa⟩ := f.germ
    obtain ⟨b, hb, hgb⟩ := g.germ
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro z hz
    change g.homeo (f.homeo z) = z
    rw [hfa z (ball_subset_ball (min_le_left _ _) hz),
      hgb z (ball_subset_ball (min_le_right _ _) hz)]

def symm (f : AmbientMove O p) : AmbientMove O p where
  homeo := f.homeo.symm
  smooth := f.smooth_symm
  smooth_symm := f.smooth
  outside := by
    intro z hz
    apply f.homeo.injective
    rw [f.homeo.apply_symm_apply, f.outside z hz]
  germ := by
    obtain ⟨a, ha, hfa⟩ := f.germ
    refine ⟨a, ha, ?_⟩
    intro z hz
    apply f.homeo.injective
    rw [f.homeo.apply_symm_apply, hfa z hz]

theorem mapsTo (f : AmbientMove O p) : MapsTo f.homeo O O := by
  intro z hz
  by_contra h
  have heq := f.homeo.injective (f.outside (f.homeo z) h)
  exact h (heq.symm ▸ hz)

theorem fixes (f : AmbientMove O p) : f.homeo p = p := by
  obtain ⟨a, ha, hfa⟩ := f.germ
  exact hfa p (mem_ball_self ha)
end AmbientMove

/-- The ball-supported perturbations are genuine allowed ambient moves away from p. -/
theorem local_ambient_move [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O)
    (p x : E) (hx : x ∈ O) (hne : x ≠ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ,
      ∃ f : AmbientMove O p, f.homeo x = y := by
  have hopen : IsOpen (O \ {p}) := hO.sdiff isClosed_singleton
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hne⟩
  have hr : 0 < R / 2 := half_pos hR
  have hp : p ∉ closedBall x (R / 2) := by
    intro hpc
    have hpx : p ∈ ball x R :=
      closedBall_subset_ball (half_lt_self hR) hpc
    exact (hsub hpx).2 (mem_singleton p)
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp
    isClosed_closedBall.isOpen_compl p hp
  obtain ⟨δ, hδ, hδmove⟩ := local_move x (R / 2) hr
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  obtain ⟨φ, hf, hi, hxy, hout, hnear⟩ := hδmove y hy
  refine ⟨⟨φ, hf, hi, ?_, ε, hε, ?_⟩, hxy⟩
  · intro z hz
    apply hout z
    intro hzball
    exact hz (hsub (ball_subset_ball (half_le_self hR.le) hzball)).1
  · intro z hz
    apply hout z
    exact fun hzball => hεsub hz (ball_subset_closedBall hzball)

/-- Endpoints in one orbit of allowed changes. -/
def reachable (O : Set E) (p z : E) : Set E :=
  {q | ∃ f : AmbientMove O p, f.homeo z = q}

/-- Reachability is locally constant on the punctured open set. Crucially the reverse
implication uses the inverse of a move centred at x, so the radius is uniform in y. -/
theorem reachable_local [FiniteDimensional ℝ E] {O : Set E} (hO : IsOpen O)
    (p z x : E) (hx : x ∈ O) (hne : x ≠ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ,
      (x ∈ reachable O p z ↔ y ∈ reachable O p z) := by
  obtain ⟨δ, hδ, hmove⟩ := local_ambient_move hO p x hx hne
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  obtain ⟨f, hf⟩ := hmove y hy
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans f, ?_⟩
    change f.homeo (g.homeo z) = y
    rw [hg, hf]
  · rintro ⟨g, hg⟩
    refine ⟨g.trans f.symm, ?_⟩
    change f.homeo.symm (g.homeo z) = x
    rw [hg, ← hf, f.homeo.symm_apply_apply]
end ARC
