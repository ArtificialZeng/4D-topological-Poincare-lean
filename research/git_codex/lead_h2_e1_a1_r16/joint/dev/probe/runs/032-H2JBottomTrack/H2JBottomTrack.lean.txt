import H2JBottomField
import H2JSqueeze

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem bottomPreimage_continuous (b : ℝ) : Continuous (bottomPreimage (U := U) b) := by
  apply Continuous.subtype_mk
  apply (continuous_fst.comp continuous_subtype_val).prodMk
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min (((continuous_const.mul (continuous_level U))).sub continuous_const))

/-- The affine bottom read is exact on every restriction of the whole
push in the specified strip. It uses no chart-dependent choices. -/
theorem bottom_image_read {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
    (D : FittedPatches w i) {S : Set (W U)} (hS : S ⊆ w.whole i) {y : W U}
    (hy : y ∈ bottomReadBand (U := U) D.b) :
    y ∈ range (fun x : S => D.track (1,⟨x.val,hS x.property⟩)) ↔ bottomPreimage D.b y ∈ S := by
  have hlow : D.b/2 ≤ level U y := hy.1
  have hhi : level U y ≤ 3*D.b/4 := hy.2
  have hb' : level U y ≤ D.b := by linarith [D.b_pos]
  have hinv : level U (bottomPreimage D.b y) = 2*level U y-D.b := by
    change max 0 (min (1/2) (2*level U y-D.b)) = _
    rw [min_eq_right (by linarith [D.b_le]),max_eq_right (by linarith)]
  have htrack (z : w.whole i) : level U (D.track (1,z)) = squeeze D.b (1-D.b) (level U z.val) := by
    change (1-1)*level U z.val+(1:ℝ)*squeeze D.b (1-D.b) (level U z.val) = _
    ring
  constructor
  · rintro ⟨x,hx⟩
    let z : w.whole i := ⟨x.val,hS x.property⟩
    have hle : level U y = squeeze D.b (1-D.b) (level U x.val) :=
      (congrArg (level U) hx).symm.trans (htrack z)
    have he : level U x.val = 2*level U y-D.b := by
      have h := squeezeInverse_leftInverse D.b_le (level U x.val)
      rw [← hle] at h
      exact h.symm.trans (show squeezeInverse D.b (level U y) = 2*level U y-D.b by simp [squeezeInverse,hb'])
    have hb₀ := congrArg (fun q : W U => q.val.1) hx
    have hb : x.val.val.1 = y.val.1 := hb₀
    have hr : bottomPreimage D.b y = x.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact hb.symm
      apply Subtype.ext
      change level U (bottomPreimage D.b y) = level U x.val
      rw [hinv,he]
    rw [hr]
    exact x.property
  · intro h
    refine ⟨⟨bottomPreimage D.b y,h⟩,?_⟩
    let x : w.whole i := ⟨bottomPreimage D.b y,hS h⟩
    change D.track (1,x) = y
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change level U (D.track (1,x)) = level U y
    rw [htrack,squeeze_bottom_branch D.b_le (by change level U (bottomPreimage D.b y) ≤ D.b; rw [hinv]; linarith)]
    change (level U (bottomPreimage D.b y)+D.b)/2 = level U y
    rw [hinv]
    ring

end Poincare4D.H2J
