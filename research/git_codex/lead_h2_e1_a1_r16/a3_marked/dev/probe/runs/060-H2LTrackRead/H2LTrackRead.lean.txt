import H2LBottomRelation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X A2XFit NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The same affine inverse reads every restricted time-one image,
so both pieces can use one Euclidean coordinate system at the cut. -/
theorem bottom_track_range_iff (D : FittedPatches w i) {S : Set (W U)} (hS : S ⊆ w.whole i)
    (p : P) (x₁ : W U) (hx₁p : x₁.val.1 = p) (hx₁ : level U x₁ < 1)
    (y : W U) (hy : y ∈ (extChartAt nativeModel x₁).source) (hb : level U y < D.b)
    (u : ShellE) (hu : u = (bottomAffine D.b).symm (extChartAt nativeModel x₁ y))
    (htarget : u ∈ range nativeModel →
      u ∈ (extChartAt nativeModel (bottom (U : Set P) p)).target) :
    y ∈ range (fun x : S => D.track (1,⟨x.val,hS x.property⟩)) ↔
      u ∈ range nativeModel ∧ (extChartAt nativeModel (bottom (U : Set P) p)).symm u ∈ S := by
  let x₀ := bottom (U : Set P) p
  let e := extChartAt nativeModel x₀
  let c := chartAt Euclidean4 p
  have hx₀ : level U x₀ < 1 := by change (0 : ℝ) < 1; norm_num
  have hu₁ : u.1 = c y.val.1 := by
    rw [hu]
    change (extChartAt nativeModel x₁ y).1 = _
    rw [extChart_first,hx₁p]
  have hu₂ : shellNormal u = 2*level U y-D.b := by
    rw [hu,bottomAffine_symm_normal,extChart_left_depth x₁ y hx₁]
  have hyc : y.val.1 ∈ c.source := by
    have hh := ((extChart_left_source x₁ y hx₁).1 hy).1
    rwa [hx₁p] at hh
  have htrack (a : w.whole i) : level U (D.track (1,a)) = squeeze D.b (1-D.b) (level U a.val) := by
    change (1-1)*level U a.val + (1:ℝ)*squeeze D.b (1-D.b) (level U a.val) = _
    ring
  constructor
  · rintro ⟨z,rfl⟩
    let a : w.whole i := ⟨z.val,hS z.property⟩
    have hz : level U z.val < D.b := by
      by_contra! hh
      have hm := (squeeze_strict D.b (1-D.b)).monotone hh
      rw [squeeze_bottom_branch D.b_le le_rfl,← htrack a] at hm
      linarith
    have hdepth : level U (D.track (1,a)) = (level U z.val+D.b)/2 := by
      rw [htrack,squeeze_bottom_branch D.b_le hz.le]
    have heq : e z.val = u := by
      apply ext_depth_pair_eq
      · rw [hu₁]
        exact extChart_first x₀ z.val
      · rw [hu₂,hdepth,extChart_left_depth x₀ z.val hx₀]
        ring
    have hzs : z.val ∈ e.source := by
      apply (extChart_left_source x₀ z.val hx₀).2
      exact ⟨hyc,hz.trans (by linarith [D.b_le])⟩
    have hzt : u ∈ e.target := heq ▸ e.map_source hzs
    refine ⟨extChartAt_target_subset_range x₀ hzt,?_⟩
    rw [← heq,e.left_inv hzs]
    exact z.property
  · rintro ⟨huN,huS⟩
    have huT : u ∈ e.target := htarget huN
    let z : S := ⟨e.symm u,huS⟩
    have hzsrc : z.val ∈ e.source := e.map_target huT
    have hzu : e z.val = u := e.right_inv huT
    have hzlevel : level U z.val = 2*level U y-D.b := by
      have h := extChart_left_depth x₀ z.val hx₀
      change shellNormal (e z.val) = _ at h
      rw [hzu,hu₂] at h
      exact h.symm
    have hzle : level U z.val ≤ D.b := by rw [hzlevel]; linarith
    have hzbase : z.val.val.1 = y.val.1 := by
      have hzc : z.val.val.1 ∈ c.source := ((extChart_left_source x₀ z.val hx₀).1 hzsrc).1
      apply c.injOn hzc hyc
      have h := extChart_first x₀ z.val
      change (e z.val).1 = c z.val.val.1 at h
      rw [hzu,hu₁] at h
      exact h.symm
    refine ⟨z,Subtype.ext (Prod.ext hzbase (Subtype.ext ?_))⟩
    change level U (D.track (1,⟨z.val,hS z.property⟩)) = level U y
    rw [htrack,squeeze_bottom_branch D.b_le hzle,hzlevel]
    ring

end Poincare4D.H2L
