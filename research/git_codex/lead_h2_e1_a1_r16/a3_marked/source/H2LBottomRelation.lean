import H2LBottomPush

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H2F A2X NativeComparisonTransport
open H1.Handle (Side)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}

theorem qSlabs_top_height (D : FittedPatches w i) (hs : upperSide w i = .top) :
    D.Qslabs.carrier ⊆ (level U) ⁻¹' Ici (3/4 : ℝ) := by
  have hB (B : Set (P ⊕ U)) (hb : B ⊆ endBases U .top) :
      footprintCarrier U B D.depth ⊆ (level U) ⁻¹' Ici (3/4 : ℝ) := by
    rintro _ ⟨⟨p,a⟩,⟨hp,_⟩,rfl⟩
    change (3/4 : ℝ) ≤ level U ((boundaryCollar U).map (p,a))
    rw [level_of_footprint (hb hp)]
    linarith [a.property.2]
  exact union_subset (hB D.qAway (by simpa only [hs] using D.qAway_side))
    (hB D.qToward (by simpa only [hs] using D.qToward_side))

theorem ext_depth_pair_eq {u v : ShellE} (h₁ : u.1 = v.1)
    (h₂ : shellNormal u = shellNormal v) : u = v := by
  refine Prod.ext h₁ ?_
  apply PiLp.ext
  intro i
  fin_cases i
  exact h₂

/-- At the pushed bottom end, before the fitted height cutoff, Q⁺ is
exactly the affine image of the actual raw Q. The top slabs cannot enter
this window. The negative normal half has no preimage in the raw cap. -/
theorem qPlus_bottom_affine_iff (D : FittedPatches w i) (hfm : w.first i ≤ w.middle i)
    (hs : upperSide w i = .top) (p : P)
    (x₁ : W U) (hx₁p : x₁.val.1 = p) (hx₁ : level U x₁ < 1)
    (y : W U) (hy : y ∈ (extChartAt nativeModel x₁).source) (hb : level U y < D.b)
    (u : ShellE) (hu : u = (bottomAffine D.b).symm (extChartAt nativeModel x₁ y))
    (htarget : u ∈ range nativeModel →
      u ∈ (extChartAt nativeModel (bottom (U : Set P) p)).target) :
    y ∈ (D.Qplus hfm).carrier ↔
      u ∈ range nativeModel ∧ (extChartAt nativeModel (bottom (U : Set P) p)).symm u ∈ w.Q i := by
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
  rw [D.Qplus_carrier hfm]
  constructor
  · rintro (⟨z,rfl⟩ | hslab)
    · have hz := bottom_image_depth_inverse D hfm z hb
      have hdepth := bottom_image_depth D hfm z hz.le
      have hfirst : (D.Qimage hfm z).val.1 = z.val.val.1 := rfl
      have heq : e z.val = u := by
        apply ext_depth_pair_eq
        · rw [hu₁,hfirst]
          exact extChart_first x₀ z.val
        · rw [hu₂,hdepth,extChart_left_depth x₀ z.val hx₀]
          ring
      have hzs : z.val ∈ e.source := by
        apply (extChart_left_source x₀ z.val hx₀).2
        exact ⟨hfirst ▸ hyc,hz.trans (by linarith [D.b_le])⟩
      have hzt : u ∈ e.target := heq ▸ e.map_source hzs
      refine ⟨extChartAt_target_subset_range x₀ hzt,?_⟩
      rw [← heq,e.left_inv hzs]
      exact z.property
    · have hlevels : (3/4 : ℝ) ≤ level U y := qSlabs_top_height D hs hslab
      linarith [D.b_le]
  · rintro ⟨huN,huQ⟩
    have huT : u ∈ e.target := htarget huN
    let z : w.Q i := ⟨e.symm u,huQ⟩
    have hzsrc : z.val ∈ e.source := e.map_target huT
    have hzu : e z.val = u := e.right_inv huT
    have hzlevel : level U z.val = 2*level U y-D.b := by
      have h1 := extChart_left_depth x₀ z.val hx₀
      change shellNormal (e z.val) = _ at h1
      rw [hzu,hu₂] at h1
      exact h1.symm
    have hzle : level U z.val ≤ D.b := by rw [hzlevel]; linarith
    have hzbase : z.val.val.1 = y.val.1 := by
      have hzc : z.val.val.1 ∈ c.source := ((extChart_left_source x₀ z.val hx₀).1 hzsrc).1
      apply c.injOn hzc hyc
      have h1 := extChart_first x₀ z.val
      change (e z.val).1 = c z.val.val.1 at h1
      rw [hzu,hu₁] at h1
      exact h1.symm
    left
    refine ⟨z,Subtype.ext (Prod.ext hzbase (Subtype.ext ?_))⟩
    change level U (D.Qimage hfm z) = level U y
    rw [bottom_image_depth D hfm z hzle,hzlevel]
    ring

end Poincare4D.H2L
