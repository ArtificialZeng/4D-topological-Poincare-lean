import B2SUpperLyapunovRates

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} {B : OriginalCommonRegularTube X}

variable (B) {A : OriginalCommonBlendCutoffs B}

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
private theorem surjective_read_of_inverse {F : W U → Fin 5 → ℝ}
    {G : (Fin 5 → ℝ) → W U} {x : W U}
    (hF : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) F x)
    (hG : MDifferentiableAt 𝓘(ℝ,Fin 5 → ℝ) fiveModel G (F x))
    (hx : G (F x) = x) (he : F ∘ G =ᶠ[𝓝 (F x)] id) :
    Surjective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) F x) := by
  have hf : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) F (G (F x)) := by rwa [hx]
  have hh := DFunLike.congr_fun ((hf.hasMFDerivAt.comp (F x) hG.hasMFDerivAt)
    |>.congr_of_eventuallyEq_abuse he.symm).mfderiv
  intro v
  have hv : mfderiv 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,Fin 5 → ℝ) id (F x) v =
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) F (G (F x))
        (mfderiv 𝓘(ℝ,Fin 5 → ℝ) fiveModel G (F x) v) := hh v
  rw [mfderiv_id,hx] at hv
  exact ⟨_,hv.symm⟩

/-- The q direction used in the reference calculation lifts through
the literal original inverse chart, also at the critical endpoint. -/
theorem upperRead_derivative_surj {x : W U} (hx : x ∈ upperLyapunovRoom B A) :
    Surjective (mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.qRead x) := by
  let d := upperNativeChart C
  have hmd : MDifferentiableAt fiveModel 𝓘(ℝ,Fin 5 → ℝ) B.qRead x :=
    (B.upper.extension_smooth.contMDiffAt
      ((isOpen_upperExtendedModelDomain C B.upper.radius_le).mem_nhds hx.2.2.1.1)).mdifferentiableAt (by simp)
  rcases hx.2.2.2 with hD | hc
  · let H := B.upper.chart
    have hs : x ∈ H.source := B.upper.chart_source.symm ▸ hD.1.2
    have he (y : W U) (hy : y ∈ H.source) : B.qRead y = H y := by
      have hy' : y ∈ upperModelDomain C B.cq B.upper.ρ := B.upper.chart_source ▸ hy
      rw [show B.qRead y = _ from upperExtendedModelChart_on_tube C B.upper.radius_le
        (Ioo_subset_Icc_self B.upper.cut_mem) B.upper.cut_lt hy']
      exact (congrFun B.upper.chart_forward y).symm
    have hy : B.qRead x ∈ H.target := (he x hs).symm ▸ H.map_source hs
    refine surjective_read_of_inverse hmd
      ((B.upper.inverse_smooth.contMDiffAt (H.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
      ((congrArg (fun z => H.symm z) (he x hs)).trans (H.left_inv hs)) ?_
    filter_upwards [H.open_target.mem_nhds hy] with z hz
    exact (he _ (H.map_target hz)).trans (H.right_inv hz)
  · obtain ⟨z,hz,hez⟩ := hc.1
    let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
    have hzc : morseNorm 5 z < C.strip.rm C.q hq / 2 := hz
    have hR : morseNorm 5 z ≤ d.R := hzc.le.trans
      ((half_le_self (C.strip.rm_pos C.q hq).le).trans (C.strip.hrm C.q hq).2)
    have hsrc := d.hsrc z hR
    have hr : B.qRead x = z := by
      rw [upper_core_read B hc.1,← hez,d.χ.left_inv hsrc]
    have hz' := d.mem_ball_of_le hR
    have hD : MDifferentiableAt 𝓘(ℝ,Fin 5 → ℝ) fiveModel d.χ z := d.mdifferentiableAt_chart hz'
    have hback : d.χ (B.qRead x) = x := by rw [hr]; exact hez
    refine surjective_read_of_inverse hmd (hr.symm ▸ hD) hback ?_
    have hnear : d.χ ⁻¹' upperNativeCore C ∈ 𝓝 z :=
      hD.continuousAt ((isOpen_upperNativeCore C).mem_nhds (hez.symm ▸ hc.1))
    rw [hr]
    filter_upwards [hnear, d.χ.open_source.mem_nhds hsrc] with z' hz' hs'
    change d.χ z' ∈ upperNativeCore C at hz'
    exact (upper_core_read B hz').trans (d.χ.left_inv hs')

theorem upperProfile_noncritical {x : W U} (hx : x ∈ upperLyapunovRoom B A) (η : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ w : TangentSpace fiveModel x,
      (show ℝ from mfderiv fiveModel 𝓘(ℝ,ℝ) (qProfilePotential B.upper η μ) x w) ≤
        -(μ * qProfileSlope B.upper) := by
  obtain ⟨w,hw⟩ := upperRead_derivative_surj B hx
    (recombine (upperNativeChart C).hk (upperSectionDirection B.upper) 0)
  exact ⟨w,qProfilePotential_direction_le B.upper hx.2.2.1 η hμ hw⟩

theorem upperProfile_mfderiv_ne_zero {x : W U} (hx : x ∈ upperLyapunovRoom B A) (η : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    mfderiv fiveModel 𝓘(ℝ,ℝ) (qProfilePotential B.upper η μ) x ≠ 0 := by
  intro he
  obtain ⟨_,hw⟩ := upperProfile_noncritical B hx η hμ
  rw [he] at hw
  change (0 : ℝ) ≤ -(μ * qProfileSlope B.upper) at hw
  exact (not_le_of_gt (neg_neg_of_pos (mul_pos hμ (qProfileSlope_pos B.upper)))) hw

end Poincare4D.B2S
