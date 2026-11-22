import B2CIntrinsicFlowRoomR3b
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- An actual two-sided protected fiber meeting a physical end has zero
physical normal speed at that point. No ambient extension is used. -/
theorem side_normal_speed_zeroR3b (A : AdmissibleInputR3 D) {x : W U}
    (hx : x ∈ A.side) (hmid : D.base x ∈ Ioo (0 : ℝ) 1)
    (hend : x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
      (toNativeField D.Vref x) : ℝ) = 0 := by
  obtain ⟨L,hL,_,hV,_⟩ := A.side_fiber x hx
  have h0 : Icc (D.base x-1) (D.base x) ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (sub_neg.mpr hmid.2) hmid.1
  have hVL := (hV 0 (mem_of_mem_nhds h0)).hasMFDerivAt h0
  have hW : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (BoundaryCompatibleSeed.height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)))
  have hW' : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (BoundaryCompatibleSeed.height U) :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr hW
  have hc := (hW'.mdifferentiableAt (x := L 0) (by simp)).hasMFDerivAt.comp 0 hVL
  have hd : HasDerivAt (BoundaryCompatibleSeed.height U ∘ L)
      (dfV fiveModel (BoundaryCompatibleSeed.height U) D.Vref (L 0)) 0 := by
    let g' : TangentSpace fiveModel (L 0) →L[ℝ] ℝ :=
      mfderiv fiveModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) (L 0)
    have hh : HasFDerivAt (BoundaryCompatibleSeed.height U ∘ L)
        (g'.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (D.Vref (L 0)))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.mp hc
    have hd' := hh.hasDerivAt
    have h1 : (1 : ℝ →L[ℝ] ℝ) 1 = 1 := rfl
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,h1,one_smul] at hd'
    exact hd' 
  have hz : dfV fiveModel (BoundaryCompatibleSeed.height U) D.Vref (L 0) = 0 := by
    refine IsLocalExtr.hasDerivAt_eq_zero ?_ hd
    rcases hend with ⟨a,ha⟩ | ⟨a,ha⟩
    · left
      refine Filter.Eventually.of_forall (fun t => ?_)
      change BoundaryCompatibleSeed.height U (L 0) ≤ BoundaryCompatibleSeed.height U (L t)
      rw [hL,← ha]
      exact (L t).val.2.property.1
    · right
      refine Filter.Eventually.of_forall (fun t => ?_)
      change BoundaryCompatibleSeed.height U (L t) ≤ BoundaryCompatibleSeed.height U (L 0)
      rw [hL,← ha]
      exact (L t).val.2.property.2
  rw [hL] at hz
  change NormedSpace.fromTangentSpace (BoundaryCompatibleSeed.height U x)
    ((mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x) (toNativeField D.Vref x)) = 0
  have hVeq : toFiveField (toNativeField D.Vref) = D.Vref :=
    funext (toFiveField_toNativeField D.Vref)
  rw [← toFiveField_rate (BoundaryCompatibleSeed.height U) hW (toNativeField D.Vref) x,hVeq]
  exact hz

end Poincare4D.B2S.StandaloneR3b
