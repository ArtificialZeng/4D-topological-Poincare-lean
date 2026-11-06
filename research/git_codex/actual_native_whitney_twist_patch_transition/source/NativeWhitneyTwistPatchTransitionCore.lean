import NativeWhitneyTwistPatchLinear
import IntegerFrequencyBoundaryMain
import InverseContinuity

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistPatchTransition
open ActualBoundaryTwistStrip (Four)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistModel LowerTwistSource)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualIntegerFrequencyQuotient
  (multiReading multiRightInverse integerFrequencyFullQuotientTarget_holds)
open ActualIntegerFramingObstruction
  (diskTrivialization diskTrivialization_baseSet diskTrivialization_linear)
open ActualNormalQuotientBundle (NativePullback NormalTotal nativeQuotient_continuous)
open ClosedBoundaryTwistPatch (rectangle)

theorem nativeWhitneyTwistPatchTransitionTarget_holds : nativeWhitneyTwistPatchTransitionTarget := by
  intro X _ _ _ _ β Ψ r V sphereSheet forbidden δ m hBox G B
  obtain ⟨L,hRead⟩ := nativeWhitneyTwistPatch_pointwise X β Ψ r V sphereSheet forbidden δ m hBox G B
  let d := lowerTwistActualDisk β Ψ δ m
  let F := lowerTwistFitSource δ
  let P (q : rectangle) := fittedPatchPush β Ψ δ m q.val
  let z := fittedPatchBase G
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  have hBase : Continuous z :=
    (G.fit.source_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  let inp : rectangle × Four → TangentBundle LowerTwistModel LowerTwistSource :=
    fun p => ⟨fittedPatchPosition δ m p.1.val,(δ • lowerTwistFitLinear) p.2⟩
  have hInp : Continuous inp := by
    have hPair : Continuous (fun p : rectangle × Four =>
        (fittedPatchPosition δ m p.1.val,(δ • lowerTwistFitLinear) p.2)) :=
      (((G.fit.affine_smooth.continuous.comp (nativeTwistModel_smooth m).continuous).comp
        (continuous_subtype_val.comp continuous_fst))).prodMk
          ((δ • lowerTwistFitLinear).continuous.comp continuous_snd)
    convert! (tangentBundleModelSpaceHomeomorph LowerTwistModel).symm.continuous.comp hPair using 1
  have hTan : Continuous (fun p => tangentMap LowerTwistModel JFour Ψ (inp p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hx := fittedPatch_chart_mem G hBox p.1
    have hs := Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx)
    exact (hs.continuousAt_tangentMap (by simp)).comp hInp.continuousAt
  have hNative : Continuous (fun p : rectangle × Four =>
      (⟨z p.1,P p.1 p.2⟩ : NativePullback d (planeCoordinates ⁻¹' lens))) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun w : (planeCoordinates ⁻¹' lens : Set ℂ) => d w)).continuous_iff.mpr
    refine (hBase.comp continuous_fst).prodMk ?_
    apply hTan.congr
    intro p
    change (⟨Ψ (fittedPatchPosition δ m p.1.val),
        mfderiv LowerTwistModel JFour Ψ (fittedPatchPosition δ m p.1.val)
          ((δ • lowerTwistFitLinear) p.2)⟩ : TangentBundle JFour X) =
      ⟨d (F p.1.val),P p.1 p.2⟩
    have hPoint : d (F p.1.val) = Ψ (fittedPatchPosition δ m p.1.val) :=
      fittedPatch_point_eq G p.1
    rw [hPoint]
    rfl
  have hQuot := (nativeQuotient_continuous d (planeCoordinates ⁻¹' lens)).comp hNative
  have hValue : Continuous (fun p : rectangle × Four =>
      (τ (⟨z p.1,Submodule.Quotient.mk (P p.1 p.2)⟩ :
        NormalTotal d (planeCoordinates ⁻¹' lens))).2) :=
    (τ.continuousOn.comp_continuous hQuot
      (fun p => τ.mem_source.mpr (by rw [hτ]; trivial))).snd
  have hModel := integerFrequencyFullQuotientTarget_holds.1 m
  have hModelLift : Continuous (fun q : rectangle => multiRightInverse m q.val) :=
    hModel.2.2.comp_continuous continuous_subtype_val Subtype.property
  have hEval := hValue.comp
    (continuous_fst.prodMk ((hModelLift.comp continuous_fst).clm_apply continuous_snd))
  have hL : Continuous (fun p : rectangle × ℂ => L p.1 p.2) := by
    apply hEval.congr
    intro p
    have h := (hModel.1 p.1.val p.1.property).2.2.2.1
    have hRight : multiReading m p.1.val (multiRightInverse m p.1.val p.2) = p.2 :=
      congrArg (fun f : ℂ →L[ℝ] ℂ => f p.2) h
    exact (hRead p.1 (multiRightInverse m p.1.val p.2)).trans (congrArg (L p.1) hRight)
  exact ⟨z,L,fun _ => rfl,hL,ActualNativeQuotientTransition.inverse_family_continuous _ hL,hRead⟩

end Poincare4D.ActualNativeWhitneyTwistPatchTransition
#print axioms Poincare4D.ActualNativeWhitneyTwistPatchTransition.nativeWhitneyTwistPatchTransitionTarget_holds
