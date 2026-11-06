import NativeWhitneyLowerOverlapCoefficientLiteral
import NativeWhitneyLowerSignTransportCore
import NativeWhitneyLowerCornerTransitionCore
import NativeWhitneyCornerFrameDetCore
import NativeWhitneySphereChartSignCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyLowerOverlapCoefficient
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar (originalPairCornerAlpha)
open ActualNativeWhitneyLowerSignTransport (nativeWhitneyLowerSignTransportTarget_holds)
open ActualNativeWhitneyLowerCornerTransition (nativeWhitneyLowerCornerTransitionTarget_holds)
open ActualNativeWhitneyCornerFrameDet (nativeWhitneyCornerFrameDetTarget_holds)
open ActualNativeWhitneySphereChartSign (sphereChartOutwardSign nativeSphereChartTransitionSignTarget_holds)
open ActualFramingCoordinateNaturality (real_det_ne_zero)
open MixedCornerFrame (quarterTurn)

/-- The prescribed complex normalization changes only the inverse chart's
source coordinate, and uses exactly the original extended chart derivative. -/
theorem markedSphereComplexInverseDerivative (x q : CellBoundary 3) :
    let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ x
    let c := κ.trans sphereComplexCoordinates.toDiffeomorph.toPartialDiffeomorph
    q ∈ κ.source →
    q ∈ c.source ∧
    mfderiv IPlane SphereModel c.symm (c q) =
      (mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ q)).comp
        sphereComplexCoordinates.symm.toContinuousLinearMap := by
  intro κ c hq
  have hκq : κ q ∈ κ.target := κ.map_source hq
  have hc : q ∈ c.source := by
    change q ∈ κ.source ∩ κ ⁻¹' univ
    exact ⟨hq,mem_univ _⟩
  refine ⟨hc,?_⟩
  have hPoint : sphereComplexCoordinates.symm (c q) = κ q :=
    sphereComplexCoordinates.symm_apply_apply (κ q)
  have hSc : HasMFDerivAt IPlane 𝓘(ℝ,E2) (sphereComplexCoordinates.symm : ℂ → E2)
      (c q) sphereComplexCoordinates.symm.toContinuousLinearMap :=
    sphereComplexCoordinates.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have h := mfderiv_comp_of_eq
    (κ.symm.mdifferentiableAt (by simp) hκq) hSc.mdifferentiableAt hPoint
  rw [hPoint,hSc.mfderiv] at h
  exact h

theorem nativeWhitneyLowerOverlapCoefficientTarget_holds :
    nativeWhitneyLowerOverlapCoefficientTarget := by
  intro X ι _ _ _ _ S g R E i Γ Δ rev G e Φ W U ρ l u t hS hRank heSrc hΓ hDom ht
    hAxes hChart s hs p q κ B D v V ε a
  obtain ⟨hp,_,_,hκSrc,he,K,hK,_,_,hDet⟩ :=
    nativeWhitneyLowerSignTransportTarget_holds X ι S g R E i Γ Δ rev G e Φ W U ρ l u t
      hS heSrc hΓ hDom ht hAxes hChart hs
  obtain ⟨_,_,_,_,_,_,_,hBij,_,_,_,A,hA1,hAI,_,hPos,hNeg⟩ :=
    nativeWhitneyLowerCornerTransitionTarget_holds X S g R Γ Δ rev G e Φ W U ρ l u t
      hS hRank heSrc hΓ hDom ht hChart hs
  let Q := mfderiv CornerModel JFour G.chart.symm (G.chart p)
  let T₀ : E2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (B.comp (Q.comp ((0 : E2 →L[ℝ] E2).prod (ContinuousLinearMap.id ℝ E2))))
  let T : ℂ →L[ℝ] ℂ := T₀.comp sphereComplexCoordinates.symm.toContinuousLinearMap
  let L : ℂ →L[ℝ] ℂ := (mfderiv SphereModel IPlane e q).comp
    (K.toContinuousLinearMap.comp sphereComplexCoordinates.symm.toContinuousLinearMap)
  let w := fderiv ℝ (originalPairCornerAlpha S Γ rev G.chart) s (1 : ℝ)
  have hw : w ≠ 0 := (G.axis_rank s hs).1
  have hT : Bijective T := (show Bijective T₀ from hBij).comp sphereComplexCoordinates.symm.bijective
  have hColumn (z : E2) : T (sphereComplexCoordinates z) = T₀ z :=
    congrArg T₀ (sphereComplexCoordinates.symm_apply_apply z)
  have hFrame := nativeWhitneyCornerFrameDetTarget_holds T w A hT hw
    (hA1.trans (hColumn w).symm) (hAI.trans (hColumn (quarterTurn w)).symm)
  obtain ⟨hκ,hκD⟩ := markedSphereComplexInverseDerivative (E i).val.1 q hκSrc
  have hL : L = (mfderiv SphereModel IPlane e q).comp (mfderiv IPlane SphereModel κ.symm (κ q)) := by
    rw [hκD,←hK]
    rfl
  have hSph := nativeSphereChartTransitionSignTarget_holds e κ q he hκ
  change ((SignType.sign (LinearMap.det
    (((mfderiv SphereModel IPlane e q).comp (mfderiv IPlane SphereModel κ.symm (κ q))).toLinearMap)) :
    SignType) : ℤ) = _ at hSph
  rw [←hL] at hSph
  let εr : ℝ := if rev then -1 else 1
  let δ := LinearMap.det (A : ℂ →ₗ[ℝ] ℂ)
  have hNe : εr * δ ≠ 0 := mul_ne_zero (by cases rev <;> simp [εr]) (real_det_ne_zero A)
  have hε : ((SignType.sign εr : SignType) : ℤ) = ε := by
    cases rev <;> norm_num [εr,ε,sign_pos,sign_neg]
  have hReal : a ≠ 0 ∧ SignType.sign a = SignType.sign (εr * δ) := by
    rcases lt_trichotomy (εr * δ) 0 with hn|hz|hp'
    · have h := hNeg.mpr hn
      exact ⟨ne_of_lt h,(sign_neg h).trans (sign_neg hn).symm⟩
    · exact False.elim (hNe hz)
    · have h := hPos.mpr hp'
      exact ⟨ne_of_gt h,(sign_pos h).trans (sign_pos hp').symm⟩
  refine ⟨hp,hReal.1,?_⟩
  have hDet' : LinearMap.det T.toLinearMap = LinearMap.det D.toLinearMap *
      LinearMap.det L.toLinearMap := hDet
  have hSignT := hFrame.2.2
  change SignType.sign δ = SignType.sign (LinearMap.det T.toLinearMap) at hSignT
  let dsgn : ℤ := ((SignType.sign (LinearMap.det D.toLinearMap) : SignType) : ℤ)
  let lsgn : ℤ := ((SignType.sign (LinearMap.det L.toLinearMap) : SignType) : ℤ)
  calc
    _ = ε * (dsgn * lsgn) := by
      dsimp only [dsgn,lsgn]
      rw [hReal.2,sign_mul,SignType.coe_mul,hε,hSignT,hDet',sign_mul,SignType.coe_mul]
    _ = ε * (dsgn * (sphereChartOutwardSign e q * sphereChartOutwardSign κ q)) :=
      congrArg (fun k : ℤ => ε * (dsgn * k)) hSph
    _ = _ := by ring

end Poincare4D.ActualNativeWhitneyLowerOverlapCoefficient
#print axioms Poincare4D.ActualNativeWhitneyLowerOverlapCoefficient.nativeWhitneyLowerOverlapCoefficientTarget_holds
