import SpherePositiveChange
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Matrix
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualSphereCoorientationIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts CanonicalSphereArcNormal
open WholeWhitneyCollar ActualEndpointWhitneyDeterminants ActualEndpointIntersectionCoefficients

theorem ambientVelocity_ne_zero (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) : ambientVelocity γ t ≠ 0 := by
  intro hz
  have hzero : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1 = 0 :=
    (cell_sphere_inclusion_injective (γ t))
      ((ambient_velocity_chain γ hγ t).trans (hz.trans (map_zero _).symm))
  have hone : (1:ℝ)=0 := hr (hzero.trans (map_zero _).symm)
  norm_num at hone

theorem normalDet_positive_change (F : E2 →L[ℝ] E2) (v n : E2) (a b : ℝ) :
    normalDet (F (a • v + b • n)) (F ((-b) • v + a • n)) =
      (a^2+b^2) * normalDet (F v) (F n) := by
  simp only [map_add,map_smul,normalDet]
  change (a * F v 0 + b * F n 0) * (-b * F v 1 + a * F n 1) -
    (a * F v 1 + b * F n 1) * (-b * F v 0 + a * F n 0) = _
  ring

theorem arcReadingDet_ne_zero (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t))
    (F : E2 →L[ℝ] E2) (hF : Injective F) : arcReadingDet F γ t ≠ 0 := by
  have hi := (canonicalNativeNormal_independent γ hγ hr).map' F.toLinearMap (LinearMap.ker_eq_bot.mpr hF)
  apply normalDet_ne_zero_of_independent
  convert hi using 1
  funext i
  fin_cases i <;> rfl

/-- The equality of basepoints is used before transporting either inclusion
derivative. No global native coordinate orientation enters the proof. -/
theorem nativeArcCoorientationTarget_holds : nativeArcCoorientationTarget := by
  intro γ η s t F hγ hη hp hrγ hrη hF
  have hort : ⟪(γ s).val,ambientVelocity η t⟫_ℝ=0 := by
    rw [hp]
    exact ambient_velocity_orthogonal η hη t
  obtain ⟨he,hn,_,hk⟩ := spherePositiveChangeTarget_holds
    (γ s).val (ambientVelocity γ s) (ambientVelocity η t) (γ s).property
    (ambient_velocity_orthogonal γ hγ s) hort
    (ambientVelocity_ne_zero γ hγ s hrγ) (ambientVelocity_ne_zero η hη t hrη)
  let a := changeA (ambientVelocity γ s) (ambientVelocity η t)
  let b := changeB (γ s).val (ambientVelocity γ s) (ambientVelocity η t)
  let D := mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) (γ s)
  have hDγ : D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1) = ambientVelocity γ s :=
    ambient_velocity_chain γ hγ s
  have hDη : D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1) = ambientVelocity η t := by
    dsimp [D]
    rw [hp]
    exact ambient_velocity_chain η hη t
  have hNγ : D (canonicalNativeNormal γ s) = radialCross (γ s).val (ambientVelocity γ s) :=
    canonicalNativeNormal_inclusion γ hγ s
  have hNη : D (canonicalNativeNormal η t) = radialCross (γ s).val (ambientVelocity η t) := by
    dsimp [D]
    rw [hp]
    exact canonicalNativeNormal_inclusion η hη t
  have hv : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1 =
      a • mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1 + b • canonicalNativeNormal γ s := by
    apply cell_sphere_inclusion_injective (γ s)
    change D _ = D _
    rw [map_add,map_smul,map_smul,hDη,hDγ,hNγ]
    exact he
  have hν : canonicalNativeNormal η t =
      (-b) • mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1 + a • canonicalNativeNormal γ s := by
    apply cell_sphere_inclusion_injective (γ s)
    change D _ = D _
    rw [map_add,map_smul,map_smul,hNη,hDγ,hNγ]
    exact hn
  have hdet : arcReadingDet F η t =
      changeFactor (γ s).val (ambientVelocity γ s) (ambientVelocity η t) * arcReadingDet F γ s := by
    unfold arcReadingDet
    rw [hv,hν,normalDet_positive_change]
    rfl
  refine ⟨hk,arcReadingDet_ne_zero γ hγ s hrγ F hF,
    arcReadingDet_ne_zero η hη t hrη F hF,hdet,?_⟩
  rw [hdet,integerSign_mul]
  simp [integerSign,sign_pos hk]
end Poincare4D.ActualSphereCoorientationIndex
