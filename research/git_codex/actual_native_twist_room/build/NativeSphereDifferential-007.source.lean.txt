import NativeTwistRoomTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualLowerWhitneyRepresentative CanonicalSphereArcNormal

theorem tangent_transport {x y : CellBoundary 3} (h : x=y) (v : TangentSpace sphereModel x) :
    Eq.ndrec (motive:=fun z=>TangentSpace sphereModel z) v h=v := by cases h; rfl

theorem strip_smooth (γ : ℝ → CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) sphereModel ∞ γ) :
    ContMDiff planeModel sphereModel ∞ (gammaStrip γ) := sphereVariation_smooth γ hγ

theorem strip_axis (γ : ℝ → CellBoundary 3) (t : ℝ) : gammaStrip γ (t,0)=γ t := sphereVariation_zero γ t

theorem strip_vertical (γ : ℝ → CellBoundary 3) (t : ℝ) :
    mfderiv planeModel sphereModel (gammaStrip γ) (t,0) (0,1)=canonicalNativeNormal γ t := by
  unfold gammaStrip canonicalNativeNormal
  convert (tangent_transport (sphereVariation_zero γ t)
    (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) (0,1))).symm using 1

theorem strip_horizontal (γ : ℝ → CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) sphereModel ∞ γ) (t : ℝ) :
    mfderiv planeModel sphereModel (gammaStrip γ) (t,0) (1,0)=mfderiv 𝓘(ℝ,ℝ) sphereModel γ t 1 := by
  let i : ℝ → Plane := fun t=>(t,0)
  have hi : ContMDiff 𝓘(ℝ,ℝ) planeModel ∞ i := (contDiff_id.prodMk contDiff_const).contMDiff
  have he : gammaStrip γ ∘ i=γ := funext (strip_axis γ)
  have hc := mfderiv_comp t ((strip_smooth γ hγ).mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hec := DFunLike.congr_fun hc 1
  rw [he] at hec
  have hd : mfderiv 𝓘(ℝ,ℝ) planeModel i t 1=(1,0) := by
    rw [mfderiv_eq_fderiv]
    have h : HasFDerivAt i ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0:ℝ) t)
    rw [h.fderiv]
    rfl
  change mfderiv 𝓘(ℝ,ℝ) sphereModel γ t 1 =
    mfderiv planeModel sphereModel (gammaStrip γ) (t,0) (mfderiv 𝓘(ℝ,ℝ) planeModel i t 1) at hec
  rw [hd] at hec
  exact hec.symm

theorem strip_derivative_injective (γ : ℝ → CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) sphereModel ∞ γ)
    {t : ℝ} (hr : Injective (mfderiv 𝓘(ℝ,ℝ) sphereModel γ t)) :
    Injective (mfderiv planeModel sphereModel (gammaStrip γ) (t,0)) := by
  have hLI := canonicalNativeNormal_independent γ hγ hr
  let D : Plane →L[ℝ] E2 := mfderiv planeModel sphereModel (gammaStrip γ) (t,0)
  have hcol : LinearIndependent ℝ ![D (1,0),D (0,1)] := by
    have hh : D (1,0)=mfderiv 𝓘(ℝ,ℝ) sphereModel γ t 1 := strip_horizontal γ hγ t
    have hv : D (0,1)=canonicalNativeNormal γ t := strip_vertical γ t
    rw [hh,hv]
    exact hLI
  change Injective (D : Plane → E2)
  intro w z he
  have hz : D (w-z)=0 := by rw [map_sub,he,sub_self]
  have heq : w-z=(w-z).1 • ((1,0) : Plane)+(w-z).2 • ((0,1) : Plane) := by ext <;> simp
  rw [heq,map_add,map_smul,map_smul] at hz
  have hs : ∑ j : Fin 2, ![(w-z).1,(w-z).2] j • ![D (1,0),D (0,1)] j=0 := by
    simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hz
  have hcoef := Fintype.linearIndependent_iff.mp hcol _ hs
  apply sub_eq_zero.mp
  apply Prod.ext
  · simpa using hcoef 0
  · simpa using hcoef 1

theorem strip_derivative_invertible (γ : ℝ → CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) sphereModel ∞ γ)
    {t : ℝ} (hr : Injective (mfderiv 𝓘(ℝ,ℝ) sphereModel γ t)) :
    (mfderiv planeModel sphereModel (gammaStrip γ) (t,0)).IsInvertible := by
  let D : Plane →L[ℝ] E2 := mfderiv planeModel sphereModel (gammaStrip γ) (t,0)
  have hd : Module.finrank ℝ Plane=Module.finrank ℝ (TangentSpace sphereModel (gammaStrip γ (t,0))) := by
    simp [Plane,TangentSpace,ActualSmoothMorseNormalProducts.E2]
  exact ⟨(D.toLinearMap.linearEquivOfInjective (strip_derivative_injective γ hγ hr) hd).toContinuousLinearEquiv,rfl⟩
end Poincare4D.ActualNativeTwistRoom
