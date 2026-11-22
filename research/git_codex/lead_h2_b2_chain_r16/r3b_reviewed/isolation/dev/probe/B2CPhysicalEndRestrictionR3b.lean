import B2CLocalPhysicalEndsR3b
import Mathlib.Geometry.Manifold.SmoothEmbedding

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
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

private def extendedHeight (f : W U → ℝ) : P × unitInterval → ℝ :=
  Function.extend Subtype.val f (fun _ => 0)

private theorem extendedHeight_comp (f : W U → ℝ) :
    extendedHeight f ∘ (Subtype.val : W U → P × unitInterval) = f :=
  Function.extend_comp Subtype.val_injective _ _

private theorem extendedHeight_smoothAt (x : W U) :
    ContMDiffAt nativeModel 𝓘(ℝ,ℝ) ∞ (extendedHeight D.base) x.val := by
  apply (contMDiffAt_subtype_iff (U := CappedBoundary.cappedOpen U)).mp
  change ContMDiffAt nativeModel 𝓘(ℝ,ℝ) ∞ (extendedHeight D.base ∘ Subtype.val) x
  rw [extendedHeight_comp]
  exact D.smooth x

private theorem reference_horizontal_regular (x : W U)
    (hNormal : physicalNormalSpeedR3b D x = 0)
    (hRate : dfV fiveModel D.base D.Vref x < 0) :
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun p : P => extendedHeight D.base (p,x.val.2)) x.val.1 := by
  let j : W U → P × unitInterval := Subtype.val
  let V := toNativeField D.Vref x
  let v := mfderiv nativeModel nativeModel j x V
  have hj : ContMDiff nativeModel nativeModel ∞ j :=
    contMDiff_subtype_val (U := CappedBoundary.cappedOpen U)
  have hSnd : ContMDiff nativeModel (𝓡∂ 1) ∞
      (Prod.snd : P × unitInterval → unitInterval) := contMDiff_snd
  have hCoe : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
      (Subtype.val : unitInterval → ℝ) := contMDiff_subtypeVal_Icc
  have hC := mfderiv_comp x
    ((hCoe.comp hSnd).mdifferentiableAt (by simp) (x := j x))
    (hj.mdifferentiableAt (by simp) (x := x))
  have hC' := mfderiv_comp (j x)
    (hCoe.mdifferentiableAt (by simp) (x := (j x).2))
    (hSnd.mdifferentiableAt (by simp) (x := j x))
  have hz : mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : unitInterval → ℝ) x.val.2 v.2 = 0 := by
    rw [mfderiv_snd] at hC'
    have hCX := DFunLike.congr_fun hC V
    have hSX := DFunLike.congr_fun hC' v
    have he : (Subtype.val : unitInterval → ℝ) ∘ Prod.snd ∘ j =
        BoundaryCompatibleSeed.height U := rfl
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x) V =
      (mfderiv nativeModel 𝓘(ℝ,ℝ) ((Subtype.val : unitInterval → ℝ) ∘ Prod.snd) x.val) v at hCX
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) ((Subtype.val : unitInterval → ℝ) ∘ Prod.snd) x.val) v =
      (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (Subtype.val : unitInterval → ℝ) x.val.2) v.2 at hSX
    exact hSX.symm.trans (hCX.symm.trans hNormal)
  have hv : v.2 = 0 := by
    have hInject := isImmersionOfComplement_subtypeVal_Icc.mfderiv_injective
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) x.val.2
    exact hInject (hz.trans (map_zero _).symm)
  have hg := (extendedHeight_smoothAt (D := D) x).mdifferentiableAt (by simp)
  have hD := mfderiv_comp x hg (hj.mdifferentiableAt (by simp) (x := x))
  have hDX := DFunLike.congr_fun hD V
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) (extendedHeight D.base ∘ Subtype.val) x) V =
    (mfderiv nativeModel 𝓘(ℝ,ℝ) (extendedHeight D.base) x.val) v at hDX
  rw [extendedHeight_comp] at hDX
  intro h
  unfold IsCriticalPointAt at h
  have hSplit := mfderiv_prod_eq_add_apply (v := v) hg
  let R : TangentSpace (𝓡∂ 1) x.val.2 →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => extendedHeight D.base (x.val.1,t)) x.val.2
  have hR : R v.2 = 0 := (congrArg R hv).trans R.map_zero
  let L : TangentSpace 𝓘(ℝ,Euclidean4) x.val.1 →L[ℝ] ℝ :=
    mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) (fun p : P => extendedHeight D.base (p,x.val.2)) x.val.1
  have hL : L v.1 = 0 := DFunLike.congr_fun h v.1
  change ((mfderiv nativeModel 𝓘(ℝ,ℝ) (extendedHeight D.base) x.val) v : ℝ) =
    L v.1 + R v.2 at hSplit
  rw [hL,hR,zero_add] at hSplit
  have hZero := hDX.trans hSplit
  have hVeq : toFiveField (toNativeField D.Vref) = D.Vref :=
    funext (toFiveField_toNativeField D.Vref)
  have hRateEq := toFiveField_rate D.base D.smooth (toNativeField D.Vref) x
  rw [hVeq] at hRateEq
  have he : dfV fiveModel D.base D.Vref x = 0 := hRateEq.trans hZero
  exact (lt_irrefl (0 : ℝ)) (he ▸ hRate)

theorem lower_reference_regular_of_tangentR3b (x : P)
    (hNormal : physicalNormalSpeedR3b D (bottom (U : Set P) x) = 0)
    (hRate : dfV fiveModel D.base D.Vref (bottom (U : Set P) x) < 0) :
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P => D.base (bottom (U : Set P) y)) x := by
  have h := reference_horizontal_regular (D := D) (bottom (U : Set P) x) hNormal hRate
  change ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P => extendedHeight D.base (y,0)) x at h
  have he : (fun y : P => extendedHeight D.base (y,0)) = fun y => D.base (bottom (U : Set P) y) :=
    funext (fun y => congrFun (extendedHeight_comp D.base) (bottom (U : Set P) y))
  exact he ▸ h

theorem upper_reference_regular_of_tangentR3b (x : U)
    (hNormal : physicalNormalSpeedR3b D (top (U : Set P) x) = 0)
    (hRate : dfV fiveModel D.base D.Vref (top (U : Set P) x) < 0) :
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U => D.base (top (U : Set P) y)) x := by
  let g (y : P) := extendedHeight D.base (y,1)
  have h := reference_horizontal_regular (D := D) (top (U : Set P) x) hNormal hRate
  change ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) g x.val at h
  have he : (fun y : U => D.base (top (U : Set P) y)) = g ∘ (Subtype.val : U → P) :=
    funext (fun y => (congrFun (extendedHeight_comp D.base) (top (U : Set P) y)).symm)
  have hg : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) g x.val :=
    ((extendedHeight_smoothAt (D := D) (top (U : Set P) x)).comp x.val
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) (Subtype.val : U → P) x :=
    (contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiableAt (by simp)
  have hDer := mfderiv_comp x hg hj
  let L := mfderiv 𝓘(ℝ,Euclidean4) 𝓘(ℝ,Euclidean4) (Subtype.val : U → P) x
  have hinj : Injective L := (Manifold.IsImmersion.of_opens (I := 𝓘(ℝ,Euclidean4))
    (n := ∞) U).mfderiv_injective (by simp) x
  have hsurj : Surjective L := LinearMap.injective_iff_surjective.mp hinj
  intro hCrit
  rw [he] at hCrit
  unfold IsCriticalPointAt at h hCrit
  rw [hDer] at hCrit
  apply h
  ext y
  obtain ⟨v,rfl⟩ := hsurj y
  exact DFunLike.congr_fun hCrit v

end Poincare4D.B2S.StandaloneR3b
