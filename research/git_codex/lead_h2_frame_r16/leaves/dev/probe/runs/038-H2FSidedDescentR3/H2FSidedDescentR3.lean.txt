import H2FSidedCarrierR3
import B2CProductSeedR2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F.SidedCarrier
open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev ProdW := W fullCap
private abbrev ProdX := Ambient × unitInterval

local instance : IsManifold fiveModel ∞ ProdW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProdW
  infer_instance

def sidedHeight (x : ProdW) : ℝ := x.val.2

/-- Vertical smooth descent in the ambient thick cylinder. The proof is the
accepted `productNativeField_smooth` argument over the actual ambient here. -/
theorem sidedHeight_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ sidedHeight := by
  change ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞
    (fun x : CappedBoundary.cappedOpen fullCap => (x.val.2 : ℝ))
  exact contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_subtype_val)

private theorem interval_down_smooth :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun t : unitInterval =>
        (⟨t, -(1 : TangentSpace (𝓡∂ 1) t)⟩ : TangentBundle (𝓡∂ 1) unitInterval)) := by
  let toI := Set.projIcc (0 : ℝ) 1 zero_le_one
  let v (t : unitInterval) : TangentBundle 𝓘(ℝ,ℝ) ℝ := ⟨t.val, -1⟩
  have hv : ContMDiff (𝓡∂ 1) (𝓘(ℝ,ℝ)).tangent ∞ v := by
    change ContMDiff (𝓡∂ 1) (𝓘(ℝ,ℝ)).tangent ∞
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm ∘
        (fun t : unitInterval => ((t : ℝ), (-1 : ℝ))))
    have hpair : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun t : unitInterval => ((t : ℝ), (-1 : ℝ))) :=
      contMDiff_subtypeVal_Icc.prodMk_space contMDiff_const
    rw [modelWithCornersSelf_prod] at hpair
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,ℝ))).comp hpair
  have hProj : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ toI (Icc (0 : ℝ) 1) :=
    contMDiffOn_projIcc
  have hTang := hProj.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn)
  have hv' := hTang.comp_contMDiff hv (fun t => t.property)
  convert hv' using 1
  funext t
  simp only [Function.comp_apply, tangentMapWithin, v, map_neg]
  rw [show toI = Set.projIcc (0 : ℝ) 1 zero_le_one from rfl]
  have h1 := mfderivWithin_projIcc_one t.property
  rw [h1]
  change (⟨t, -(1 : TangentSpace (𝓡∂ 1) t)⟩ : TangentBundle (𝓡∂ 1) unitInterval) =
    (fun y : unitInterval => (⟨y, -(1 : TangentSpace (𝓡∂ 1) y)⟩ :
      TangentBundle (𝓡∂ 1) unitInterval)) (Set.projIcc 0 1 zero_le_one t.val)
  rw [Set.projIcc_of_mem zero_le_one t.property]

def sidedNativeField (x : ProdW) : TangentSpace nativeModel x :=
  mfderiv nativeModel nativeModel fullLift x.val
    (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))

theorem sidedNativeField_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x : ProdW => (⟨x, sidedNativeField x⟩ : TangentBundle nativeModel ProdW)) := by
  have hProd : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x : ProdX => (⟨x, (0, -(1 : TangentSpace (𝓡∂ 1) x.2))⟩ :
        TangentBundle nativeModel ProdX)) := by
    have hz : ContMDiff 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4)).tangent ∞
        (fun x : Ambient => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ,Euclidean4) Ambient)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,Euclidean4))
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1)
      (M := Ambient) (M' := unitInterval)).comp
      ((hz.comp contMDiff_fst).prodMk (interval_down_smooth.comp contMDiff_snd))
  have hpull : ContMDiff nativeModel nativeModel ∞ (Subtype.val : ProdW → ProdX) :=
    contMDiff_subtype_val (U := CappedBoundary.cappedOpen fullCap)
  exact ((fullLift_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp hProd).comp hpull

theorem sidedSlope_native (x : ProdW) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) sidedHeight x (sidedNativeField x) = -1 := by
  have hc := mfderiv_comp x.val (sidedHeight_smooth.mdifferentiableAt (by simp))
    (fullLift_smooth.mdifferentiableAt (by simp))
  have he : sidedHeight ∘ fullLift = fun p : ProdX => (p.2 : ℝ) := rfl
  rw [he] at hc
  have hd := mfderiv_comp x.val
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
  have h := DFunLike.congr_fun hc (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))
  rw [show (fun p : ProdX => (p.2 : ℝ)) = (fun t : unitInterval => (t : ℝ)) ∘ Prod.snd from rfl,
    hd, mfderiv_snd] at h
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.val.2) (-(1 : TangentSpace (𝓡∂ 1) x.val.2)) =
    mfderiv nativeModel 𝓘(ℝ,ℝ) sidedHeight x (sidedNativeField x) at h
  rw [map_neg, mfderiv_subtypeVal_Icc_one] at h
  exact h.symm

def sidedField (x : ProdW) : TangentSpace fiveModel x :=
  toFiveField sidedNativeField x

theorem sidedSlope (x : ProdW) : dfV fiveModel sidedHeight sidedField x = -1 := by
  rw [show sidedField = toFiveField sidedNativeField from rfl,
    toFiveField_rate sidedHeight sidedHeight_smooth sidedNativeField x, sidedSlope_native]
  rfl

theorem sided_regular (x : ProdW) :
    ¬ IsCriticalPointAt nativeModel sidedHeight x := by
  intro h
  unfold IsCriticalPointAt at h
  have he := sidedSlope_native x
  rw [h, zero_apply] at he
  exact (by norm_num : (0 : ℝ) ≠ -1) he

end Poincare4D.H2F.SidedCarrier
