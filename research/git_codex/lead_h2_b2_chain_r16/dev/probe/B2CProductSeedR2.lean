import B2SStatements
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The full cap of the compact smooth four-sphere. -/
abbrev productCapR2 : Opens Sphere4 := ⊤

private abbrev ProdW := W productCapR2
private abbrev ProdX := Sphere4 × unitInterval

private local instance : IsManifold fiveModel ∞ ProdW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProdW
  infer_instance

def productLiftR2 (x : ProdX) : ProdW := ⟨x, Or.inr (by simp [productCapR2])⟩

private theorem productLift_smooth : ContMDiff nativeModel nativeModel ∞ productLiftR2 := by
  change ContMDiff nativeModel nativeModel ∞
    (fun x : ProdX => (⟨x, _⟩ : CappedBoundary.cappedOpen productCapR2))
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen productCapR2) _).mp
  exact contMDiff_id

private theorem productLift_surjective : Surjective productLiftR2 :=
  fun x => ⟨x.val, Subtype.ext rfl⟩

private theorem productCarrier_compact : IsCompact (univ : Set ProdW) := by
  rw [← productLift_surjective.range_eq]
  exact isCompact_range productLift_smooth.continuous

private theorem sphere_resident : Nonempty Sphere4 := inferInstance

/-- The whole compact cylinder with its two full horizontal faces. -/
def productTriadR2 : RelTriad productCapR2 where
  carrier := univ
  lower := range (ProperCobordism.bottom (productCapR2 : Set Sphere4))
  upper := range (ProperCobordism.top (productCapR2 : Set Sphere4))
  side := ∅
  edge := ∅
  boundary := range (ProperCobordism.bottom (productCapR2 : Set Sphere4)) ∪
    range (ProperCobordism.top (productCapR2 : Set Sphere4))
  compact := productCarrier_compact
  lower_compact := isCompact_range (ProperCobordism.bottom (productCapR2 : Set Sphere4)).continuous
  upper_compact := by
    have he : range (ProperCobordism.top (productCapR2 : Set Sphere4)) =
        range (fun x : Sphere4 => productLiftR2 (x, 1)) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val, Subtype.ext rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨⟨x, by simp [productCapR2]⟩, Subtype.ext rfl⟩
    rw [he]
    exact isCompact_range (productLift_smooth.continuous.comp (continuous_id.prodMk continuous_const))
  side_compact := isCompact_empty
  lower_in := subset_univ _
  upper_in := subset_univ _
  side_in := empty_subset _
  boundary_eq := by simp
  edge_eq := by simp
  side_chart :=
    { toFun := fun x => False.elim x.property
      invFun := fun x => False.elim x.1.property
      left_inv := fun x => False.elim x.property
      right_inv := fun x => False.elim x.1.property
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  side_lower := fun x => False.elim x.property
  side_upper := fun x => False.elim x.property

theorem productLower_nonempty : productTriadR2.lower.Nonempty := by
  obtain ⟨x⟩ := sphere_resident
  exact ⟨_, x, rfl⟩

theorem productUpper_nonempty : productTriadR2.upper.Nonempty := by
  obtain ⟨x⟩ := sphere_resident
  exact ⟨_, ⟨x, by simp [productCapR2]⟩, rfl⟩

/-- The reference function on the actual cylinder is product height. -/
def productHeightR2 (x : ProdW) : ℝ := (x.val.2 : ℝ)

private theorem productHeight_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ productHeightR2 := by
  change ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞
    (fun x : CappedBoundary.cappedOpen productCapR2 => (x.val.2 : ℝ))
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

private def productNativeField (x : ProdW) : TangentSpace nativeModel x :=
  mfderiv nativeModel nativeModel productLiftR2 x.val
    (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))

private theorem productNativeField_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x : ProdW => (⟨x, productNativeField x⟩ : TangentBundle nativeModel ProdW)) := by
  have hProd : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x : ProdX => (⟨x, (0, -(1 : TangentSpace (𝓡∂ 1) x.2))⟩ :
        TangentBundle nativeModel ProdX)) := by
    have hz : ContMDiff 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4)).tangent ∞
        (fun x : Sphere4 => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ,Euclidean4) Sphere4)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,Euclidean4))
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1)
      (M := Sphere4) (M' := unitInterval)).comp
      ((hz.comp contMDiff_fst).prodMk (interval_down_smooth.comp contMDiff_snd))
  have hpull : ContMDiff nativeModel nativeModel ∞ (Subtype.val : ProdW → ProdX) :=
    contMDiff_subtype_val (U := CappedBoundary.cappedOpen productCapR2)
  exact ((productLift_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp hProd).comp hpull

private theorem productSlope_native (x : ProdW) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) productHeightR2 x (productNativeField x) = -1 := by
  have hc := mfderiv_comp x.val (productHeight_smooth.mdifferentiableAt (by simp))
    (productLift_smooth.mdifferentiableAt (by simp))
  have he : productHeightR2 ∘ productLiftR2 = fun p : ProdX => (p.2 : ℝ) := rfl
  rw [he] at hc
  have hd := mfderiv_comp x.val
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
  have h := DFunLike.congr_fun hc (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))
  rw [show (fun p : ProdX => (p.2 : ℝ)) = (fun t : unitInterval => (t : ℝ)) ∘ Prod.snd from rfl,
    hd, mfderiv_snd] at h
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.val.2) (-(1 : TangentSpace (𝓡∂ 1) x.val.2)) =
    mfderiv nativeModel 𝓘(ℝ,ℝ) productHeightR2 x (productNativeField x) at h
  rw [map_neg, mfderiv_subtypeVal_Icc_one] at h
  exact h.symm

private def productField (x : ProdW) : TangentSpace fiveModel x :=
  toFiveField productNativeField x

private theorem productSlope (x : ProdW) : dfV fiveModel productHeightR2 productField x = -1 := by
  rw [show productField = toFiveField productNativeField from rfl,
    toFiveField_rate productHeightR2 productHeight_smooth productNativeField x, productSlope_native]
  rfl

private theorem product_regular (x : ProdW) :
    ¬ IsCriticalPointAt nativeModel productHeightR2 x := by
  intro h
  unfold IsCriticalPointAt at h
  have he := productSlope_native x
  rw [h, zero_apply] at he
  exact (by norm_num : (0 : ℝ) ≠ -1) he

def productBoundaryR2 : BoundaryData productTriadR2 where
  base := productHeightR2
  smooth := productHeight_smooth
  N := productHeightR2 ⁻¹' (Iio (1/8) ∪ Ioi (7/8))
  open_N := (isOpen_Iio.union isOpen_Ioi).preimage productHeight_smooth.continuous
  faces_in := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact Or.inl (by change (0 : ℝ) < 1/8; norm_num)
    · exact Or.inr (by change (7/8 : ℝ) < 1; norm_num)
  lower := by rintro _ ⟨x, rfl⟩; rfl
  upper := by rintro _ ⟨x, rfl⟩; rfl
  side := fun x => False.elim x.property
  regular := fun x _ => product_regular x
  range := fun x _ => x.val.2.property
  Vref := productField
  Vref_smooth := toFiveField_smooth productNativeField productNativeField_smooth
  Vref_negative := fun x _ => by change dfV fiveModel productHeightR2 productField x < 0; rw [productSlope]; norm_num
  side_tangent := fun _ h => False.elim h.1

private theorem product_critical_empty :
    {x : ProdW | x ∈ productTriadR2.carrier ∧
      IsCriticalPointAt nativeModel productHeightR2 x} = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun x h => product_regular x h.2)

/-- The collar height itself is a seed on the nondegenerate product. -/
def productSeedR2 : MorseState productBoundaryR2 where
  f := productHeightR2
  smooth := productHeight_smooth
  fixed := fun _ _ => rfl
  range := productBoundaryR2.range
  critical := product_critical_empty ▸ finite_empty
  nondegenerate := fun x _ h => (product_regular x h).elim
  critical_interior := fun x _ h => (product_regular x h).elim
  support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl⟩
  V := productField
  V_smooth := productBoundaryR2.Vref_smooth
  V_fixed := fun _ _ => rfl
  negative := fun x _ _ => by change dfV fiveModel productHeightR2 productField x < 0; rw [productSlope]; norm_num
  chart := fun x _ h => (product_regular x h).elim
  model := fun x _ h _ _ => (product_regular x h).elim
  joint_support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem productDescentR2 (x : ProdW) :
    dfV fiveModel productBoundaryR2.base productBoundaryR2.Vref x < 0 := by
  change dfV fiveModel productHeightR2 productField x < 0
  rw [productSlope]
  norm_num

theorem productCrit_emptyR2 : Crit productSeedR2 = ∅ := product_critical_empty

end Poincare4D.B2S
