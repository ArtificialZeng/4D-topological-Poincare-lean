import B2CProductSeedR2

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.ExteriorModel
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


/-- The same compact product is the left component. The right component
has an unbounded native slice at every interior time. -/
abbrev Base := Sphere4 ⊕ Euclidean4
abbrev cap : Opens Base := ⊤
abbrev MW := W cap
abbrev MX := Base × unitInterval

private local instance : IsManifold fiveModel ∞ MW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ MW
  infer_instance

def liftW (x : MX) : MW := ⟨x,Or.inr (by simp [cap])⟩
theorem liftW_continuous : Continuous liftW :=
  continuous_id.subtype_mk _

private theorem liftW_smooth : ContMDiff nativeModel nativeModel ∞ liftW := by
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen cap) _).mp
  exact contMDiff_id

def carrier : Set MW := (fun x : MW => x.val.1) ⁻¹' range (Sum.inl : Sphere4 → Base)
def lowerFace (x : Sphere4) : MW := bottom (cap : Set Base) (.inl x)
def upperFace (x : Sphere4) : MW := top (cap : Set Base) ⟨.inl x,mem_univ _⟩

theorem carrier_clopen : IsClopen carrier := by
  have H : IsClopen (range (Sum.inl : Sphere4 → Base)) :=
    ⟨isClosed_range_inl,isOpen_range_inl⟩
  exact H.preimage (continuous_fst.comp continuous_subtype_val)

theorem lift_left (x : Sphere4) (t : unitInterval) : liftW (.inl x,t) ∈ carrier :=
  mem_range_self x

private theorem compact_carrier : IsCompact carrier := by
  have H : carrier = range (fun z : Sphere4 × unitInterval => liftW (.inl z.1,z.2)) := by
    ext x
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨(p,x.val.2),Subtype.ext (Prod.ext hp rfl)⟩
    · rintro ⟨z,rfl⟩
      exact lift_left z.1 z.2
  rw [H]
  exact isCompact_range (liftW_continuous.comp
    ((continuous_inl.comp continuous_fst).prodMk continuous_snd))

def triad : RelTriad cap where
  carrier := carrier
  lower := range lowerFace
  upper := range upperFace
  side := ∅
  edge := ∅
  boundary := range lowerFace ∪ range upperFace
  compact := compact_carrier
  lower_compact := isCompact_range (liftW_continuous.comp (continuous_inl.prodMk continuous_const))
  upper_compact := isCompact_range (liftW_continuous.comp (continuous_inl.prodMk continuous_const))
  side_compact := isCompact_empty
  lower_in := by rintro _ ⟨z,rfl⟩; exact lift_left z 0
  upper_in := by rintro _ ⟨z,rfl⟩; exact lift_left z 1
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

def height (x : MW) : ℝ := (x.val.2 : ℝ)

theorem height_smooth : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ height := by
  change ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞
    (fun x : CappedBoundary.cappedOpen cap => (x.val.2 : ℝ))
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

private def referenceNativeField (x : MW) : TangentSpace nativeModel x :=
  mfderiv nativeModel nativeModel liftW x.val
    (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))

private theorem referenceNativeField_smooth : ContMDiff nativeModel nativeModel.tangent ∞
    (fun x : MW => (⟨x, referenceNativeField x⟩ : TangentBundle nativeModel MW)) := by
  have hProd : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x : MX => (⟨x, (0, -(1 : TangentSpace (𝓡∂ 1) x.2))⟩ :
        TangentBundle nativeModel MX)) := by
    have hz : ContMDiff 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4)).tangent ∞
        (fun x : Base => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ,Euclidean4) Base)) :=
      Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ,Euclidean4))
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1)
      (M := Base) (M' := unitInterval)).comp
      ((hz.comp contMDiff_fst).prodMk (interval_down_smooth.comp contMDiff_snd))
  have hpull : ContMDiff nativeModel nativeModel ∞ (Subtype.val : MW → MX) :=
    contMDiff_subtype_val (U := CappedBoundary.cappedOpen cap)
  exact ((liftW_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp hProd).comp hpull

private theorem referenceRate_native (x : MW) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) height x (referenceNativeField x) = -1 := by
  have hc := mfderiv_comp x.val (height_smooth.mdifferentiableAt (by simp))
    (liftW_smooth.mdifferentiableAt (by simp))
  have he : height ∘ liftW = fun p : MX => (p.2 : ℝ) := rfl
  rw [he] at hc
  have hd := mfderiv_comp x.val
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
  have h := DFunLike.congr_fun hc (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))
  rw [show (fun p : MX => (p.2 : ℝ)) = (fun t : unitInterval => (t : ℝ)) ∘ Prod.snd from rfl,
    hd, mfderiv_snd] at h
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.val.2) (-(1 : TangentSpace (𝓡∂ 1) x.val.2)) =
    mfderiv nativeModel 𝓘(ℝ,ℝ) height x (referenceNativeField x) at h
  rw [map_neg, mfderiv_subtypeVal_Icc_one] at h
  exact h.symm

private def referenceField (x : MW) : TangentSpace fiveModel x :=
  toFiveField referenceNativeField x

theorem referenceRate (x : MW) : dfV fiveModel height referenceField x = -1 := by
  rw [show referenceField = toFiveField referenceNativeField from rfl,
    toFiveField_rate height height_smooth referenceNativeField x, referenceRate_native]
  rfl

private theorem height_regular (x : MW) :
    ¬ IsCriticalPointAt nativeModel height x := by
  intro h
  unfold IsCriticalPointAt at h
  have he := referenceRate_native x
  rw [h, zero_apply] at he
  exact (by norm_num : (0 : ℝ) ≠ -1) he

def boundaryData : BoundaryData triad where
  base := height
  smooth := height_smooth
  N := height ⁻¹' (Iio (1/8) ∪ Ioi (7/8))
  open_N := (isOpen_Iio.union isOpen_Ioi).preimage height_smooth.continuous
  faces_in := by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact Or.inl (by change (0 : ℝ) < 1/8; norm_num)
    · exact Or.inr (by change (7/8 : ℝ) < 1; norm_num)
  lower := by rintro _ ⟨x, rfl⟩; rfl
  upper := by rintro _ ⟨x, rfl⟩; rfl
  side := fun x => False.elim x.property
  regular := fun x _ => height_regular x
  range := fun x _ => x.val.2.property
  Vref := referenceField
  Vref_smooth := toFiveField_smooth referenceNativeField referenceNativeField_smooth
  Vref_negative := fun x _ => by change dfV fiveModel height referenceField x < 0; rw [referenceRate]; norm_num
  side_tangent := fun _ h => False.elim h.1

private theorem seed_critical_empty_aux :
    {x : MW | x ∈ triad.carrier ∧
      IsCriticalPointAt nativeModel height x} = ∅ :=
  eq_empty_iff_forall_notMem.mpr (fun x h => height_regular x h.2)

/-- The collar height itself is a seed on the nondegenerate product. -/
def seed : MorseState boundaryData where
  f := height
  smooth := height_smooth
  fixed := fun _ _ => rfl
  range := boundaryData.range
  critical := seed_critical_empty_aux ▸ finite_empty
  nondegenerate := fun x _ h => (height_regular x h).elim
  critical_interior := fun x _ h => (height_regular x h).elim
  support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl⟩
  V := referenceField
  V_smooth := boundaryData.Vref_smooth
  V_fixed := fun _ _ => rfl
  negative := fun x _ _ => by change dfV fiveModel height referenceField x < 0; rw [referenceRate]; norm_num
  chart := fun x _ h => (height_regular x h).elim
  model := fun x _ h _ _ => (height_regular x h).elim
  joint_support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem reference_descent (x : MW) :
    dfV fiveModel boundaryData.base boundaryData.Vref x < 0 := by
  change dfV fiveModel height referenceField x < 0
  rw [referenceRate]
  norm_num

theorem seed_critical_empty : Crit seed = ∅ := seed_critical_empty_aux

end Poincare4D.B2S.ExteriorModel
