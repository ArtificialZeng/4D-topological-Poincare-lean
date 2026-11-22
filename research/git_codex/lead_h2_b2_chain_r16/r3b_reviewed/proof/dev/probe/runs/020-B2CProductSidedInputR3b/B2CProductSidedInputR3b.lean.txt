import B2CStandaloneTransferR3b
import B2CProductBandGeometry

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace Metric
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2
private abbrev PX := Sphere4 × unitInterval

private local instance : IsManifold fiveModel ∞ PW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ PW
  infer_instance

private theorem productLift_smooth3 : ContMDiff nativeModel nativeModel ∞ productLiftR2 := by
  change ContMDiff nativeModel nativeModel ∞
    (fun x : PX => (⟨x, _⟩ : CappedBoundary.cappedOpen productCapR2))
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen productCapR2) _).mp
  exact contMDiff_id

private def productLine (x : PW) (t : ℝ) : PW :=
  productLiftR2 (x.val.1, Set.projIcc (0 : ℝ) 1 zero_le_one (productHeightR2 x - t))

private theorem productLine_start (x : PW) : productLine x 0 = x := by
  apply Subtype.ext
  change (x.val.1,Set.projIcc (0 : ℝ) 1 zero_le_one (productHeightR2 x - 0)) = x.val
  have hx : productHeightR2 x ∈ Icc (0 : ℝ) 1 := x.val.2.property
  rw [sub_zero,Set.projIcc_of_mem zero_le_one hx]
  rfl

private theorem productLine_height (x : PW) {t : ℝ}
    (ht : productHeightR2 x - t ∈ Icc (0 : ℝ) 1) :
    productHeightR2 (productLine x t) = productHeightR2 x - t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)

set_option backward.isDefEq.respectTransparency false in
private theorem productLine_integral (x : PW) {J : Set ℝ}
    (hJ : MapsTo (fun t => productHeightR2 x - t) J (Icc (0 : ℝ) 1)) :
    IsMIntegralCurveOn (I := fiveModel) (productLine x) productBoundaryR2.Vref J := by
  intro t ht
  let φ : ℝ → ℝ := fun s => productHeightR2 x - s
  let j := Set.projIcc (0 : ℝ) 1 zero_le_one
  let p : ℝ → PX := fun s => (x.val.1,j (φ s))
  have hdφ : HasDerivAt φ (-1) t := by
    have hc : HasDerivAt (fun _ : ℝ => productHeightR2 x) 0 t := hasDerivAt_const t _
    have hi : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    convert hc.sub hi using 1 <;> norm_num
  have hdφ' : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) φ J t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-1)) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr hdφ.hasDerivWithinAt.hasFDerivWithinAt
  have hj : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ j (Icc (0 : ℝ) 1) :=
    contMDiffOn_projIcc
  have hdj := hj.mdifferentiableOn (by simp) _ (hJ ht)
  have hdv := hdj.hasMFDerivWithinAt
  have hI : mfderivWithin 𝓘(ℝ,ℝ) (𝓡∂ 1) j (Icc (0 : ℝ) 1) (φ t) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (1 : TangentSpace (𝓡∂ 1) (j (φ t))) := by
    apply ContinuousLinearMap.ext_ring
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
    exact mfderivWithin_projIcc_one (hJ ht)
  rw [show (fun t => productHeightR2 x - t) t = φ t from rfl, hI] at hdv
  have hz : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4)
      (fun _ : ℝ => x.val.1) J t 0 := hasMFDerivWithinAt_const _ _ _
  let e : TangentSpace (𝓡∂ 1) (j (φ t)) := -(1 : TangentSpace (𝓡∂ 1) (j (φ t)))
  have hp0 := hz.prodMk (hdv.comp t hdφ' hJ)
  let v : TangentSpace (𝓡∂ 1) (j (φ t)) := 1
  let e : TangentSpace (𝓡∂ 1) (j (φ t)) := -v
  have hp : HasMFDerivWithinAt 𝓘(ℝ,ℝ) nativeModel p J t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0,e) : TangentSpace nativeModel (p t))) := by
    apply hp0.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    change ((0 : ℝ →L[ℝ] Euclidean4).prod ((1 : ℝ →L[ℝ] ℝ).smulRight v ∘L
      (1 : ℝ →L[ℝ] ℝ).smulRight (-1))) a =
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((0,e) : Euclidean4 × TangentSpace (𝓡∂ 1) (j (φ t)))) a
    simp [e, smul_neg, neg_smul]
  have hl := (productLift_smooth3.mdifferentiableAt (by simp) (x := p t)).hasMFDerivAt
  have hv := ((modelChange productCapR2).contMDiff.mdifferentiableAt
    (by simp) (x := productLine x t)).hasMFDerivAt
  have h := hv.comp_hasMFDerivWithinAt t (hl.comp_hasMFDerivWithinAt t hp)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  change mfderiv nativeModel fiveModel (modelChange productCapR2) (productLine x t)
    (mfderiv nativeModel nativeModel productLiftR2 (p t) ((a : ℝ) • ((0,e) : TangentSpace nativeModel (p t)))) =
      (a : ℝ) • productBoundaryR2.Vref (productLine x t)
  rw [map_smul,map_smul]
  rfl

private def productNativeField (x : PW) : TangentSpace nativeModel x :=
  mfderiv nativeModel nativeModel productLiftR2 x.val
    (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))

private theorem productSlope_native (x : PW) :
    mfderiv nativeModel 𝓘(ℝ,ℝ) productHeightR2 x (productNativeField x) = -1 := by
  have hs : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ productHeightR2 := productBoundaryR2.smooth
  have hc := mfderiv_comp x.val (hs.mdifferentiableAt (by simp))
    (productLift_smooth3.mdifferentiableAt (by simp))
  have he : productHeightR2 ∘ productLiftR2 = fun p : PX => (p.2 : ℝ) := rfl
  rw [he] at hc
  have hd := mfderiv_comp x.val
    ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
  have h := DFunLike.congr_fun hc (0, -(1 : TangentSpace (𝓡∂ 1) x.val.2))
  rw [show (fun p : PX => (p.2 : ℝ)) = (fun t : unitInterval => (t : ℝ)) ∘ Prod.snd from rfl,
    hd, mfderiv_snd] at h
  change (mfderiv (𝓡∂ 1) 𝓘(ℝ,ℝ) (fun t : unitInterval => (t : ℝ)) x.val.2) (-(1 : TangentSpace (𝓡∂ 1) x.val.2)) =
    mfderiv nativeModel 𝓘(ℝ,ℝ) productHeightR2 x (productNativeField x) at h
  rw [map_neg, mfderiv_subtypeVal_Icc_one] at h
  exact h.symm

private def productField (x : PW) : TangentSpace fiveModel x :=
  toFiveField productNativeField x

theorem productUnitSlopeR3b (x : PW) : dfV fiveModel productBoundaryR2.base productBoundaryR2.Vref x = -1 := by
  change dfV fiveModel productHeightR2 productField x = -1
  rw [show productField = toFiveField productNativeField from rfl,
    toFiveField_rate productHeightR2 productBoundaryR2.smooth productNativeField x, productSlope_native]
  rfl

private def tube (c : Sphere4) (r : ℝ) : Set PW :=
  (fun x : PW => x.val.1) ⁻¹' ball c r

private theorem base_projection_continuous : Continuous (fun x : PW => x.val.1) :=
  continuous_fst.comp continuous_subtype_val

private theorem vertical_retraction_continuous (v : unitInterval) :
    Continuous (fun x : PW => productLiftR2 (x.val.1,v)) :=
  productLift_smooth3.continuous.comp (base_projection_continuous.prodMk continuous_const)

private theorem closed_tube_vertical {c : Sphere4} {r : ℝ} {x : PW}
    (hx : x ∈ closure (tube c r)) (t : ℝ) :
    productLine x t ∈ closure (tube c r) := by
  let v := (productLine x t).val.2
  have h := mem_closure_image (vertical_retraction_continuous v).continuousAt hx
  apply closure_mono _ h
  rintro _ ⟨y,hy,rfl⟩
  exact hy

/-- The same compact product with a protected longitudinal tube over
an open spherical ball, in addition to the horizontal collars. -/
def productSidedBoundaryR3b (c : Sphere4) (r : ℝ) : BoundaryData productTriadR2 :=
  { productBoundaryR2 with
    N := productBoundaryR2.N ∪ tube c r
    open_N := productBoundaryR2.open_N.union (isOpen_ball.preimage base_projection_continuous)
    faces_in := productBoundaryR2.faces_in.trans subset_union_left
    regular := fun x _ hc => by
      have h := productCrit_emptyR2
      exact (show x ∈ (∅ : Set PW) from h ▸ ⟨mem_univ _,hc⟩).elim
    Vref_negative := fun x _ => productDescentR2 x }

private abbrev ordinaryBand := productCollarBandR3 (1/8) le_rfl (by norm_num)

namespace StandaloneR3b

/-- The side is invariant because each reference fiber retains its
spherical coordinate all the way from height zero to height one. -/
def productSidedInputR3b (c : Sphere4) (r : ℝ) :
    AdmissibleInputR3 (productSidedBoundaryR3b c r) where
  toAdmissibleInput :=
    ⟨productLower_nonempty,productUpper_nonempty,fun x _ => productDescentR2 x,
      fun x _ => productDescentR2 x⟩
  frontier_in := by change frontier (univ : Set PW) ⊆ _; simp
  δ := 1/8
  δ_pos := by norm_num
  δ_lt_half := by norm_num
  low := ordinaryBand.low
  high := ordinaryBand.high
  side := closure (tube c r)
  partition := by
    change closure (productBoundaryR2.N ∪ tube c r) ∩ univ =
      ordinaryBand.low ∪ ordinaryBand.high ∪ closure (tube c r)
    rw [inter_univ,closure_union]
    have h := ordinaryBand.partition
    change closure productBoundaryR2.N ∩ univ = ordinaryBand.low ∪ ordinaryBand.high ∪ ∅ at h
    simp only [inter_univ,union_empty] at h
    rw [h]
  low_height := ordinaryBand.low_height
  high_height := ordinaryBand.high_height
  low_fiber := ordinaryBand.low_fiber
  high_fiber := ordinaryBand.high_fiber
  side_fiber := by
    intro x hx
    have hr : MapsTo (fun t => productHeightR2 x - t)
        (Icc (productHeightR2 x - 1) (productHeightR2 x)) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact ⟨sub_nonneg.mpr ht.2,sub_le_comm.mp ht.1⟩
    exact ⟨productLine x,productLine_start x,fun t _ => closed_tube_vertical hx t,
      productLine_integral x hr,fun t ht => productLine_height x (hr ht)⟩
  side_unit := fun x _ => productUnitSlopeR3b x

theorem productSidedInput_side_pointR3b (c : Sphere4) {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    productLiftR2 (c,t) ∈ (productSidedInputR3b c r).side :=
  subset_closure (by change dist c c < r; simpa)

def productSidedSeedR3b (c : Sphere4) (r : ℝ) :
    AdmissibleState (productSidedInputR3b c r) := by
  let S := productSeedR2
  have hreg (x : PW) (hx : IsCriticalPointAt nativeModel S.f x) : False :=
    (show x ∈ (∅ : Set PW) from productCrit_emptyR2 ▸ ⟨mem_univ x,hx⟩).elim
  let T : MorseState (productSidedBoundaryR3b c r) :=
    { f := S.f
      smooth := S.smooth
      fixed := fun _ _ => rfl
      range := S.range
      critical := S.critical
      nondegenerate := S.nondegenerate
      critical_interior := fun x _ hc => (hreg x hc).elim
      support := ⟨∅,⟨isCompact_empty,empty_subset _⟩,fun _ _ => rfl⟩
      V := S.V
      V_smooth := S.V_smooth
      V_fixed := fun _ _ => rfl
      negative := S.negative
      chart := S.chart
      model := S.model
      joint_support := ⟨∅,⟨isCompact_empty,empty_subset _⟩,fun _ _ => rfl,fun _ _ => rfl⟩ }
  exact ⟨T,fun x hx => (hreg x hx.2).elim⟩

end StandaloneR3b
end Poincare4D.B2S
