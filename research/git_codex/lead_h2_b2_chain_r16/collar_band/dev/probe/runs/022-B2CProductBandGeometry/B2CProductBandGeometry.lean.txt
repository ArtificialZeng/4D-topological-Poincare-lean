import B2CStatementsR3
import B2CSanityR2

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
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

private theorem product_closed_bands :
    closure productBoundaryR2.N ⊆ productHeightR2 ⁻¹' (Iic (1/8) ∪ Ici (7/8)) := by
  apply closure_minimal (preimage_mono (union_subset_union Iio_subset_Iic_self Ioi_subset_Ici_self))
  exact ((isClosed_Iic.union isClosed_Ici).preimage productBoundaryR2.smooth.continuous)

/-- A genuine product collar with a selectable band containing its two
closed end collars. The actual marked set stays fixed. -/
def productCollarBandR3 (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    AdmissibleInputR3 productBoundaryR2 where
  toAdmissibleInput := productAdmissibleR2
  frontier_in := by change frontier (univ : Set PW) ⊆ _; simp
  δ := δ
  δ_pos := by linarith
  δ_lt_half := hδ'
  low := closure productBoundaryR2.N ∩ productHeightR2 ⁻¹' Iic (1/8)
  high := closure productBoundaryR2.N ∩ productHeightR2 ⁻¹' Ici (7/8)
  side := ∅
  partition := by
    ext x
    simp only [productTriadR2,inter_univ,union_empty,mem_union,mem_inter_iff,mem_preimage]
    constructor
    · intro hx
      exact (product_closed_bands hx).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)
    · exact fun h => h.elim And.left And.left
  low_height := fun _ h => h.2.trans hδ
  high_height := fun _ h => (show 1-δ ≤ (7/8 : ℝ) by linarith).trans h.2
  low_fiber := by
    intro x hx
    have hx01 : productHeightR2 x ∈ Icc (0 : ℝ) 1 := x.val.2.property
    let T := productHeightR2 x
    have h01 : MapsTo (fun t => productHeightR2 x - t) (Icc 0 T) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hx01.2⟩
    refine ⟨T,hx01.1,productLine x,productLine_start x,?_,?_,productLine_integral x h01⟩
    · use x.val.1
      apply Subtype.ext
      change (x.val.1, (0 : unitInterval)) = (productLine x T).val
      congr 1
      apply Subtype.ext
      change (0 : ℝ) = productHeightR2 (productLine x T)
      rw [productLine_height x (h01 ⟨hx01.1,le_rfl⟩)]
      exact (sub_self _).symm
    · intro t ht
      by_cases hz : t = 0
      · simpa only [hz,productLine_start] using hx
      have hval : productHeightR2 (productLine x t) < 1/8 := by
        rw [productLine_height x (h01 ht)]
        exact (sub_lt_self _ (lt_of_le_of_ne ht.1 (Ne.symm hz))).trans_le hx.2
      exact ⟨subset_closure (Or.inl hval),hval.le⟩
  high_fiber := by
    intro x hx
    have hx01 : productHeightR2 x ∈ Icc (0 : ℝ) 1 := x.val.2.property
    let T := productHeightR2 x - 1
    have hT : T ≤ 0 := sub_nonpos.mpr hx01.2
    have h01 : MapsTo (fun t => productHeightR2 x - t) (Icc T 0) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact ⟨hx01.1.trans (by linarith [ht.2]),sub_le_comm.mp ht.1⟩
    refine ⟨T,hT,productLine x,productLine_start x,?_,?_,productLine_integral x h01⟩
    · use (⟨x.val.1,by simp [productCapR2]⟩ : productCapR2)
      apply Subtype.ext
      change (x.val.1, (1 : unitInterval)) = (productLine x T).val
      congr 1
      apply Subtype.ext
      change (1 : ℝ) = productHeightR2 (productLine x T)
      rw [productLine_height x (h01 ⟨le_rfl,hT⟩)]
      dsimp [T]
      ring
    · intro t ht
      by_cases hz : t = 0
      · simpa only [hz,productLine_start] using hx
      have hval : (7/8 : ℝ) < productHeightR2 (productLine x t) := by
        rw [productLine_height x (h01 ht)]
        exact hx.2.trans_lt (by linarith [lt_of_le_of_ne ht.2 hz])
      exact ⟨subset_closure (Or.inr hval),hval.le⟩
  side_fiber := fun _ h => False.elim h
  side_unit := fun _ h => False.elim h

def productBandedSeedR3 (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    AdmissibleState (productCollarBandR3 δ hδ hδ') :=
  ⟨productSeedR2, fun x hx => by rw [productCrit_emptyR2] at hx; exact False.elim hx⟩

theorem product_nonvacuity_correctedR3 :
    Nonempty (AdmissibleInputR3 productBoundaryR2) ∧
      ∃ A : AdmissibleInputR3 productBoundaryR2, B2S1R3 A := by
  let A := productCollarBandR3 (1/8) le_rfl (by norm_num)
  exact ⟨⟨A⟩,A,⟨productBandedSeedR3 (1/8) le_rfl (by norm_num)⟩⟩

end Poincare4D.B2S
