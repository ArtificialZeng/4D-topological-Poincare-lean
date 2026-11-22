import B2CExteriorModelR3b
import B2CZeroOneWindowCompactness

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.ExteriorModel
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W cap
private abbrev PX := Base × unitInterval

private local instance : IsManifold fiveModel ∞ PW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ PW
  infer_instance

private theorem productLift_smooth3 : ContMDiff nativeModel nativeModel ∞ liftW := by
  change ContMDiff nativeModel nativeModel ∞
    (fun x : PX => (⟨x, _⟩ : CappedBoundary.cappedOpen cap))
  apply (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen cap) _).mp
  exact contMDiff_id

private def productLine (x : PW) (t : ℝ) : PW :=
  liftW (x.val.1, Set.projIcc (0 : ℝ) 1 zero_le_one (height x - t))

private theorem productLine_start (x : PW) : productLine x 0 = x := by
  apply Subtype.ext
  change (x.val.1,Set.projIcc (0 : ℝ) 1 zero_le_one (height x - 0)) = x.val
  have hx : height x ∈ Icc (0 : ℝ) 1 := x.val.2.property
  rw [sub_zero,Set.projIcc_of_mem zero_le_one hx]
  rfl

private theorem productLine_height (x : PW) {t : ℝ}
    (ht : height x - t ∈ Icc (0 : ℝ) 1) :
    height (productLine x t) = height x - t :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ht)

set_option backward.isDefEq.respectTransparency false in
private theorem productLine_integral (x : PW) {J : Set ℝ}
    (hJ : MapsTo (fun t => height x - t) J (Icc (0 : ℝ) 1)) :
    IsMIntegralCurveOn (I := fiveModel) (productLine x) boundaryData.Vref J := by
  intro t ht
  let φ : ℝ → ℝ := fun s => height x - s
  let j := Set.projIcc (0 : ℝ) 1 zero_le_one
  let p : ℝ → PX := fun s => (x.val.1,j (φ s))
  have hdφ : HasDerivAt φ (-1) t := by
    have hc : HasDerivAt (fun _ : ℝ => height x) 0 t := hasDerivAt_const t _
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
  rw [show (fun t => height x - t) t = φ t from rfl, hI] at hdv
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
  have hv := ((modelChange cap).contMDiff.mdifferentiableAt
    (by simp) (x := productLine x t)).hasMFDerivAt
  have h := hv.comp_hasMFDerivWithinAt t (hl.comp_hasMFDerivWithinAt t hp)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  change mfderiv nativeModel fiveModel (modelChange cap) (productLine x t)
    (mfderiv nativeModel nativeModel liftW (p t) ((a : ℝ) • ((0,e) : TangentSpace nativeModel (p t)))) =
      (a : ℝ) • boundaryData.Vref (productLine x t)
  rw [map_smul,map_smul]
  rfl

private theorem product_closed_bands :
    closure boundaryData.N ⊆ height ⁻¹' (Iic (1/8) ∪ Ici (7/8)) := by
  apply closure_minimal (preimage_mono (union_subset_union Iio_subset_Iic_self Ioi_subset_Ici_self))
  exact ((isClosed_Iic.union isClosed_Ici).preimage boundaryData.smooth.continuous)

/-- A genuine product collar with a selectable band containing its two
closed end collars. The actual marked set stays fixed. -/
def collarBand (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    AdmissibleInputR3 boundaryData where
  toAdmissibleInput := {
    lower_nonempty := ⟨_,mem_range_self (Classical.choice (inferInstance : Nonempty Sphere4))⟩
    upper_nonempty := ⟨_,mem_range_self (Classical.choice (inferInstance : Nonempty Sphere4))⟩
    frontier_descent := fun x _ => reference_descent x
    closed_collar_descent := fun x _ => reference_descent x }
  frontier_in := by
    rw [show triad.carrier = carrier from rfl,carrier_clopen.frontier_eq]
    exact empty_subset _
  δ := δ
  δ_pos := by linarith
  δ_lt_half := hδ'
  low := (closure boundaryData.N ∩ carrier) ∩ height ⁻¹' Iic (1/8)
  high := (closure boundaryData.N ∩ carrier) ∩ height ⁻¹' Ici (7/8)
  side := ∅
  partition := by
    ext x
    simp only [triad,union_empty,mem_union,mem_inter_iff,mem_preimage]
    constructor
    · intro hx
      exact (product_closed_bands hx.1).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩)
    · exact fun h => h.elim And.left And.left
  low_height := fun _ h => h.2.trans hδ
  high_height := fun _ h => (show 1-δ ≤ (7/8 : ℝ) by linarith).trans h.2
  low_fiber := by
    intro x hx
    have hx01 : height x ∈ Icc (0 : ℝ) 1 := x.val.2.property
    let T := height x
    have h01 : MapsTo (fun t => height x - t) (Icc 0 T) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hx01.2⟩
    refine ⟨T,hx01.1,productLine x,productLine_start x,?_,?_,productLine_integral x h01⟩
    · obtain ⟨z,hz⟩ := hx.1.2
      use z
      apply Subtype.ext
      change (Sum.inl z, (0 : unitInterval)) = (productLine x T).val
      rw [hz]
      congr 1
      apply Subtype.ext
      change (0 : ℝ) = height (productLine x T)
      rw [productLine_height x (h01 ⟨hx01.1,le_rfl⟩)]
      exact (sub_self _).symm
    · intro t ht
      by_cases hz : t = 0
      · simpa only [hz,productLine_start] using hx
      have hval : height (productLine x t) < 1/8 := by
        rw [productLine_height x (h01 ht)]
        exact (sub_lt_self _ (lt_of_le_of_ne ht.1 (Ne.symm hz))).trans_le hx.2
      exact ⟨⟨subset_closure (Or.inl hval),hx.1.2⟩,hval.le⟩
  high_fiber := by
    intro x hx
    have hx01 : height x ∈ Icc (0 : ℝ) 1 := x.val.2.property
    let T := height x - 1
    have hT : T ≤ 0 := sub_nonpos.mpr hx01.2
    have h01 : MapsTo (fun t => height x - t) (Icc T 0) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact ⟨hx01.1.trans (by linarith [ht.2]),sub_le_comm.mp ht.1⟩
    refine ⟨T,hT,productLine x,productLine_start x,?_,?_,productLine_integral x h01⟩
    · obtain ⟨z,hz⟩ := hx.1.2
      use z
      apply Subtype.ext
      change (Sum.inl z, (1 : unitInterval)) = (productLine x T).val
      rw [hz]
      congr 1
      apply Subtype.ext
      change (1 : ℝ) = height (productLine x T)
      rw [productLine_height x (h01 ⟨le_rfl,hT⟩)]
      dsimp [T]
      ring
    · intro t ht
      by_cases hz : t = 0
      · simpa only [hz,productLine_start] using hx
      have hval : (7/8 : ℝ) < height (productLine x t) := by
        rw [productLine_height x (h01 ht)]
        exact hx.2.trans_lt (by linarith [lt_of_le_of_ne ht.2 hz])
      exact ⟨⟨subset_closure (Or.inr hval),hx.1.2⟩,hval.le⟩
  side_fiber := fun _ h => False.elim h
  side_unit := fun _ h => False.elim h


def admissible : StandaloneR3b.AdmissibleInputR3 boundaryData :=
  (collarBand (1/8) le_rfl (by norm_num)).toStandalone

private def rightRead (x : PW) : Euclidean4 := x.val.1.elim (fun _ => 0) id

private theorem rightRead_continuous : Continuous rightRead :=
  (continuous_const.sumElim continuous_id).comp (continuous_fst.comp continuous_subtype_val)

/-- Every middle ambient band contains the entire unbounded right slice,
even though the left slab is compact and has the product collar. -/
theorem noncompact_exterior : StandaloneR3b.B2CNoncompactExteriorBandsR3b admissible := by
  intro a b ha hab hb K hK
  have ham : 0 < a := admissible.δ_pos.trans ha
  have hbm : a < 1 := hab.trans (hb.trans (by linarith [admissible.δ_pos]))
  let t : unitInterval := ⟨a,ham.le,hbm.le⟩
  have hnot : ∃ z : Euclidean4, liftW (.inr z,t) ∉ K := by
    by_contra! h
    have hAll : rightRead '' K = univ := by
      apply eq_univ_of_forall
      intro z
      exact ⟨liftW (.inr z,t),h z,rfl⟩
    have hC := hK.image rightRead_continuous
    rw [hAll] at hC
    exact NormedSpace.unbounded_univ ℝ Euclidean4 hC.isBounded
  obtain ⟨z,hz⟩ := hnot
  refine ⟨liftW (.inr z,t),?_,hz,⟨le_rfl,hab.le⟩⟩
  rintro ⟨u,hu⟩
  exact Sum.inl_ne_inr hu

end Poincare4D.B2S.ExteriorModel
