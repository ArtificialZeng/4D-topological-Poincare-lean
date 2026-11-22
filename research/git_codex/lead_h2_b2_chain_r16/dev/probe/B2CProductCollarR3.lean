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
    simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]
      using mfderivWithin_projIcc_one (hJ ht)
  rw [show (fun t => productHeightR2 x - t) t = φ t from rfl, hI] at hdv
  have hz : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Euclidean4)
      (fun _ : ℝ => x.val.1) J t 0 := hasMFDerivWithinAt_const _ _ _
  have hp := hz.prodMk (hdv.comp t hdφ' hJ)
  have hl := (productLift_smooth3.mdifferentiableAt (by simp) (x := p t)).hasMFDerivAt
  have hv := ((modelChange productCapR2).contMDiff.mdifferentiableAt
    (by simp) (x := productLine x t)).hasMFDerivAt
  have h := hv.comp_hasMFDerivWithinAt t (hl.comp_hasMFDerivWithinAt t hp)
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smulRight_apply]
  change _ = a • mfderiv nativeModel fiveModel (modelChange productCapR2) (productLine x t)
    (mfderiv nativeModel nativeModel productLiftR2 (p t) (0,-1))
  rw [← map_smul, ← map_smul]
  simp

theorem productAdmissibleR3 : AdmissibleInputR3 productTriadR2 productBoundaryR2 := by
  refine ⟨productAdmissibleR2, ?_⟩
  intro x hx
  have htime : productHeightR2 x ∈ Iic (1/8) ∪ Ici (7/8) := by
    apply closure_minimal (t := productHeightR2 ⁻¹' (Iic (1/8) ∪ Ici (7/8))) _ ?_ hx.1
    · exact preimage_mono (union_subset_union Iio_subset_Iic_self Ioi_subset_Ici_self)
    · exact ((isClosed_Iic.union isClosed_Ici).preimage productBoundaryR2.smooth.continuous)
  have hx01 : productHeightR2 x ∈ Icc (0 : ℝ) 1 := x.val.2.property
  have hbuild (T : ℝ) (h01 : MapsTo (fun t => productHeightR2 x - t)
      (uIcc 0 T) (Icc (0 : ℝ) 1))
      (hFace : productLine x T ∈ productTriadR2.lower ∪ productTriadR2.upper)
      (hNear : ∀ t ∈ uIcc 0 T, t ≠ 0 → productLine x t ∈ productBoundaryR2.N) :
      Nonempty (B2CProductCollarFiber productBoundaryR2 x) := by
    refine ⟨⟨T, productLine x, productLine_start x, hFace, ?_, productLine_integral x h01,
      fun t ht => productLine_height x (h01 ht)⟩⟩
    intro t ht
    refine ⟨?_, mem_univ _⟩
    rcases eq_or_ne t 0 with rfl | h
    · rw [productLine_start]
      exact hx.1
    · exact subset_closure (hNear t ht h)
  rcases htime with h | h
  · let T := productHeightR2 x
    have h01 : MapsTo (fun t => productHeightR2 x - t) (uIcc 0 T) (Icc (0 : ℝ) 1) := by
      rw [uIcc_of_le hx01.1]
      intro t ht
      exact ⟨sub_nonneg.mpr ht.2, (sub_le_self _ ht.1).trans hx01.2⟩
    refine hbuild T h01 ?_ ?_
    · left
      use x.val.1
      apply Subtype.ext
      change (x.val.1, (0 : unitInterval)) = (productLine x T).val
      congr 1
      apply Subtype.ext
      change (0 : ℝ) = productHeightR2 (productLine x T)
      rw [productLine_height x (h01 right_mem_uIcc)]
      exact (sub_self _).symm
    · intro t ht hne
      change productHeightR2 (productLine x t) ∈ Iio (1/8 : ℝ) ∪ Ioi (7/8)
      rw [productLine_height x (h01 ht)]
      left
      rw [uIcc_of_le hx01.1] at ht
      exact sub_lt_self _ (lt_of_le_of_ne ht.1 hne.symm) |>.trans_le h
  · let T := productHeightR2 x - 1
    have hT : T ≤ 0 := sub_nonpos.mpr hx01.2
    have h01 : MapsTo (fun t => productHeightR2 x - t) (uIcc 0 T) (Icc (0 : ℝ) 1) := by
      rw [uIcc_of_ge hT]
      intro t ht
      exact ⟨hx01.1.trans (by linarith [ht.2]), sub_le_comm.mp ht.1⟩
    refine hbuild T h01 ?_ ?_
    · right
      use (⟨x.val.1,by simp [productCapR2]⟩ : productCapR2)
      apply Subtype.ext
      change (x.val.1, (1 : unitInterval)) = (productLine x T).val
      congr 1
      apply Subtype.ext
      change (1 : ℝ) = productHeightR2 (productLine x T)
      rw [productLine_height x (h01 right_mem_uIcc)]
      dsimp [T]
      ring
    · intro t ht hne
      change productHeightR2 (productLine x t) ∈ Iio (1/8 : ℝ) ∪ Ioi (7/8)
      rw [productLine_height x (h01 ht)]
      right
      rw [uIcc_of_ge hT] at ht
      exact h.trans_lt (show productHeightR2 x < productHeightR2 x - t by linarith [lt_of_le_of_ne ht.2 hne])

theorem productNonvacuityR3 :
    ∃ D : BoundaryData productTriadR2, AdmissibleInputR3 productTriadR2 D ∧
      Nonempty (MorseState D) :=
  ⟨productBoundaryR2, productAdmissibleR3, productSeedExistsR2⟩

end Poincare4D.B2S
