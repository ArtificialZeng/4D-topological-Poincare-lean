import B7SectorPaste

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.B7SectorSplice

open FiniteBranchingPlumbingTower (LevelTree)
open GlobalSelfPlumbing (Ambient)
open SmoothStageLead SSRimCharts
open B7FullRim (shift collar_shift)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}
variable {P : Scale} {r η : ℝ}

private theorem fits_larger (C' : SeamCollar B' s') (C : SeamCollar B s)
    (F : Fits P C' C r η) : ∃ k, η < k ∧ Fits P C' C r k := by
  let L := min C'.ε (min (C.ε / P.lam) (min (r / P.lam) ((s.delta - r) / P.lam)))
  have h1 : η < C.ε / P.lam := (lt_div_iff₀ P.lam_pos).2 (by linarith [F.depth_lt])
  have h2 : η < r / P.lam := (lt_div_iff₀ P.lam_pos).2 (by linarith [F.radius_pos])
  have h3 : η < (s.delta - r) / P.lam := (lt_div_iff₀ P.lam_pos).2 (by linarith [F.radius_lt])
  obtain ⟨k,hk,hL⟩ := exists_between (show η < L from lt_min F.source_lt (lt_min h1 (lt_min h2 h3)))
  have hkl : k < C'.ε := hL.trans_le (min_le_left _ _)
  have hkm : k < min (C.ε / P.lam) (min (r / P.lam) ((s.delta - r) / P.lam)) :=
    hL.trans_le (min_le_right _ _)
  have hkn : k < min (r / P.lam) ((s.delta - r) / P.lam) := hkm.trans_le (min_le_right _ _)
  refine ⟨k,hk,⟨F.b_lt.trans hk,hkl,?_,?_,?_⟩⟩
  · have h := (lt_div_iff₀ P.lam_pos).1 (hkm.trans_le (min_le_left _ _))
    linarith
  · have h := (lt_div_iff₀ P.lam_pos).1 (hkn.trans_le (min_le_left _ _))
    linarith
  · have h := (lt_div_iff₀ P.lam_pos).1 (hkn.trans_le (min_le_right _ _))
    linarith

private def fundamentalBand (δ η : ℝ) : Set Ambient :=
  {q | ‖forwardNormal δ q‖ ≤ η} ∩
    ({q | q.1.im ≤ 0} ∪ {q | ‖q.2‖ ≤ δ}) ∩
    {q | q.1.re ∈ Icc 0 1}

private theorem closedBand (δ η : ℝ) : IsClosed (fundamentalBand δ η) :=
  ((isClosed_le ((forwardNormal_continuous δ).norm) continuous_const).inter
    ((isClosed_le (Complex.continuous_im.comp continuous_fst) continuous_const).union
      (isClosed_le continuous_snd.norm continuous_const))).inter
    (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_fst))

private theorem compactBand (δ η : ℝ) : IsCompact (fundamentalBand δ η) := by
  apply (isCompact_closedBall (0 : Ambient) (max (1 + η) (δ + η))).of_isClosed_subset (closedBand δ η)
  intro q hq
  have hr := Complex.abs_re_le_norm (B7RimGerm.radialDepth δ q)
  have hi := Complex.abs_im_le_norm (B7RimGerm.radialDepth δ q)
  rw [← forwardNormal_norm, rad_re] at hr
  rw [← forwardNormal_norm, rad_im] at hi
  have hrad := (abs_le.mp (hr.trans hq.1.1)).2
  have him := hi.trans hq.1.1
  have hph : |q.1.re| ≤ 1 := by rw [abs_of_nonneg hq.2.1]; exact hq.2.2
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor
  · exact ((Complex.norm_le_abs_re_add_abs_im q.1).trans (add_le_add hph him)).trans (le_max_left _ _)
  · exact (show ‖q.2‖ ≤ δ + η by linarith).trans (le_max_right _ _)

private theorem band_subset_tube (C' : SeamCollar B' s') {k : ℝ} (hη : η < C'.ε) (hk : η < k) :
    fundamentalBand s'.delta η ⊆ tube C' k := by
  intro q hq
  have hr := Complex.abs_re_le_norm (B7RimGerm.radialDepth s'.delta q)
  have hi := Complex.abs_im_le_norm (B7RimGerm.radialDepth s'.delta q)
  rw [← forwardNormal_norm, rad_re] at hr
  rw [← forwardNormal_norm, rad_im] at hi
  have hrad := (abs_le.mp (hr.trans hq.1.1)).2
  exact ⟨⟨(hi.trans hq.1.1).trans_lt hη,by linarith,hq.1.2⟩,hq.1.1.trans_lt hk⟩

private theorem domain_subset_band_image (C' : SeamCollar B' s') :
    domain C' η ⊆ C'.Γ '' fundamentalBand s'.delta η := by
  rintro _ ⟨q,hq,rfl⟩
  let j : ℤ := -⌊q.1.re⌋
  have hph : (shift j q).1.re = q.1.re - ⌊q.1.re⌋ := by simp [shift,j,sub_eq_add_neg]
  have hs := tube_shift C' j hq
  have hle : ‖forwardNormal s'.delta (shift j q)‖ ≤ η :=
    (show ‖forwardNormal s'.delta (shift j q)‖ < η from hs.2).le
  refine ⟨shift j q,⟨⟨hle,hs.1.2.2⟩,?_⟩,collar_shift C' hq.1 j⟩
  rw [Set.mem_ofPred_eq,hph]
  exact ⟨by linarith [Int.floor_le q.1.re],by linarith [Int.lt_floor_add_one q.1.re]⟩

/-- A compact carrier in a slightly larger band gives the inverse topology for
the entire open splice, with no choice of angular slit. -/
theorem spliceMap_embedding (C' : SeamCollar B' s') (C : SeamCollar B s) (F : Fits P C' C r η) :
    IsEmbedding (spliceMap C' C F) := by
  obtain ⟨k,hk,Fk⟩ := fits_larger C' C F
  let K := C'.Γ '' fundamentalBand s'.delta η
  have hTK := band_subset_tube C' F.source_lt hk
  have hKsub : K ⊆ domain C' k := Set.image_mono hTK
  have hK : IsCompact K := (compactBand s'.delta η).image_of_continuousOn
    ((gamma_continuousOn C').mono (fun z hz => (hTK hz).1))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → _ := fun x => spliceMap C' C Fk ⟨x.val,hKsub x.property⟩
  have hf : Continuous f := (spliceMap C' C Fk).continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hfinj : Function.Injective f := by
    intro x y h
    have hxy := spliceMap_injective C' C Fk h
    exact Subtype.ext (congrArg (fun z : domain C' k => z.val) hxy)
  have he : IsEmbedding f := (hf.isClosedEmbedding hfinj).isEmbedding
  let i : domain C' η → K := fun x => ⟨x.val,domain_subset_band_image C' x.property⟩
  have hi : IsEmbedding i :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
  have h : spliceMap C' C F = f ∘ i := by
    funext x
    obtain ⟨q,hq,hx⟩ := x.property
    have hqk : q ∈ tube C' k := ⟨hq.1,hq.2.trans hk⟩
    change formula C' C P r η x.val = formula C' C P r k x.val
    rw [← hx, formula_rep C' C F hq,formula_rep C' C Fk hqk]
  rw [h]
  exact he.comp hi

end Poincare4D.B7SectorSplice
