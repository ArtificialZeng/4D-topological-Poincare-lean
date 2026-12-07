import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16I_RadialEntryNormalize4D

/-! A matched regular longitude entrance admits an injective standardized
entry annulus, preserving its exact framing and all its clearance. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdx25p1_standardEntryAnnulus : Set Euc4 :=
  {z | 29/32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}

private lemma cdx25p1_att_sub_entry : s2bAttachingCompact ⊆ cdx25p1_standardEntryAnnulus := by
  intro z hz
  exact ⟨by rw [hz.1]; norm_num,hz.1.le,hz.2⟩

private lemma cdx25p1_handle_entry_mem (p : StandardHandle)
    (hp : 29/32 ≤ ‖(p.1 : Euc 2)‖) : handleToEuc4 p ∈ cdx25p1_standardEntryAnnulus := by
  change 29/32 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1‖ ∧
    ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).2‖ ≤ 1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨hp,mem_closedBall_zero_iff.mp p.1.2,mem_closedBall_zero_iff.mp p.2.2⟩

private lemma cdx25p1_att_handle_mem (q : attachingRegion) : handleToEuc4 q.1 ∈ s2bAttachingCompact := by
  change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ = 1 ∧
    ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).2‖ ≤ 1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨mem_sphere_zero_iff_norm.mp q.2,mem_closedBall_zero_iff.mp q.1.2.2⟩

/-- Injectivity of the entire regular entrance on an open neighborhood
of the full closed attachment. The only global injectivity hypothesis
needed here is the original embedded framed boundary. -/
theorem cdx25p1_matched_entry_inj_neighborhood
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K₀ K₁ : Set M} {b₀ : FramedDiskBoundary M K₀} {C : SmoothCap4D b₀}
    (bA : FramedDiskBoundary M K₁)
    (F : Euc4 → Euc4) (U : Set Euc4) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hKU : cdx25p1_standardEntryAnnulus ⊆ U)
    (hBij : ∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z))
    (hBdy : ∀ q : attachingRegion, C.disc.extMap (F (handleToEuc4 q.1)) = bA.map q) :
    ∃ W : Set Euc4, IsOpen W ∧ s2bAttachingCompact ⊆ W ∧ Set.InjOn F W := by
  let V := U ∩ (fderiv ℝ F) ⁻¹' {L : Euc4 →L[ℝ] Euc4 | Function.Bijective L}
  have hV : IsOpen V := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
    hU isOpen_bijective_clm_euc4
  have hKV : s2bAttachingCompact ⊆ V := fun z hz => ⟨hKU (cdx25p1_att_sub_entry hz),hBij z (cdx25p1_att_sub_entry hz)⟩
  have hInj : Set.InjOn F s2bAttachingCompact := by
    intro u hu v hv heq
    let p : attachingRegion := ⟨(⟨euc4FstCLM u,mem_closedBall_zero_iff.mpr hu.1.le⟩,
      ⟨euc4SndCLM u,mem_closedBall_zero_iff.mpr hu.2⟩),mem_sphere_zero_iff_norm.mpr hu.1⟩
    let q : attachingRegion := ⟨(⟨euc4FstCLM v,mem_closedBall_zero_iff.mpr hv.1.le⟩,
      ⟨euc4SndCLM v,mem_closedBall_zero_iff.mpr hv.2⟩),mem_sphere_zero_iff_norm.mpr hv.1⟩
    have hp : handleToEuc4 p.1 = u := euc2ProdToEuc4_euc4ToEuc2Prod u
    have hq : handleToEuc4 q.1 = v := euc2ProdToEuc4_euc4ToEuc2Prod v
    have h := bA.isEmbedding.injective ((hBdy p).symm.trans
      ((congrArg C.disc.extMap (show F (handleToEuc4 p.1) = F (handleToEuc4 q.1) by rw [hp,hq,heq])).trans (hBdy q)))
    exact hp.symm.trans ((congrArg (fun a : attachingRegion => handleToEuc4 a.1) h).trans hq)
  obtain ⟨d,hd,_,hWinj⟩ := exists_thickening_injOn_of_compact_injOn_immersion (M := Euc4)
    hV s2bAttachingCompact_isCompact hKV
    ((hF.mono inter_subset_left).contMDiffOn)
    (fun z hz => by simpa [chartAt] using hz.2) hInj
  exact ⟨Metric.thickening d s2bAttachingCompact,Metric.isOpen_thickening,
    Metric.self_subset_thickening hd _,hWinj⟩

/-- Reparametrize a body-clear matched regular entrance to the fixed
standard annulus, now injective on the entire annulus. The clearance
is against any prescribed obstacle Z, so it applies to the global body
union without changing the literal ChildA statement. -/
theorem cdx25p1_normalized_matched_entry
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K₀ K₁ : Set M} {b₀ : FramedDiskBoundary M K₀} {C : SmoothCap4D b₀}
    (bA : FramedDiskBoundary M K₁)
    (F : Euc4 → Euc4) (U : Set Euc4) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hKU : cdx25p1_standardEntryAnnulus ⊆ U)
    (hBij : ∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F z))
    (hBdy : ∀ q : attachingRegion, C.disc.extMap (F (handleToEuc4 q.1)) = bA.map q)
    {r_lo a : ℝ}
    (hBounds : ∀ z ∈ cdx25p1_standardEntryAnnulus,
      r_lo < ‖euc4FstCLM (F z)‖ ∧ ‖euc4FstCLM (F z)‖ < 1 ∧
      ‖euc4SndCLM (F z)‖ ≤ 3/4 ∧ (euc4SndCLM (F z)) 1 < 0)
    (ha : 29/32 ≤ a) (ha1 : a < 1)
    (Z : Set M)
    (hClear : ∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      C.disc.extMap (F (handleToEuc4 p)) ∉ Z) :
    ∃ F' : Euc4 → Euc4,
      (∃ U' : Set Euc4, IsOpen U' ∧ cdx25p1_standardEntryAnnulus ⊆ U' ∧ ContDiffOn ℝ ∞ F' U') ∧
      (∀ z ∈ cdx25p1_standardEntryAnnulus, Function.Bijective (fderiv ℝ F' z)) ∧
      Set.InjOn F' cdx25p1_standardEntryAnnulus ∧
      (∀ z ∈ cdx25p1_standardEntryAnnulus,
        r_lo < ‖euc4FstCLM (F' z)‖ ∧ ‖euc4FstCLM (F' z)‖ < 1 ∧
        ‖euc4SndCLM (F' z)‖ ≤ 3/4 ∧ (euc4SndCLM (F' z)) 1 < 0) ∧
      (∀ q : attachingRegion, C.disc.extMap (F' (handleToEuc4 q.1)) = bA.map q) ∧
      (∀ p : StandardHandle, 29/32 ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        C.disc.extMap (F' (handleToEuc4 p)) ∉ Z) := by
  obtain ⟨W,hW,hKW,hInj⟩ := cdx25p1_matched_entry_inj_neighborhood bA F U hU hF hKU hBij hBdy
  obtain ⟨d,hd,hd1,hD⟩ := cdx25p1_entry_near_boundary_clear_closed (id : Euc4 → Euc4)
    Set.univ isOpen_univ continuous_id.continuousOn (subset_univ _) hW.isClosed_compl
    (fun q h => h (hKW (cdx25p1_att_handle_mem q)))
  obtain ⟨R,⟨UR,hUR,hKUR,hRcd⟩,hRbij,hRb,hRatt,hRinj⟩ :=
    cdx25p1_radialEntry_normalize (a:=max a d) (ha.trans (le_max_left _ _)) (max_lt ha1 hd1)
  have hRK : Set.MapsTo R cdx25p1_standardEntryAnnulus cdx25p1_standardEntryAnnulus := by
    intro z hz
    obtain ⟨hr,h1,_,hw⟩ := hRb z hz
    exact ⟨ha.trans ((le_max_left _ _).trans hr),h1,hw ▸ hz.2.2⟩
  have hRW : Set.MapsTo R cdx25p1_standardEntryAnnulus W := by
    intro z hz
    have hRz := hRK hz
    let p : StandardHandle := (⟨euc4FstCLM (R z),mem_closedBall_zero_iff.mpr hRz.2.1⟩,
      ⟨euc4SndCLM (R z),mem_closedBall_zero_iff.mpr hRz.2.2⟩)
    have hp : handleToEuc4 p = R z := euc2ProdToEuc4_euc4ToEuc2Prod _
    have h := hD p ((le_max_right _ _).trans (hRb z hz).1)
    rw [hp] at h
    exact not_not.mp h
  let U' := UR ∩ R ⁻¹' U
  have hU' : IsOpen U' := hRcd.continuousOn.isOpen_inter_preimage hUR hU
  have hKU' : cdx25p1_standardEntryAnnulus ⊆ U' := fun z hz => ⟨hKUR hz,hKU (hRK hz)⟩
  refine ⟨F ∘ R,⟨U',hU',hKU',hF.comp (hRcd.mono inter_subset_left) (fun z hz => hz.2)⟩,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hFd : DifferentiableAt ℝ F (R z) :=
      (hF.contDiffAt (hU.mem_nhds (hKU (hRK hz)))).differentiableAt (by simp)
    have hRd : DifferentiableAt ℝ R z :=
      (hRcd.contDiffAt (hUR.mem_nhds (hKUR hz))).differentiableAt (by simp)
    rw [fderiv_comp z hFd hRd]
    exact (hBij _ (hRK hz)).comp (hRbij z hz)
  · intro z hz w hw heq
    exact hRinj hz hw (hInj (hRW hz) (hRW hw) heq)
  · exact fun z hz => hBounds _ (hRK hz)
  · intro q
    change C.disc.extMap (F (R (handleToEuc4 q.1))) = _
    rw [hRatt _ (cdx25p1_att_handle_mem q)]
    exact hBdy q
  · intro p hp hp1
    let z := handleToEuc4 p
    have hz : z ∈ cdx25p1_standardEntryAnnulus := cdx25p1_handle_entry_mem p hp
    have hnorm : ‖euc4FstCLM z‖ = ‖(p.1 : Euc 2)‖ := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1,p.2.1))).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hRz := hRK hz
    let q : StandardHandle := (⟨euc4FstCLM (R z),mem_closedBall_zero_iff.mpr hRz.2.1⟩,
      ⟨euc4SndCLM (R z),mem_closedBall_zero_iff.mpr hRz.2.2⟩)
    have hq : handleToEuc4 q = R z := euc2ProdToEuc4_euc4ToEuc2Prod _
    have h := hClear q ((le_max_left _ _).trans (hRb z hz).1)
      ((hRb z hz).2.2.1 (hnorm.trans_lt hp1))
    rw [hq] at h
    exact h

#print axioms cdx25p1_matched_entry_inj_neighborhood
#print axioms cdx25p1_normalized_matched_entry
end Poincare4DModern.Core
