import ActualWhiteheadLiftDetector

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open BingShrinking.Whitehead

private theorem compact_spanEdge : IsCompact spanEdge := by
  have hc : Continuous capsuleGauge := by
    unfold capsuleGauge capsuleExcess
    fun_prop
  have he : spanEdge = {p | capsuleGauge p = 1} := by
    ext p
    exact (capsuleGauge_eq_one_iff p).symm
  rw [he]
  exact isCompact_spanDomain.of_isClosed_subset (isClosed_eq hc continuous_const)
    (fun p hp => (capsuleGauge_le_one_iff p).mp (show capsuleGauge p = 1 from hp).le)

private theorem tubeChart_zero_source (u : Real.Angle) : (u,(0 : ℂ)) ∈ tubeChart.source :=
  mem_tubeChart_source (by norm_num [wtR])

/-- Read the original signed prototype's angle from a point on the actual capsule edge. -/
def capsuleEdgeRead (p : spanEdge) : Real.Angle := (tubeChart.symm (spanMap p.val)).1

theorem capsuleEdgeRead_formula (p : spanEdge) :
    tubeChart (capsuleEdgeRead p,0) = spanMap p.val := by
  obtain ⟨u,hu⟩ := exists_tubeChart_zero_eq p.property
  unfold capsuleEdgeRead
  rw [← hu,tubeChart.left_inv (tubeChart_zero_source u)]

private theorem continuous_capsuleEdgeRead : Continuous capsuleEdgeRead := by
  apply continuous_fst.comp
  apply continuousOn_univ.mp
  refine tubeChart.symm.continuousOn.comp (continuous_spanMap.comp continuous_subtype_val).continuousOn ?_
  intro p _
  obtain ⟨u,hu⟩ := exists_tubeChart_zero_eq p.property
  change spanMap p.val ∈ tubeChart.target
  rw [← hu]
  exact tubeChart.map_source (tubeChart_zero_source u)

private theorem bijective_capsuleEdgeRead : Function.Bijective capsuleEdgeRead := by
  constructor
  · intro p q h
    apply Subtype.ext
    apply injOn_spanEdge p.property q.property
    rw [← capsuleEdgeRead_formula p,← capsuleEdgeRead_formula q,h]
  · intro u
    obtain ⟨p,hp,he⟩ := tubeChart_zero_mem_image u
    refine ⟨⟨p,hp⟩,?_⟩
    unfold capsuleEdgeRead
    rw [he,tubeChart.left_inv (tubeChart_zero_source u)]

def capsuleEdgeCoordinates : spanEdge ≃ₜ Real.Angle := by
  let : CompactSpace spanEdge := isCompact_iff_compactSpace.mp compact_spanEdge
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_capsuleEdgeRead)
    continuous_capsuleEdgeRead

theorem capsuleEdgeCoordinates_apply (p : spanEdge) : capsuleEdgeCoordinates p = capsuleEdgeRead p := rfl

def adjacentCore (u : Real.Angle) : ℝ × ℂ :=
  shiftPeriod (liftedSpan (capsuleEdgeCoordinates.symm u).val)

theorem continuous_adjacentCore : Continuous adjacentCore := by
  have hshift : Continuous shiftPeriod := (continuous_fst.add continuous_const).prodMk continuous_snd
  exact hshift.comp (continuous_liftedSpan.comp
    (continuous_subtype_val.comp capsuleEdgeCoordinates.symm.continuous))

theorem injective_adjacentCore : Function.Injective adjacentCore := by
  intro u v he
  apply capsuleEdgeCoordinates.symm.injective
  apply Subtype.ext
  apply injective_liftedSpan
  apply Prod.ext
  · have h := congrArg (fun x : ℝ × ℂ => x.1) he
    change (capsuleEdgeCoordinates.symm u).val.1 + 2 * π =
      (capsuleEdgeCoordinates.symm v).val.1 + 2 * π at h
    exact add_right_cancel h
  · have h := congrArg (fun x : ℝ × ℂ => x.2) he
    exact h

theorem projectLift_adjacentCore (u : Real.Angle) :
    projectLift (adjacentCore u) = tubeChart (u,0) := by
  rw [adjacentCore,projectLift_shiftPeriod,projectLift_liftedSpan,
    ← capsuleEdgeRead_formula,← capsuleEdgeCoordinates_apply,Homeomorph.apply_symm_apply]

theorem adjacentCore_range :
    range adjacentCore = shiftPeriod '' (liftedSpan '' spanEdge) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,⟨_,(capsuleEdgeCoordinates.symm u).property,rfl⟩,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    refine ⟨capsuleEdgeCoordinates ⟨p,hp⟩,?_⟩
    rw [adjacentCore,Homeomorph.symm_apply_apply]

theorem adjacentCore_hook {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    adjacentCore (σ : Real.Angle) = shiftedLeftHook (Real.sin (φB σ)) := by
  let t := Real.sin (φB σ)
  let p := (spanA - spanCap t,t)
  have hp : p ∈ spanEdge := by
    have hc := spanCap_nonneg t
    have hπ := pi_gt'
    refine mem_spanEdge.mpr ⟨mem_spanDomain.mpr ⟨abs_sin_le_one _,le_rfl,?_⟩,?_⟩
    · change spanA - spanCap t ≤ spanB + spanCap t
      unfold spanA spanB
      linarith
    · intro h
      exact (lt_irrefl _) (mem_spanInner.mp h).2.1
  have hread : capsuleEdgeCoordinates ⟨p,hp⟩ = (σ : Real.Angle) := by
    change (tubeChart.symm (spanMap p)).1 = (σ : Real.Angle)
    rw [← tubeChart_zero_hookB h1 h2,tubeChart.left_inv (tubeChart_zero_source _)]
  simp only [adjacentCore,← hread,Homeomorph.symm_apply_apply,shiftedLeftHook,p,t]

theorem adjacentCore_clasp :
    adjacentCore (cB : Real.Angle) = claspLiftPoint := by
  have hL : sW3 ≤ cB := by unfold cB; linarith [LH_pos]
  have hR : cB ≤ sW4 + 2 * π := by
    rw [sW4_eq]
    unfold cB
    linarith [LH_pos]
  rw [adjacentCore_hook hL hR]
  simp only [φB,sub_self,mul_zero,Real.sin_zero,shiftedLeftHook_zero]

/-- The adjacent core is disjoint from the exact old lifted core. -/
theorem adjacentCore_avoids_edge (u : Real.Angle) :
    adjacentCore u ∉ liftedSpan '' spanEdge := by
  rintro ⟨p,hp,hpEq⟩
  have hD : adjacentCore u ∈ liftedSpan '' spanDomain :=
    ⟨p,(mem_spanEdge.mp hp).1,hpEq⟩
  have hN : adjacentCore u ∈ shiftPeriod '' (liftedSpan '' spanEdge) := by
    rw [← adjacentCore_range]
    exact mem_range_self u
  have hc : adjacentCore u = claspLiftPoint := by
    have h : adjacentCore u ∈ (liftedSpan '' spanDomain) ∩ (shiftPeriod '' (liftedSpan '' spanEdge)) := ⟨hD,hN⟩
    rwa [liftedSpan_inter_nextEdge,mem_singleton_iff] at h
  let q : ℝ × ℝ := (-(1 / 8) + 2 * π,0)
  have hq : liftedSpan q = claspLiftPoint := by
    apply Prod.ext
    · change -(1 / 8) + 2 * π = 2 * π - 1 / 8
      ring
    · simp [liftedSpan,q,claspLiftPoint]
  have hpq : p = q := injective_liftedSpan (hpEq.trans (hc.trans hq.symm))
  exact (mem_spanEdge.mp hp).2 (hpq.symm ▸ clasp_lower_end.2)

end Poincare4D.ActualDesignDatum
