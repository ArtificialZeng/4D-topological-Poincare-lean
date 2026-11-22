import B7RimActual
import B7RimSectors
import SSLeafCarrier

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7RimGerm

open GlobalSelfPlumbing (Ambient normalRadius)
open InteriorHalfSpace (E4)
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead SSRimCharts
open SSLeafCrossing (crossingSrc_model)

variable {S Q : LevelTree} {n m : ℕ} {B' : StageBase S n} {B : StageBase Q m}
  {s' : SeamIndex S n} {s : SeamIndex Q m}

theorem roundedNormal_read (C' : SeamCollar B' s') (τ θ : ℝ) {q : Ambient}
    (hq : q ∈ rimSrc C' τ θ) :
    normal (rimChart C' τ θ (C'.Γ q)).val = SSLeafPow.pow23 (forwardNormal s'.delta q) := by
  rw [rimChart_apply_val C' τ θ hq]
  exact Complex.re_add_im _

/-- Full signed radius, phase and angle on the actual source attaching torus. -/
theorem targetModel_on_seam (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {q : Ambient} (hq : q ∈ rimSrc C' τ θ) (h : C'.Γ q ∈ sourceDomain C' C τ θ r c)
    (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ s'.delta) :
    targetModel C' C τ θ r c ⟨C'.Γ q,h⟩ =
      ((q.1.re : ℂ), polar (r - c * (s'.delta - ‖q.2‖) ^ (2/3 : ℝ)) (argNear θ q.2)) := by
  unfold targetModel forward targetRadius
  change ((↑((rimChart C' τ θ (C'.Γ q)).val 1) : ℂ) +
    (((Y c (normal (rimChart C' τ θ (C'.Γ q)).val)).im : ℝ) : ℂ) * Complex.I,
      polar (r + (Y c (normal (rimChart C' τ θ (C'.Γ q)).val)).re)
        ((rimChart C' τ θ (C'.Γ q)).val 3)) = _
  rw [roundedNormal_read C' τ θ hq, seam_targetNormal s'.delta c hσ hρ,
    rimChart_apply_val C' τ θ hq]
  simp [sub_eq_add_neg]

theorem targetModel_child_side (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {q : Ambient} (hq : q ∈ rimSrc C' τ θ) (h : C'.Γ q ∈ sourceDomain C' C τ θ r c)
    (hc : 0 < c) (hσ : 0 < q.1.im) :
    0 < (targetModel C' C τ θ r c ⟨C'.Γ q,h⟩).1.im := by
  change 0 < (forward r c (rimChart C' τ θ (C'.Γ q)).val).1.im
  rw [forward_depth, roundedNormal_read C' τ θ hq]
  exact child_target_depth C' hq.1.1 hc hσ

theorem targetModel_parent_side (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {q : Ambient} (hq : q ∈ rimSrc C' τ θ) (h : C'.Γ q ∈ sourceDomain C' C τ θ r c)
    (hc : 0 < c) (hp : q ∈ parentPiece s'.delta C'.ε) :
    (targetModel C' C τ θ r c ⟨C'.Γ q,h⟩).1.im < 0 := by
  change (forward r c (rimChart C' τ θ (C'.Γ q)).val).1.im < 0
  rw [forward_depth, roundedNormal_read C' τ θ hq]
  exact parent_target_depth C' hp hc

/-- The seam trace is a pointwise statement on both original marked tori. -/
theorem localMap_original_marks (C' : SeamCollar B' s') (C : SeamCollar B s) (τ θ r c : ℝ)
    {q : Ambient} (hq : q ∈ rimSrc C' τ θ) (h : C'.Γ q ∈ sourceDomain C' C τ θ r c)
    (hσ : q.1.im = 0) (hρ : ‖q.2‖ ≤ s'.delta) :
    ∃ (a : FiniteKinkPorts.OuterTorus s'.count) (b : FiniteKinkPorts.OuterTorus s.count),
      a.1 = (FiniteOuterCoordinates.circleCoordinate s'.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      b.1 = (FiniteOuterCoordinates.circleCoordinate s.count).symm
        ((q.1.re : ℝ) : DifferentialGeometry.Topology.loopCircle) ∧
      (a.2 : ℂ) = (normalRadius / s'.delta) • q.2 ∧
      (b.2 : ℂ) = (normalRadius / s.delta) •
        polar (r - c * (s'.delta - ‖q.2‖) ^ (2/3 : ℝ)) (argNear θ q.2) ∧
      C'.Γ q = s'.childMark a ∧ C'.Γ q = s'.parentMark a ∧
      localMap C' C τ θ r c ⟨C'.Γ q,h⟩ = s.childMark b ∧
      localMap C' C τ θ r c ⟨C'.Γ q,h⟩ = s.parentMark b := by
  let p := targetModel C' C τ θ r c ⟨C'.Γ q,h⟩
  have hp := targetModel_mem C' C τ θ r c ⟨C'.Γ q,h⟩
  have hread : p = ((q.1.re : ℂ),
      polar (r - c * (s'.delta - ‖q.2‖) ^ (2/3 : ℝ)) (argNear θ q.2)) :=
    targetModel_on_seam C' C τ θ r c hq h hσ hρ
  have hdep : p.1.im = 0 := by rw [hread]; rfl
  obtain ⟨a, haPhase, haNormal, ha⟩ := C'.seam q hq.1.1 hσ hρ
  obtain ⟨b, hbPhase, hbNormal, hb⟩ := C.seam p (crossingSrc_model C τ hp).1 hdep hp.2.1.le
  have hPhase : p.1.re = q.1.re := by rw [hread]; rfl
  rw [hPhase] at hbPhase
  rw [hread] at hbNormal
  exact ⟨a,b,haPhase,hbPhase,haNormal,hbNormal,ha,
    ha.trans (SSLeafCarrier.childMark_eq_parentMark S n s' a),hb,
    hb.trans (SSLeafCarrier.childMark_eq_parentMark Q m s b)⟩

end Poincare4D.B7RimGerm
