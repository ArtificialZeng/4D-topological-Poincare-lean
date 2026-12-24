import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03H_ClosedPositiveBranchEnvelope4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
After construction of the positive branch bodies, top-cap clearance from
foreign bodies can be checked on the cores alone. The framed boundaries
are already in the respective disjoint bodies. Thin the actual children
inside their original full framings without changing the stages, the
extended core maps or any of their filled pairings.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CoreThin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {L : Set M} {b : FramedDiskBoundary M L}

/-- A foreign obstacle avoided by a cap's core and literal full
attaching region can be removed by normal thinning. Both the full and
open carriers shrink, and the extended core and double points are
preserved exactly. -/
theorem cdxSolUltra_topCap_thin_clear_closed
    (C : SmoothCap4D b) {Z : Set M} (hZ : IsClosed Z)
    (hC : Disjoint (Set.range C.disc.core) Z)
    (hB : Disjoint (Set.range b.map) Z) :
    ∃ D : SmoothCap4D b,
      Disjoint (Set.range D.disc.framing) Z ∧
      Set.range D.disc.framing ⊆ Set.range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      D.disc.core = C.disc.core ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      D.disc.doublePoints = C.disc.doublePoints := by
  have hC' : Disjoint (C.disc.core '' (Set.univ : Set ClosedD2)) Z := by
    simpa only [Set.image_univ] using hC
  obtain ⟨a, ρ, ha, ha1, hρ, hρ1, hthin⟩ :=
    s2b_exists_thinNormal_disj_closed C isClosed_univ hZ hC' hB
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  let D := C.thinNormal hρ hρ1 ha0 ha1
  have hdisj := hthin hρ hρ1 ha0 ha1 le_rfl le_rfl
  have hdisj' : Disjoint (Set.range D.disc.framing) Z := by
    apply hdisj.mono_left
    rintro _ ⟨p, rfl⟩
    exact ⟨p, Set.mem_univ _, rfl⟩
  exact ⟨D, hdisj', C.thinNormal_range_subset hρ hρ1 ha0 ha1,
    C.thinNormal_open_subset hρ hρ1 ha0 ha1,
    ContinuousMap.ext (C.thinNormal_core_eq hρ hρ1 ha0 ha1),
    cdxUltra25_thinNormal_coreMap C hρ hρ1 ha0 ha1,
    C.thinNormal_doublePoints_eq_v5 hρ hρ1 ha0 ha1⟩

end CoreThin

section HalfBranchThin

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Thin the top caps of an actual half-branch off a foreign closed
obstacle, keeping the whole stage fixed. Since the branch remains
inside its old body/open-cap envelope, all its individual diameter and
obstacle avoidance certificates remain valid. -/
theorem cdxSolUltra_halfBranch_thin_topCaps_clear
    (x : I) (B : CdxSolUltraHalfBranch (sep := sep) x)
    {Z : Set M} (hZ : IsClosed Z)
    (hBody : Disjoint B.1.bodyCarrier Z)
    (hCoreA : ∀ j, Disjoint (Set.range (B.1.childA j).disc.core) Z)
    (hCoreB : ∀ j, Disjoint (Set.range (B.1.childB j).disc.core) Z) :
    ∃ D : CdxSolUltraHalfBranch (sep := sep) x,
      D.1.stage = B.1.stage ∧
      D.1.bodyCarrier = B.1.bodyCarrier ∧
      D.1.openCapsCarrier ⊆ B.1.openCapsCarrier ∧
      Disjoint D.1.openCapsCarrier Z := by
  classical
  have hRimA (j : Fin B.1.stage.toThickened.genus) :
      Disjoint (Set.range (B.1.stage.toThickened.basisA j).map) Z := by
    apply hBody.mono_left
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact B.1.stage.toThickened.basisA_subset j
  have hRimB (j : Fin B.1.stage.toThickened.genus) :
      Disjoint (Set.range (B.1.stage.toThickened.basisB j).map) Z := by
    apply hBody.mono_left
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq]
    exact B.1.stage.toThickened.basisB_subset j
  choose A hA_clear hA_sub hA_open hA_core hA_ext hA_dp using
    fun j => cdxSolUltra_topCap_thin_clear_closed (B.1.childA j) hZ (hCoreA j) (hRimA j)
  choose C hC_clear hC_sub hC_open hC_core hC_ext hC_dp using
    fun j => cdxSolUltra_topCap_thin_clear_closed (B.1.childB j) hZ (hCoreB j) (hRimB j)
  let D : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1 :=
    { stage := B.1.stage
      childA := A
      childB := C
      childA_inter_stage := B.1.childA_inter_stage
      childB_inter_stage := B.1.childB_inter_stage
      child_body_pw := B.1.child_body_pw
      child_openCaps_disj_body := fun j => by
        rcases j with j | j
        · exact (B.1.child_openCaps_disj_body (Sum.inl j)).mono_left (hA_open j)
        · exact (B.1.child_openCaps_disj_body (Sum.inr j)).mono_left (hC_open j) }
  have hD_body : D.bodyCarrier = B.1.bodyCarrier := by
    rw [SwarmV5.swarmGuide_height1_bodyCarrier_eq, SwarmV5.swarmGuide_height1_bodyCarrier_eq]
  have hD_open : D.openCapsCarrier ⊆ B.1.openCapsCarrier := by
    rintro y (hy | hy)
    · obtain ⟨j, hy⟩ := Set.mem_iUnion.mp hy
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, hA_open j hy⟩)
    · obtain ⟨j, hy⟩ := Set.mem_iUnion.mp hy
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, hC_open j hy⟩)
  have hD_BO : D.bodyCarrier ∪ D.openCapsCarrier ⊆ B.1.bodyCarrier ∪ B.1.openCapsCarrier :=
    union_subset_union hD_body.subset hD_open
  have hD_clear : Disjoint D.openCapsCarrier Z := by
    rw [Set.disjoint_left]
    rintro y (hy | hy) hY
    · obtain ⟨j, p, _, rfl⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hA_clear j) ⟨p, rfl⟩ hY
    · obtain ⟨j, p, _, rfl⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hC_clear j) ⟨p, rfl⟩ hY
  rcases B.2 with ⟨hSeam, hVB, hFinA, hFinB, hGoodA, hGoodB, hBodySm, hFullSm,
    hForeign, hLC, hCapSt, hOwnCol, hForCol, hExact, hCresc⟩
  refine ⟨⟨D, ?_, hVB, ?_, ?_, ?_, ?_, hBodySm.mono hD_body.subset,
    hFullSm.mono hD_BO, (fun l hl => (hForeign l hl).mono_left hD_body.subset),
    hLC.mono_left hD_BO, (fun l => (hCapSt l).mono_left hD_open),
    hOwnCol.mono_left hD_BO, (fun l hl => (hForCol l hl).mono_left hD_BO),
    (fun m => (hExact m).mono_left hD_body.subset),
    (fun m => (hCresc m).mono_left hD_body.subset)⟩, rfl, hD_body, hD_open, hD_clear⟩
  · rw [hD_body]
    exact hSeam
  · intro j
    exact (hA_dp j).symm ▸ hFinA j
  · intro j
    exact (hC_dp j).symm ▸ hFinB j
  · intro j
    exact cdxUltra25_topCapGood_of_core_eq _ _ (hA_sub j) (hA_core j) (hA_ext j) (hGoodA j)
  · intro j
    exact cdxUltra25_topCapGood_of_core_eq _ _ (hC_sub j) (hC_core j) (hC_ext j) (hGoodB j)

end HalfBranchThin

#print axioms cdxSolUltra_topCap_thin_clear_closed
#print axioms cdxSolUltra_halfBranch_thin_topCaps_clear
end Poincare4DModern.Core
