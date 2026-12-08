import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

/-! The exact deletion and retained-pole transport are realized at the
actual distinct transverse copies, simultaneously assigned to the
selected crossing index family. The individual resulting caps are not
asserted to form a compatible global surgery family. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Every selected crossing receives a distinct smooth lifted transverse
torus at the partner's actual base. For every distinct-label crossing,
including the B/B type, the marked moving-cap point can be placed on the
very donor's chord pole while deleting that exact intersection and
preserving all other generic cap-core intersections and frozen main
exact-dual clearance. No replacement of the selected family or donor
is needed. -/
theorem cdxUltra25B_actual_distinct_hits_to_assigned_donor_poles
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : P1AStage4Stage1Clear ε Z S1)
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (α ρ : S2BPuncIdx Sel → ℝ)
      (ha : ∀ p, |α p| ≤ 1/16) (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
        false (α p) (ρ p) (ha p) (hw p) (hw' p)),
      (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p/8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p k, Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      ∀ p, let y := (Sel.partner p.1 p.2).1
        let e := (T p).torusMap (torusChordMap 0)
        ∃ (z : ClosedD2),
          ‖z.1‖ < Qv.Q.bandStart y.1 ∧
          (Qv.Q.S.whitney y.1).core z = e ∧
          (∀ j, (S1.δ y.1).1 j < ‖z.1 - (S1.C y.1).u j‖) ∧
          e ∈ S1.B.swarmRetainedBase S1.ρ y.1 ∧
          IsManifoldTransverseAt 4
            (fun q : Euc2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney y.1)) 0 z.1 ∧
          (p.1 ≠ y → ∃ C' : SmoothCap4D (s2bParBdry p.1),
            C'.disc.core p.2.1 = e ∧
            (∀ q : attachingRegion, C'.disc.framing q.1 = (G.C p.1).disc.framing q.1) ∧
            Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
              (Set.range (G.C p.1).disc.core ∩ Set.range (G.C y).disc.core) \
                {(G.C p.1).disc.core p.2.1} ∧
            (∀ w : I, w ≠ p.1 → w ≠ y →
              Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
                Set.range (G.C p.1).disc.core ∩ Set.range (G.C w).disc.core) ∧
            ∀ k, Disjoint (Set.range C'.disc.core)
              (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) := by
  obtain ⟨α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hHits,_,hDual,_⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hDual,?_⟩
  intro p y e
  obtain ⟨z,hBand,hz,hr,hret,htr⟩ := hHits p
  refine ⟨z,hBand,hz,hr,hret,htr,?_⟩
  intro hxy
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney y.1).core z ≠ Qv.Q.q y.1 := by
    intro he
    apply disjoint_left.mp (hDual p y.1) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv y.1 (sep.M_B1 y.1) (sep.validMB1.hCollar y.1)
      (cdxAstra25_private_point_mem_exact Qv y.1)
  have hh := cdxUltra25B_transfer_actual_distinct_hit_to_retained_point Sel p.1 p.2 hxy z
    (fun i => (hr i).le) hoff
  change ∃ C' : SmoothCap4D (s2bParBdry p.1), C'.disc.core p.2.1 = (Qv.Q.S.whitney y.1).core z ∧ _ at hh
  rw [hz] at hh
  exact hh

#print axioms cdxUltra25B_actual_distinct_hits_to_assigned_donor_poles
end Poincare4DModern.Core
