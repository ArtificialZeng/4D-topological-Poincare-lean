import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChosenSeparator4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuidingDonorChart4D
import Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

/-! Move a whole germ at a selected crossing to its retained transverse donor.
The ambient transport has the exact Whitney diameter on the chosen separator. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private exact_route from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuidingDonorChart4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Choose the separated caps and allocate a transverse donor for each physical hit.
The ambient motion takes a positive-radius neighborhood of the hit off every original
generic core. Each motion fixes its complement and the obstacles listed below. -/
theorem cdxAstra25_choose_separator_transport_to_transverse_poles
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z : Set M} (hCar : outCaps.toF3S2.clean.carrierUnion ⊆ Z)
    (hCr : extra05E_crescentUnion Qv ⊆ Z) (hClear : P1AStage4Stage1Clear ε Z S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D)
    (hMB_clear : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (E2.M_1 (k, true)).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D))
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      (∀ k, sep.M_A1 k = E2.M_1 (k,false) ∧ sep.M_B1 k = E2.M_1 (k,true)) ∧
      sep.Z_fill_sep = E2.Z_fill_sep ∧
      ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) (Sel : Extra05EPunctureSelection G)
        (α ρ : S2BPuncIdx Sel → ℝ) (ha : ∀ p, |α p| ≤ 1/16)
        (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
        (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
          false (α p) (ρ p) (ha p) (hw p) (hw' p)),
        (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p/8) ∧
        Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
        LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
        ∀ p, let y := (Sel.partner p.1 p.2).1
          let e := (T p).torusMap (torusChordMap 0)
          let a := (G.C p.1).disc.core p.2.1
          let O := stage3WhitneyObstacle P Qv.Q.S.F' ∪
            ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
          ∃ (z : ClosedD2) (Φ : SmoothDiffeo4D M) (U : Set M) (s : ℝ),
            (Qv.Q.S.whitney y.1).core z = e ∧
            (∀ j, (S1.δ y.1).1 j < ‖z.1 - (S1.C y.1).u j‖) ∧
            IsManifoldTransverseAt 4
              (fun q : Euc 2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
              (discCoreMap4D (Qv.Q.S.whitney y.1)) 0 z.1 ∧
            IsOpen U ∧ Disjoint U (O ∪ cdxAstra25_thirdCores G Sel p) ∧
            HasControlDiameter r (extra05_r1WhitRadius η_fill) U ∧
            (∀ t ∉ U, Φ t = t) ∧ Φ a = e ∧ 0 < s ∧
            ball a s ⊆ U ∧ Disjoint (Φ '' ball a s) (⋃ x, Set.range (G.C x).disc.core) := by
  classical
  obtain ⟨sep,hbase,hfill,_,G,⟨Sel⟩,hdiam⟩ :=
    cdxAstra25_choose_stepF_separator_with_control Qv hLift hFull outCaps S1
      (extra05E_stage1Clear_mono_Z hCar hClear) C0 B hKpar_cl D E2 hMB_clear
  obtain ⟨wB,_,hcl,hdisj⟩ := s2b_exists_bB_thin_rho Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hClear
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨Plan⟩ := s2b_exists_globalShellPlan Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    hFull hCr outCaps S1 hClear sep G Sel V hcl hdisj
  obtain ⟨α,ρ,ha,hw,hw',T,hnum,hpair,hlf,hHits,_,hDual,hOld⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨sep,hbase,hfill,G,Sel,α,ρ,ha,hw,hw',T,hnum,hpair,hlf,?_⟩
  intro p y e a O
  obtain ⟨z,_,hz,hr,hret,htr⟩ := hHits p
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc 2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney y.1).core z ≠ Qv.Q.q y.1 := by
    intro he
    apply disjoint_left.mp (hDual p y.1) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv y.1 (sep.M_B1 y.1) (sep.validMB1.hCollar y.1)
      (cdxAstra25_private_point_mem_exact Qv y.1)
  have hpath := exact_route Plan p z (fun j => (hr j).le) hoff
  change ∃ γ : Path a ((Qv.Q.S.whitney y.1).core z), _ at hpath
  change (Qv.Q.S.whitney y.1).core z = e at hz
  rw [hz] at hpath
  obtain ⟨γ,hγ,d,hd,hdO⟩ := hpath
  obtain ⟨b,hb,hbD⟩ := hdiam y
  let R := Metric.thickening (min b d) (Set.range γ)
  have hRD := hbD.mono ((Metric.thickening_mono (min_le_left b d) _).trans
    (Metric.thickening_subset_of_subset _ hγ))
  have hRO : Disjoint R O := hdO.mono_left (Metric.thickening_mono (min_le_right b d) _)
  let allC := ⋃ x, Set.range (G.C x).disc.core
  have hFin := G.lf.subset fun x => (G.C x).disc.range_core_subset
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hClosed : IsClosed allC := hFin.isClosed_iUnion fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
  have hE : e ∉ allC := fun h => by
    obtain ⟨x,hx⟩ := mem_iUnion.mp h
    exact cdxAstra25_retained_donor_avoids_caps G (T p) hret (hOld p) x hx
  obtain ⟨hcl',htr',ha'⟩ := cdxAstra25_thirdCores_geometry G Sel p
  have he' : e ∉ cdxAstra25_thirdCores G Sel p := fun h => by
    obtain ⟨x,hx⟩ := mem_iUnion.mp h
    exact hE (mem_iUnion.mpr ⟨x.1,hx⟩)
  have hne : a ≠ e := fun h => hE (mem_iUnion.mpr ⟨p.1,p.2.1,h⟩)
  obtain ⟨Φ,U,hU,hsub,hfix,hmove⟩ := exists_guidingArcPushDiffeo Metric.isOpen_thickening hcl' htr'
    (hRO.mono_left Set.sdiff_subset) hne ha' he' γ
    (fun t => Metric.self_subset_thickening (lt_min hb hd) _ ⟨t,rfl⟩)
  have haU : a ∈ U := by
    by_contra h
    exact hne ((hfix a h).symm.trans hmove)
  have hnb : U ∩ Φ ⁻¹' allCᶜ ∈ 𝓝 a :=
    (hU.inter (hClosed.isOpen_compl.preimage Φ.toHomeomorph.continuous)).mem_nhds
      ⟨haU,show Φ a ∉ allC from hmove.symm ▸ hE⟩
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨z,Φ,U,s,hz,hr,htr,hU,?_,hRD.mono (hsub.trans sdiff_subset),hfix,hmove,hs,
    hball.trans inter_subset_left,?_⟩
  · exact (disjoint_left.mpr (fun _ hx => disjoint_left.mp hRO (hsub hx).1)).union_right
      (disjoint_left.mpr fun _ hx => (hsub hx).2)
  · exact disjoint_left.mpr fun _ ⟨v,hv,he⟩ => he ▸ (hball hv).2

#print axioms cdxAstra25_choose_separator_transport_to_transverse_poles
end Poincare4DModern.Core
