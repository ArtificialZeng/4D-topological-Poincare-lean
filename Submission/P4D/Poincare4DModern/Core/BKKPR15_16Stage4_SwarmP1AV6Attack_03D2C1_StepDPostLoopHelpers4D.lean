import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2_SingleStepCleanRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 `Sub3.2` Step D — Local-Finiteness, Obstacle Closure & Post-Loop Compression Helpers
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D2C1_StepDPostLoopHelpers4D`)

Provides the clean V2-side infrastructure for `03D2C_Sub32StepDPackage4D`:
1. **`v6attack_stepD_obs_and_lf_4d`**:
   - Proves `LocallyFinite` for `M_B0`, `bodyK`, `topCap0`, `b_B`, `outerCollar`, `whitney`,
     and `IsClosed` for `v6StepDFullObs`, `v6StepDKbB`, `v6StepDKMB`;
   - Proves `∀ k (v : Euc 2), 1/2 ≤ ‖v‖ → ‖v‖ ≤ 1 → discCoreMap4D (M_B0 k).disc v ∈ v0Stage4Obs_noCapBdy Qv`
     (automatically discharging BOTH `hB_bdy_K` AND `‖(v : Euc 2)‖ < 1/2` in `hDisc_transv_MB`!);
   - Proves `∀ t (u : Euc 2), ‖u‖ = 1 → discCoreMap4D (topCap0 t).disc u ∈ v6StepDFullObs`
     (automatically discharging `hT_bdy_K`!).
2. **`v6attack_stepD_idx_lf_shells_4d`**:
   - Automatically derives `LocallyFinite` of the `Idx` corner singletons, the closed `(9/20)`-shells
     around `p₀ i`, and the extended F/G collar arcs from `hMB0_small`, `hTop0_small`, `hBT_finCross`,
     and `hCol_bdry_pw` — so Step C needs ZERO local-finiteness proof on `Idx`!
3. **`v6attack_stepD_postloop_compress_and_shrink_4d`**:
   - Applies `v6attack_radial_compress_cap_4d` (`03D1B`) to each `topCap0 t`, pulling ALL finitely
     many post-loop `(W' i).wCore` hits strictly inside `ball 0 (1 / 2)` while preserving every
     `hTop0_*` field, `hHitPos/hHitNeg/hOppSign/hCoverHits`, `hφG_*`, `hΦ_sheetG`, `hG_strip_clean`,
     and transversality;
   - Shrinks `δ_strip' j ∈ (0, min (δ_strip j) (min ((W' j).r_top / 8) (ρ' j / 8)))` below the finite
     non-arc hit distances, discharging `hDisc_int_disj_Fstrip`, `hDisc_int_disj_Garc_self`, and
     `hDisc_int_disj_Gstrip_ne` verbatim!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section StepDHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Full closed obstacle avoided by every Round-2 Whitney disc in `V0Round2TubedWhitneyFamilyGen`. -/
def v6StepDFullObs
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Set M :=
  v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ,
      (S1.T l).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪
      (⋃ j, (S2_r1.GB l j).bodyCarrier)) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core)

/-- Union of all B-cap attaching boundaries `b_B k`. -/
def v6StepDKbB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ k : Qv.Q.S.κ, Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map

/-- Union of all B-cap 2D cores `M_B0 k`. -/
def v6StepDKMB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))) : Set M :=
  ⋃ k : Qv.Q.S.κ, Set.range (M_B0 k).disc.core

lemma v6attack_stepD_topCapBdry_sub_body
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    Set.range (extra05_topCapBdry S2_r1 t).map ⊆
      (if t.2.2.1 then (S2_r1.GB t.1 t.2.1).bodyCarrier else (S2_r1.GA t.1 t.2.1).bodyCarrier) := by
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1 <;> cases b2 <;> dsimp [extra05_topCapBdry]
  · exact ((S2_r1.GA l j).stage.toThickened.basisA_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GA l j).stage.toThickened.basisB_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisA_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisB_subset i).trans
      (subset_union_left.trans subset_union_left)

/-- Local finiteness of `M_B0`, Stage-1/2 bodies, `topCap0`, closedness of `v6StepDFullObs` /
`v6StepDKbB` / `v6StepDKMB`, outer half-collar of `M_B0` inside `v0Stage4Obs_noCapBdy Qv`, and
boundary circles of `topCap0` inside `v6StepDFullObs`! -/
theorem v6attack_stepD_obs_and_lf_4d
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hMB0_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_B0 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing))
    (topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)) :
    LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing) ∧
    LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing) ∧
    IsClosed (v6StepDFullObs Qv hLift S1 S2_r1) ∧
    IsClosed (v6StepDKbB Qv) ∧
    IsClosed (v6StepDKMB Qv M_B0) ∧
    (∀ k (v : Euc 2), (1 / 2 : ℝ) ≤ ‖v‖ → ‖v‖ ≤ 1 →
      discCoreMap4D (M_B0 k).disc v ∈ v0Stage4Obs_noCapBdy Qv) ∧
    (∀ t (u : Euc 2), ‖u‖ = 1 →
      discCoreMap4D (topCap0 t).disc u ∈ v6StepDFullObs Qv hLift S1 S2_r1) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hMB0_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
    have hy_MB : y ∈ Set.range (M_B0 k).disc.framing := ⟨p₀.1, (M_B0 k).disc.agrees_boundary p₀⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (hMB0_small k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)
  let topK (k : Qv.Q.S.κ) : Set M :=
    ⋃ t : {t : Extra05TopCapIdx S2_r1 // t.1 = k}, Set.range (topCap0 t.1).disc.framing
  have hBT_lf : LocallyFinite (fun k : Qv.Q.S.κ => bodyK k ∪ topK k) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
    intro R
    obtain ⟨L₁, hL1_nn, hL1⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    obtain ⟨L₂, hL2_nn, hL2⟩ := exists_bound_controlRadius_on_Iic η_branch (R + L₁)
    obtain ⟨L₃, hL3_nn, hL3⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 η) (R + L₁ + L₂)
    refine ⟨R + L₁ + L₂ + L₃, fun k x hx hxr => ?_⟩
    let y : M := (Qv.Q.S.b_W k).map p₀
    have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing := ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
    have hy_s1 : y ∈ (S1.T k).stage.toThickened.thickening :=
      (S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩
    have hFromS1 : ∀ w ∈ (S1.T k).stage.toThickened.thickening, (r w).1 ≤ R + L₁ + L₂ →
        (r y).1 ≤ R + L₁ + L₂ + L₃ := fun w hw hwr => by
      have hd : |(r w).1 - (r y).1| ≤ L₃ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S1.stage1_small_capSep k w hw y hy_s1).le.trans (hL3 _ hwr)
      linarith [(abs_le.mp hd).1]
    have hFromGA : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GA k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisA j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisA_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GA k j).bodyCarrier :=
        ((S2_r1.GA k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inl j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    have hFromGB : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GB k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisB j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisB_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GB k j).bodyCarrier :=
        ((S2_r1.GB k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inr j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    refine ⟨y, hy_w, ?_⟩
    rcases hx with ((hxS1 | hxGA) | hxGB) | hxTop
    · exact hFromS1 x hxS1 (by linarith)
    · rcases Set.mem_iUnion.mp hxGA with ⟨j, hj⟩
      exact hFromGA j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxGB with ⟨j, hj⟩
      exact hFromGB j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxTop with ⟨⟨t, rfl⟩, ht⟩
      let z : M := (extra05_topCapBdry S2_r1 t).map p₀
      have hz_top : z ∈ Set.range (topCap0 t).disc.framing := ⟨p₀.1, (topCap0 t).disc.agrees_boundary p₀⟩
      have hd : |(r x).1 - (r z).1| ≤ L₁ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (hTop0_small t x ht z hz_top).le.trans (hL1 _ hxr)
      have hzr : (r z).1 ≤ R + L₁ := by linarith [(abs_le.mp hd).1]
      have hz_body := v6attack_stepD_topCapBdry_sub_body S2_r1 t ⟨p₀, rfl⟩
      rcases t with ⟨k', j, b1, b2, i⟩
      cases b1
      · exact hFromGA j z hz_body hzr
      · exact hFromGB j z hz_body hzr
  have hBody_lf : LocallyFinite bodyK := hBT_lf.subset fun _ => subset_union_left
  have hTop_lf : LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing) := by
    intro x
    obtain ⟨U, hU, hfinK⟩ := (hBT_lf.subset fun _ => subset_union_right) x
    refine ⟨U, hU, ?_⟩
    have hFib (k : Qv.Q.S.κ) : ({t : Extra05TopCapIdx S2_r1 | t.1 = k}).Finite := by
      let f : (Σ (j : Fin (S1.T k).stage.toThickened.genus) (b1 : Bool) (_b2 : Bool),
          Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)) →
          Extra05TopCapIdx S2_r1 := fun ⟨j, b1, b2, i⟩ => ⟨k, j, b1, b2, i⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨l, j, b1, b2, i⟩ (rfl : l = k)
      exact ⟨⟨j, b1, b2, i⟩, rfl⟩
    refine (hfinK.biUnion fun k _ => hFib k).subset fun t ⟨y, hyT, hyU⟩ => ?_
    exact Set.mem_biUnion ⟨y, Set.mem_iUnion.mpr ⟨⟨t, rfl⟩, hyT⟩, hyU⟩ rfl
  have hBody_cl : IsClosed (⋃ l, bodyK l) :=
    hBody_lf.isClosed_iUnion fun l =>
      (((S1.T l).stage.toThickened.isCompact_thickening.union
        (isCompact_iUnion fun j => (S2_r1.GA l j).isCompact_bodyCarrier)).union
        (isCompact_iUnion fun j => (S2_r1.GB l j).isCompact_bodyCarrier)).isClosed
  have hCol_cl : IsClosed (⋃ l, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  have hW_cl : IsClosed (⋃ l, Set.range (Qv.Q.S.whitney l).core) :=
    (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
      fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
  have hFull_cl : IsClosed (v6StepDFullObs Qv hLift S1 S2_r1) :=
    (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hBody_cl).union hCol_cl).union hW_cl
  have hKbB_cl : IsClosed (v6StepDKbB Qv) :=
    (Qv.Q.transverse_lf.subset fun k =>
      ((Qv.Q.transverseSurface k).body.basisB_subset _).trans
        (subset_union_left.trans subset_union_left)).isClosed_iUnion fun k =>
      (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).isEmbedding.continuous).isClosed
  have hKMB_cl : IsClosed (v6StepDKMB Qv M_B0) :=
    (hMB0_lf.subset fun k => (M_B0 k).disc.range_core_subset).isClosed_iUnion fun k =>
      (isCompact_range (M_B0 k).disc.core.continuous).isClosed
  refine ⟨hMB0_lf, hTop_lf, hFull_cl, hKbB_cl, hKMB_cl, ?_, ?_⟩
  · intro k v hv_ge hv_le
    let vc : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩
    have hcore : discCoreMap4D (M_B0 k).disc v = (M_B0 k).disc.core vc := discCoreMap4D_eq_core _ vc
    rw [hcore]
    have hfr : (M_B0 k).disc.core vc = (M_B0 k).disc.framing (vc, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
    rw [hfr, hMB0_collar k (vc, ⟨0, mem_closedBall_self zero_le_one⟩) hv_ge]
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inr ⟨swarmModelMeridianB.framing (vc, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨(vc, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hv_ge, rfl⟩, rfl⟩, rfl⟩⟩)
  · intro t u hu1
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    have hcore : discCoreMap4D (topCap0 t).disc u = (topCap0 t).disc.core uc := discCoreMap4D_eq_core _ uc
    rw [hcore]
    let pa : attachingRegion := ⟨(uc, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hbd : (topCap0 t).disc.core uc = (extra05_topCapBdry S2_r1 t).map pa :=
      (topCap0 t).disc.agrees_boundary pa
    rw [hbd]
    have hmem_body := v6attack_stepD_topCapBdry_sub_body S2_r1 t ⟨pa, rfl⟩
    refine Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t.1, ?_⟩)))
    rcases t with ⟨l, j, b1, b2, i⟩
    cases b1
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hmem_body⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hmem_body⟩)

/-- Automatic local finiteness of `Idx` corner points, closed `(9/20)`-shells around `p₀ i`,
and extended F/G collar arcs from `hMB0_lf`, `hTop_lf`, `hBT_finCross`, and `hCol_bdry_pw`! -/
theorem v6attack_stepD_idx_lf_shells_4d
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (η_r2W : ControlRadius)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ (1 / 12 : ℝ) * dist x y)
    {M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    {topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)}
    (hMB0_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing)
    (hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing)
    (hBT_finCross : ∀ k t, {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (M_B0 k).disc.core p.2}.Finite)
    {Idx : Type} (topIdx : Idx → Extra05TopCapIdx S2_r1) (capBIdx : Idx → Qv.Q.S.κ)
    (uPos : Idx → ClosedD2) (vPos : Idx → ClosedD2)
    (hHitPos : ∀ i, (topCap0 (topIdx i)).disc.core (uPos i) = (M_B0 (capBIdx i)).disc.core (vPos i))
    {ρ_c : Idx → ℝ} (hρc0 : ∀ i, 0 < ρ_c i)
    {Φ_col : Idx → Euc4 → M} {φ_F φ_G : Idx → (Euc 2 ≃ₜ Euc 2)}
    {δ_strip : Idx → ℝ} (hδs0 : ∀ i, 0 < δ_strip i)
    (hφF_pts : ∀ i, φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1)
    (hφF_ball : ∀ i, φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hφG_ball : ∀ i, φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
      Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) = discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t])))
    (hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
      Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D (topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s])))
    (hCol_bdry_pw : Pairwise fun i j : Idx =>
      Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
        (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D))
    {p₀ : Idx → M}
    (hp₀_pos : ∀ i, dist (r (p₀ i)) (r ((M_B0 (capBIdx i)).disc.core (vPos i))) ≤
      (9 / 20 : ℝ) * η_r2W (r (p₀ i))) :
    LocallyFinite (fun i : Idx => {y : M | dist (r (p₀ i)) (r y) ≤ (9 / 20 : ℝ) * η_r2W (r (p₀ i))}) ∧
    LocallyFinite (fun i : Idx => (fun s : ℝ => Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0]))) ''
      Set.Icc (-(1 + δ_strip i)) (1 + δ_strip i)) ∧
    LocallyFinite (fun i : Idx => (fun s : ℝ => Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))) ''
      Set.Icc (-(1 + δ_strip i)) (1 + δ_strip i)) ∧
    Countable Idx := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hCorner_mem : ∀ i : Idx,
      (M_B0 (capBIdx i)).disc.core (vPos i) ∈ Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D := fun i => by
    have h4 : parabSheetF (WithLp.toLp 2 ![(1 : ℝ), 0]) ∈ parabLensBdry4D :=
      ⟨rfl, rfl, by change |(1 : ℝ)| ≤ 1; norm_num, Or.inl (by change (1 : ℝ) ^ 2 - 1 = 1 ^ 2 - 1; rfl)⟩
    refine ⟨parabSheetF (WithLp.toLp 2 ![(1 : ℝ), 0]), Metric.self_subset_thickening (hρc0 i) _ h4, ?_⟩
    rw [hΦ_sheetF i 1 0 (by norm_num; linarith [hδs0 i]) (by simp [(hδs0 i).le]), hφF_pts i, discCoreMap4D_eq_core]
  have hPos_inj : Function.Injective fun i : Idx => (M_B0 (capBIdx i)).disc.core (vPos i) := by
    intro i j hEq
    dsimp only at hEq
    by_contra hne
    exact Set.disjoint_left.mp (hCol_bdry_pw hne) (hCorner_mem i) (hEq ▸ hCorner_mem j)
  have hPair_fin : ∀ k t, ({i : Idx | capBIdx i = k ∧ topIdx i = t}).Finite := fun k t => by
    let g : Idx → M := fun i => (M_B0 (capBIdx i)).disc.core (vPos i)
    let S_img : Set M :=
      (fun p : ClosedD2 × ClosedD2 => (M_B0 k).disc.core p.2) ''
        {p : ClosedD2 × ClosedD2 | (topCap0 t).disc.core p.1 = (M_B0 k).disc.core p.2}
    have hPre_fin : (g ⁻¹' S_img).Finite :=
      ((hBT_finCross k t).image _).preimage hPos_inj.injOn
    refine hPre_fin.subset fun i hi => by
      rcases hi with ⟨rfl, rfl⟩
      exact ⟨(uPos i, vPos i), hHitPos i, rfl⟩
  have hFib_B : ∀ k : Qv.Q.S.κ, ({i : Idx | capBIdx i = k}).Finite := fun k => by
    have hKcpt : IsCompact (Set.range (M_B0 k).disc.core) := isCompact_range (M_B0 k).disc.core.continuous
    have hTfin : {t : Extra05TopCapIdx S2_r1 | (Set.range (topCap0 t).disc.framing ∩ Set.range (M_B0 k).disc.core).Nonempty}.Finite :=
      hTop_lf.finite_nonempty_inter_compact hKcpt
    refine (hTfin.biUnion fun t _ => hPair_fin k t).subset fun i hi => ?_
    refine Set.mem_biUnion ⟨(M_B0 (capBIdx i)).disc.core (vPos i),
      ⟨(uPos i, ⟨0, mem_closedBall_self zero_le_one⟩), hHitPos i⟩, hi ▸ ⟨vPos i, rfl⟩⟩ ⟨hi, rfl⟩
  have hFib_T : ∀ t : Extra05TopCapIdx S2_r1, ({i : Idx | topIdx i = t}).Finite := fun t => by
    have hKcpt : IsCompact (Set.range (topCap0 t).disc.core) := isCompact_range (topCap0 t).disc.core.continuous
    have hBfin : {k : Qv.Q.S.κ | (Set.range (M_B0 k).disc.framing ∩ Set.range (topCap0 t).disc.core).Nonempty}.Finite :=
      hMB0_lf.finite_nonempty_inter_compact hKcpt
    refine (hBfin.biUnion fun k _ => hPair_fin k t).subset fun i hi => ?_
    refine Set.mem_biUnion ⟨(topCap0 (topIdx i)).disc.core (uPos i),
      ⟨(vPos i, ⟨0, mem_closedBall_self zero_le_one⟩), (hHitPos i).symm⟩, hi ▸ ⟨uPos i, rfl⟩⟩ ⟨rfl, hi⟩
  have hSing_lf : LocallyFinite (fun i : Idx => ({(M_B0 (capBIdx i)).disc.core (vPos i)} : Set M)) := by
    intro x
    obtain ⟨U, hU, hfinB⟩ := hMB0_lf x
    refine ⟨U, hU, (hfinB.biUnion fun k _ => hFib_B k).subset fun i hi => ?_⟩
    rcases hi with ⟨y, hy1, hyU⟩
    rw [Set.mem_singleton_iff] at hy1; subst hy1
    exact Set.mem_biUnion ⟨_, ⟨(vPos i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, hyU⟩ rfl
  have hr_proper : IsProperMap r := by
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    exact isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  have hShell_lf := v6attack_locallyFinite_closedShell_of_collar_lf hr_proper
    (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num : (9 / 20 : ℝ) * (1 / 12) < 1)
    hη_lip hSing_lf (fun i => ⟨(M_B0 (capBIdx i)).disc.core (vPos i), rfl, hp₀_pos i⟩)
  have hFarc_lf : LocallyFinite (fun i : Idx => (fun s : ℝ => Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0]))) ''
      Set.Icc (-(1 + δ_strip i)) (1 + δ_strip i)) := by
    intro x
    obtain ⟨U, hU, hfinB⟩ := hMB0_lf x
    refine ⟨U, hU, (hfinB.biUnion fun k _ => hFib_B k).subset fun i hi => ?_⟩
    rcases hi with ⟨y, ⟨s, hs, rfl⟩, hyU⟩
    have hs_abs : |s| ≤ 1 + δ_strip i := abs_le.mpr hs
    have hv_cb : φ_F i (WithLp.toLp 2 ![s, 0]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (hφF_ball i ⟨WithLp.toLp 2 ![s, 0], ⟨hs_abs, by change |(0 : ℝ)| ≤ δ_strip i; simp [(hδs0 i).le]⟩, rfl⟩))
    have hmem_fr : Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0])) ∈ Set.range (M_B0 (capBIdx i)).disc.framing := by
      rw [hΦ_sheetF i s 0 hs_abs (by simp [(hδs0 i).le]),
        discCoreMap4D_eq_core _ ⟨φ_F i (WithLp.toLp 2 ![s, 0]), hv_cb⟩]
      exact ⟨(⟨φ_F i (WithLp.toLp 2 ![s, 0]), hv_cb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    exact Set.mem_biUnion ⟨_, hmem_fr, hyU⟩ rfl
  have hGarc_lf : LocallyFinite (fun i : Idx => (fun s : ℝ => Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))) ''
      Set.Icc (-(1 + δ_strip i)) (1 + δ_strip i)) := by
    intro x
    obtain ⟨U, hU, hfinT⟩ := hTop_lf x
    refine ⟨U, hU, (hfinT.biUnion fun t _ => hFib_T t).subset fun i hi => ?_⟩
    rcases hi with ⟨y, ⟨s, hs, rfl⟩, hyU⟩
    have hs_abs : |s| ≤ 1 + δ_strip i := abs_le.mpr hs
    have hu_cb : φ_G i (WithLp.toLp 2 ![0, s]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (hφG_ball i ⟨WithLp.toLp 2 ![0, s], ⟨by change |(0 : ℝ)| ≤ δ_strip i; simp [(hδs0 i).le], hs_abs⟩, rfl⟩))
    have hmem_fr : Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s])) ∈ Set.range (topCap0 (topIdx i)).disc.framing := by
      rw [hΦ_sheetG i 0 s hs_abs (by simp [(hδs0 i).le]),
        discCoreMap4D_eq_core _ ⟨φ_G i (WithLp.toLp 2 ![0, s]), hu_cb⟩]
      exact ⟨(⟨φ_G i (WithLp.toLp 2 ![0, s]), hu_cb⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    exact Set.mem_biUnion ⟨_, hmem_fr, hyU⟩ rfl
  have hCnt : Countable Idx :=
    swarmW09B_countable_of_locallyFinite_nonempty hSing_lf fun i => ⟨_, rfl⟩
  exact ⟨hShell_lf, hFarc_lf, hGarc_lf, hCnt⟩

private lemma v6_exists_R_bound_finite_openD2 {S : Set ClosedD2} (hS_fin : S.Finite)
    (hS_open : ∀ u ∈ S, ‖(u : Euc 2)‖ < 1) :
    ∃ R : ℝ, (1 / 2 : ℝ) < R ∧ R < 1 ∧ ∀ u ∈ S, ‖(u : Euc 2)‖ ≤ R := by
  classical
  let A : Finset ℝ := insert (3 / 4 : ℝ) (hS_fin.toFinset.image fun u : ClosedD2 => ‖(u : Euc 2)‖)
  let M_val : ℝ := A.max' (Finset.insert_nonempty _ _)
  have hM_ge : (3 / 4 : ℝ) ≤ M_val := Finset.le_max' A _ (Finset.mem_insert_self _ _)
  have hM_lt : M_val < 1 := by
    dsimp only [M_val]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨u, hu, rfl⟩
      exact hS_open u (hS_fin.mem_toFinset.mp hu)
  refine ⟨M_val, by linarith, hM_lt, fun u hu => ?_⟩
  exact Finset.le_max' A _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hS_fin.mem_toFinset.mpr hu, rfl⟩))

private lemma v6_exists_strip_shrink_F {φ : Euc 2 ≃ₜ Euc 2}
    {V : Set ClosedD2} (hV_fin : V.Finite) {δ_max : ℝ} (hδ0 : 0 < δ_max)
    (hV_off : ∀ v ∈ V, ∀ s : ℝ, |s| ≤ 1 + δ_max → (v : Euc 2) ≠ φ (WithLp.toLp 2 ![s, 0])) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ_max ∧
      ∀ v ∈ V, ∀ s t : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' → (v : Euc 2) ≠ φ (WithLp.toLp 2 ![s, t]) := by
  classical
  let K_arc : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + δ_max ∧ q 1 = 0}
  have hKarc_cpt : IsCompact K_arc := by
    have hprod : K_arc = (fun s : ℝ => WithLp.toLp 2 ![s, 0]) '' Set.Icc (-(1 + δ_max)) (1 + δ_max) := by
      ext q; constructor
      · intro ⟨h0, h1⟩; refine ⟨q 0, abs_le.mp h0, ?_⟩; ext i; fin_cases i <;> [rfl; exact h1.symm]
      · rintro ⟨s, hs, rfl⟩; exact ⟨by change |s| ≤ 1 + δ_max; exact abs_le.mpr hs, rfl⟩
    rw [hprod]
    exact isCompact_Icc.image ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun k => by fin_cases k <;> [exact continuous_id; exact continuous_const]))
  let S : Set (Euc 2) := Subtype.val '' V
  have hS_fin : S.Finite := hV_fin.image Subtype.val
  have hpre_open : IsOpen (φ ⁻¹' Sᶜ) := hS_fin.isClosed.isOpen_compl.preimage φ.continuous
  have hKarc_sub : K_arc ⊆ φ ⁻¹' Sᶜ := by
    intro q ⟨hq0, hq1⟩ ⟨v, hv, hv_eq⟩
    have hq_rec : (WithLp.toLp 2 ![q 0, (0 : ℝ)] : Euc 2) = q := by
      ext i; fin_cases i <;> [rfl; exact hq1.symm]
    exact hV_off v hv (q 0) hq0 (hv_eq.trans (by rw [hq_rec]))
  obtain ⟨rad, hrad0, hrad_sub⟩ := hKarc_cpt.exists_thickening_subset_open hpre_open hKarc_sub
  let δ' : ℝ := min (rad / 2) δ_max
  refine ⟨δ', lt_min (half_pos hrad0) hδ0, min_le_right _ _, fun v hv s t hs ht hEq => ?_⟩
  have hmem : (WithLp.toLp 2 ![s, t] : Euc 2) ∈ Metric.thickening rad K_arc := by
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![s, 0],
      ⟨by change |s| ≤ 1 + δ_max; linarith [min_le_right (rad / 2) δ_max], rfl⟩, ?_⟩
    have hd : dist (WithLp.toLp 2 ![s, t] : Euc 2) (WithLp.toLp 2 ![s, 0]) = |t| := by
      rw [dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 ![s, t] : Euc 2) - WithLp.toLp 2 ![s, 0]‖ ^ 2 = |t| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg ((WithLp.toLp 2 ![s, t] : Euc 2) - WithLp.toLp 2 ![s, 0]), abs_nonneg t]
    rw [hd]; linarith [min_le_left (rad / 2) δ_max]
  exact hrad_sub hmem ⟨v, hv, hEq⟩

private lemma v6_exists_strip_shrink_G {φ : Euc 2 ≃ₜ Euc 2}
    {U : Set ClosedD2} (hU_fin : U.Finite) {δ_max : ℝ} (hδ0 : 0 < δ_max)
    (hU_off : ∀ u ∈ U, ∀ s : ℝ, |s| ≤ 1 + δ_max → (u : Euc 2) ≠ φ (WithLp.toLp 2 ![0, s])) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ_max ∧
      ∀ u ∈ U, ∀ t s : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' → (u : Euc 2) ≠ φ (WithLp.toLp 2 ![t, s]) := by
  let swap : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun q => WithLp.toLp 2 ![q 1, q 0]
      invFun := fun q => WithLp.toLp 2 ![q 1, q 0]
      left_inv := fun q => by ext i; fin_cases i <;> rfl
      right_inv := fun q => by ext i; fin_cases i <;> rfl
      continuous_toFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k => by
          fin_cases k
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k => by
          fin_cases k
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) }
  have hswap : ∀ a b : ℝ, swap (WithLp.toLp 2 ![a, b]) = WithLp.toLp 2 ![b, a] := fun a b => by
    ext i; fin_cases i <;> rfl
  obtain ⟨δ', hδ'0, hδ'_le, hδ'⟩ := v6_exists_strip_shrink_F (φ := swap.trans φ) hU_fin hδ0
    (fun u hu s hs => by change (u : Euc 2) ≠ φ (swap (WithLp.toLp 2 ![s, 0])); rw [hswap]; exact hU_off u hu s hs)
  refine ⟨δ', hδ'0, hδ'_le, fun u hu t s hs ht => ?_⟩
  have h := hδ' u hu s t hs ht
  change (u : Euc 2) ≠ φ (swap (WithLp.toLp 2 ![s, t])) at h
  rwa [hswap] at h

set_option maxHeartbeats 1200000 in
/-- **Post-Loop Radial Compression of `topCap0` + Strip Shrinking (`v6attack_stepD_postloop_compress_and_shrink_4d`)**:
Pulls EVERY finitely many post-loop `(disc i).wCore` hit on every `topCap0 t` strictly inside
`ball 0 (1 / 2)` via `v6attack_radial_compress_cap_4d` (`03D1B`) (updating `uPos/uNeg/φ_G` and
preserving every `hTop0_*` & `hOppSign`!), and shrinks `δ_strip' j` below all non-arc hits to
discharge `hDisc_int_disj_Fstrip`, `hDisc_int_disj_Garc_self`, and `hDisc_int_disj_Gstrip_ne`! -/
theorem v6attack_stepD_postloop_compress_and_shrink_4d
    {η η_branch η_r2W : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite)
    {Idx : Type} (topIdx : Idx → Extra05TopCapIdx S2_r1) (capBIdx : Idx → Qv.Q.S.κ)
    (uPos uNeg vPos vNeg : Idx → ClosedD2)
    (hHitPos : ∀ i, (topCap0 (topIdx i)).disc.core (uPos i) = (M_B0 (capBIdx i)).disc.core (vPos i))
    (hHitNeg : ∀ i, (topCap0 (topIdx i)).disc.core (uNeg i) = (M_B0 (capBIdx i)).disc.core (vNeg i))
    (hOppSign : ∀ i,
      manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0 (topIdx i)).disc)
        (discCoreMap4D (M_B0 (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
      - manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0 (topIdx i)).disc)
        (discCoreMap4D (M_B0 (capBIdx i)).disc) (uNeg i).1 (vNeg i).1)
    (hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
      (topCap0 t).disc.core u = (M_B0 k).disc.core v →
        ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
          ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i)))
    {ρ' : Idx → ℝ} (hρ'0 : ∀ i, 0 < ρ' i)
    {Φ' : Idx → Euc4 → M}
    {φ_F φ_G : Idx → (Euc 2 ≃ₜ Euc 2)}
    (hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)) (hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm)
    {δ_strip : Idx → ℝ} (hδs0 : ∀ i, 0 < δ_strip i)
    (hφG_pts : ∀ i,
      φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
      φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1)
    (hφF_ball : ∀ i, φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hφG_ball : ∀ i, φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (disc : ∀ i, FramedWhitneyDiscOnCollar4D r η_r2W (v0Stage4Obs_noCapBdy Qv) (ρ' i) (Φ' i))
    (hΦ'_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + min (δ_strip i) ((disc i).r_top / 8) →
      |t| ≤ min (δ_strip i) ((disc i).r_top / 8) →
      Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) = discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t])))
    (hΦ'_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + min (δ_strip i) ((disc i).r_top / 8) →
      |t| ≤ min (δ_strip i) ((disc i).r_top / 8) →
      Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D (topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s])))
    (hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + min (δ_strip i) ((disc i).r_top / 8) →
      |t| ≤ min (δ_strip i) ((disc i).r_top / 8) →
      (M_B0 k).disc.core v = Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t]))
    (hG_strip_clean : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + min (δ_strip i) ((disc i).r_top / 8) →
      |t| ≤ min (δ_strip i) ((disc i).r_top / 8) →
      (topCap0 (topIdx i)).disc.core u = Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) →
        u.1 = φ_G i (WithLp.toLp 2 ![t, s]))
    (hCol_lf : LocallyFinite fun i : Idx => (disc i).wCore '' parabLens2D)
    (hDisc_fin_MB : ∀ i k, {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧
      (disc i).wCore pv.1 = (M_B0 k).disc.core pv.2}.Finite)
    (hDisc_fin_top : ∀ i t, {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (disc i).wCore pu.1 = (topCap0 t).disc.core pu.2}.Finite)
    (hDisc_top_open : ∀ i t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (topCap0 t).disc.core u → ‖(u : Euc 2)‖ < 1)
    (hDisc_transv_top_raw : ∀ i t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (topCap0 t).disc.core u →
        IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (topCap0 t).disc) p u.1)
    (hDisc_top_no_dp_top_raw : ∀ i t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (topCap0 t).disc.core u →
        ∀ u' : ClosedD2, (topCap0 t).disc.core u' = (disc i).wCore p → u' = u)
    (hDisc_off_Farc : ∀ i j, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + min (δ_strip j) ((disc j).r_top / 8) →
      (disc i).wCore p ≠ Φ' j (parabSheetF (WithLp.toLp 2 ![s, 0])))
    (hDisc_off_Garc : ∀ i j, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + min (δ_strip j) ((disc j).r_top / 8) →
      (disc i).wCore p ≠ Φ' j (parabSheetG (WithLp.toLp 2 ![0, s]))) :
    ∃ (topCap0' : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
      (uPos' uNeg' : Idx → ClosedD2)
      (φ_G' : Idx → (Euc 2 ≃ₜ Euc 2))
      (δ_strip' : Idx → ℝ),
      (∀ t, Set.range (topCap0' t).disc.framing = Set.range (topCap0 t).disc.framing) ∧
      (∀ t, Set.range (topCap0' t).disc.core = Set.range (topCap0 t).disc.core) ∧
      (∀ t, swarmTwoRoundOpenCap (topCap0' t) = swarmTwoRoundOpenCap (topCap0 t)) ∧
      (∀ t, (topCap0' t).disc.doublePoints.Finite) ∧
      (∀ i, (topCap0' (topIdx i)).disc.core (uPos' i) = (M_B0 (capBIdx i)).disc.core (vPos i)) ∧
      (∀ i, (topCap0' (topIdx i)).disc.core (uNeg' i) = (M_B0 (capBIdx i)).disc.core (vNeg i)) ∧
      (∀ i,
        manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0' (topIdx i)).disc)
          (discCoreMap4D (M_B0 (capBIdx i)).disc) (uPos' i).1 (vPos i).1 =
        - manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0' (topIdx i)).disc)
          (discCoreMap4D (M_B0 (capBIdx i)).disc) (uNeg' i).1 (vNeg i).1) ∧
      (∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
        (topCap0' t).disc.core u = (M_B0 k).disc.core v →
          ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
            ((u = uPos' i ∧ v = vPos i) ∨ (u = uNeg' i ∧ v = vNeg i))) ∧
      (∀ i, ContDiff ℝ ∞ (φ_G' i)) ∧ (∀ i, ContDiff ℝ ∞ (φ_G' i).symm) ∧
      (∀ i, 0 < δ_strip' i ∧ δ_strip' i < ρ' i / 4 ∧ δ_strip' i ≤ min (δ_strip i) ((disc i).r_top / 8)) ∧
      (∀ i, φ_G' i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos' i).1 ∧
            φ_G' i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg' i).1) ∧
      (∀ i, φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip' i ∧ |p 1| ≤ δ_strip' i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
      (∀ i, φ_G' i '' {p : Euc 2 | |p 0| ≤ δ_strip' i ∧ |p 1| ≤ 1 + δ_strip' i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
      (∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip' i → |t| ≤ δ_strip' i →
        Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) = discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))) ∧
      (∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip' i → |t| ≤ δ_strip' i →
        Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D (topCap0' (topIdx i)).disc (φ_G' i (WithLp.toLp 2 ![t, s]))) ∧
      (∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip' i → |t| ≤ δ_strip' i →
        (M_B0 k).disc.core v = Φ' i (parabSheetF (WithLp.toLp 2 ![s, t])) →
          k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])) ∧
      (∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_strip' i → |t| ≤ δ_strip' i →
        (topCap0' (topIdx i)).disc.core u = Φ' i (parabSheetG (WithLp.toLp 2 ![t, s])) →
          u.1 = φ_G' i (WithLp.toLp 2 ![t, s])) ∧
      (∀ i t, {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
        (disc i).wCore pu.1 = (topCap0' t).disc.core pu.2}.Finite) ∧
      (∀ i t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
        (disc i).wCore p = (topCap0' t).disc.core u →
          ‖(u : Euc 2)‖ < 1 / 2 ∧
          IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (topCap0' t).disc) p u.1) ∧
      (∀ i t (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
        (disc i).wCore p = (topCap0' t).disc.core u →
          ∀ u' : ClosedD2, (topCap0' t).disc.core u' = (disc i).wCore p → u' = u) ∧
      (∀ i j, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ_strip' j → |t| ≤ δ_strip' j →
        (disc i).wCore p ≠ Φ' j (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
      (∀ i, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_strip' i →
        (disc i).wCore p ≠ Φ' i (parabSheetG (WithLp.toLp 2 ![0, s]))) ∧
      (∀ i j, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ, |s| ≤ 1 + δ_strip' j → |t| ≤ δ_strip' j →
        (disc i).wCore p ≠ Φ' j (parabSheetG (WithLp.toLp 2 ![t, s]))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: For each `t`, collect ALL finitely many `u ∈ ClosedD2` hit by ANY `disc i`, choose `R_t ∈ (1/2, 1)`,
  -- and compress `topCap0 t` via `v6attack_radial_compress_cap_4d` (`03D1B`).
  let U_hits (t : Extra05TopCapIdx S2_r1) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ i : Idx, ∃ p ∈ parabLensInt2D, (disc i).wCore p = (topCap0 t).disc.core u}
  have hUhits_fin : ∀ t, (U_hits t).Finite := fun t => by
    have hTcpt : IsCompact (Set.range (topCap0 t).disc.core) := isCompact_range (topCap0 t).disc.core.continuous
    have hIfin : {i : Idx | ((disc i).wCore '' parabLens2D ∩ Set.range (topCap0 t).disc.core).Nonempty}.Finite :=
      hCol_lf.finite_nonempty_inter_compact hTcpt
    refine (hIfin.biUnion fun i _ => (hDisc_fin_top i t).image Prod.snd).subset fun u hu => ?_
    rcases hu with ⟨i, p, hp, hEq⟩
    refine Set.mem_biUnion ⟨(disc i).wCore p, ⟨p, parabLensInt2D_subset_parabLens2D hp, rfl⟩, ⟨u, hEq.symm⟩⟩
      ⟨(p, u), ⟨hp, hEq⟩, rfl⟩
  have hUhits_open : ∀ t, ∀ u ∈ U_hits t, ‖(u : Euc 2)‖ < 1 := fun t u ⟨i, p, hp, hEq⟩ =>
    hDisc_top_open i t p u hp hEq
  have hComp : ∀ t : Extra05TopCapIdx S2_r1,
      ∃ (R : ℝ) (C' : SmoothCap4D (extra05_topCapBdry S2_r1 t)) (φ_h : Euc 2 ≃ₜ Euc 2),
        (1 / 2 : ℝ) < R ∧ R < 1 ∧ (∀ u ∈ U_hits t, ‖(u : Euc 2)‖ ≤ R) ∧
        ContDiff ℝ ∞ φ_h ∧ ContDiff ℝ ∞ φ_h.symm ∧
        (∀ x, ‖x‖ ≤ R → φ_h x = (1 / (4 * R)) • x) ∧
        (∀ y, ‖φ_h.symm y‖ ≤ R → ‖y‖ < 1 / 2) ∧
        (∀ x, ‖φ_h x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
        (∀ y, ‖φ_h.symm y‖ ≤ 1 ↔ ‖y‖ ≤ 1) ∧
        (∀ y, Function.Bijective (fderiv ℝ φ_h.symm y)) ∧
        discCoreMap4D C'.disc = discCoreMap4D (topCap0 t).disc ∘ φ_h.symm ∧
        Set.range C'.disc.framing = Set.range (topCap0 t).disc.framing ∧
        Set.range C'.disc.core = Set.range (topCap0 t).disc.core ∧
        swarmTwoRoundOpenCap C' = swarmTwoRoundOpenCap (topCap0 t) ∧
        C'.disc.doublePoints.Finite ∧
        (∀ (f₂ : Euc 2 → M) (y x₂ : Euc 2), ‖y‖ < 1 / 4 →
          manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) f₂ y x₂ =
            manifoldTransverseSign4D P.orient (discCoreMap4D (topCap0 t).disc) f₂ (φ_h.symm y) x₂) := by
    intro t
    obtain ⟨R, hR_gt, hR_lt, hR_bd⟩ := v6_exists_R_bound_finite_openD2 (hUhits_fin t) (hUhits_open t)
    obtain ⟨C', φ_h, hφ_cd, hψ_cd, hφ_in, _, hψ_pull, hφ_le1, hψ_le1, hψ_bij,
        hcore_eq, hfr_eq, hcr_eq, hopen_eq, hdp_fin, hsign⟩ :=
      v6attack_radial_compress_cap_4d (topCap0 t) hR_gt hR_lt
    have hopenCap : swarmTwoRoundOpenCap C' = swarmTwoRoundOpenCap (topCap0 t) := hopen_eq
    exact ⟨R, C', φ_h, hR_gt, hR_lt, hR_bd, hφ_cd, hψ_cd, hφ_in, hψ_pull, hφ_le1, hψ_le1,
      hψ_bij, hcore_eq, hfr_eq, hcr_eq, hopenCap, hdp_fin (hTop0_finDP t), fun f₂ y x₂ hy => hsign P.orient f₂ y x₂ hy⟩
  choose R_t topCap0' φ_h hRt_gt hRt_lt hRt_bd hφh_cd hψh_cd hφh_in hψh_pull hφh_le1 hψh_le1
    hψh_bij hcore'_eq hfr'_eq hcr'_eq hopen'_eq hdp'_fin hsign' using hComp
  let mapD (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) : ClosedD2 :=
    ⟨φ_h t u.1, mem_closedBall_zero_iff.mpr ((hφh_le1 t u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
  let mapD_inv (t : Extra05TopCapIdx S2_r1) (y : ClosedD2) : ClosedD2 :=
    ⟨(φ_h t).symm y.1, mem_closedBall_zero_iff.mpr ((hψh_le1 t y.1).mpr (mem_closedBall_zero_iff.mp y.2))⟩
  have hcore'_apply : ∀ t (y : ClosedD2), (topCap0' t).disc.core y = (topCap0 t).disc.core (mapD_inv t y) := fun t y => by
    rw [← discCoreMap4D_eq_core, hcore'_eq t, Function.comp_apply]
    exact discCoreMap4D_eq_core _ (mapD_inv t y)
  have hmapD_inv_mapD : ∀ t u, mapD_inv t (mapD t u) = u := fun t u => Subtype.ext ((φ_h t).symm_apply_apply u.1)
  have hmapD_mapD_inv : ∀ t y, mapD t (mapD_inv t y) = y := fun t y => Subtype.ext ((φ_h t).apply_symm_apply y.1)
  let uPos' : Idx → ClosedD2 := fun i => mapD (topIdx i) (uPos i)
  let uNeg' : Idx → ClosedD2 := fun i => mapD (topIdx i) (uNeg i)
  let φ_G' : Idx → (Euc 2 ≃ₜ Euc 2) := fun i => (φ_G i).trans (φ_h (topIdx i))
  have huPos_lt_half : ∀ i, ‖(uPos i : Euc 2)‖ < 1 / 2 := fun i => by
    have hmem : (uPos i : Euc 2) ∈ Metric.ball (0 : Euc 2) (1 / 2) := by
      rw [← (hφG_pts i).1]
      exact hφG_ball i ⟨WithLp.toLp 2 ![0, 1], ⟨by change |(0 : ℝ)| ≤ δ_strip i; simp [(hδs0 i).le],
        by change |(1 : ℝ)| ≤ 1 + δ_strip i; norm_num; linarith [hδs0 i]⟩, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  have huNeg_lt_half : ∀ i, ‖(uNeg i : Euc 2)‖ < 1 / 2 := fun i => by
    have hmem : (uNeg i : Euc 2) ∈ Metric.ball (0 : Euc 2) (1 / 2) := by
      rw [← (hφG_pts i).2]
      exact hφG_ball i ⟨WithLp.toLp 2 ![0, -1], ⟨by change |(0 : ℝ)| ≤ δ_strip i; simp [(hδs0 i).le],
        by change |(-1 : ℝ)| ≤ 1 + δ_strip i; norm_num; linarith [hδs0 i]⟩, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  have huPos'_lt_quarter : ∀ i, ‖(uPos' i : Euc 2)‖ < 1 / 4 := fun i => by
    have hR := hRt_gt (topIdx i)
    have h1 : ‖(uPos i : Euc 2)‖ ≤ R_t (topIdx i) := (huPos_lt_half i).le.trans hR.le
    change ‖φ_h (topIdx i) (uPos i).1‖ < 1 / 4
    rw [hφh_in (topIdx i) _ h1, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * R_t (topIdx i)))]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R_t (topIdx i)) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [huPos_lt_half i]
  have huNeg'_lt_quarter : ∀ i, ‖(uNeg' i : Euc 2)‖ < 1 / 4 := fun i => by
    have hR := hRt_gt (topIdx i)
    have h1 : ‖(uNeg i : Euc 2)‖ ≤ R_t (topIdx i) := (huNeg_lt_half i).le.trans hR.le
    change ‖φ_h (topIdx i) (uNeg i).1‖ < 1 / 4
    rw [hφh_in (topIdx i) _ h1, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * R_t (topIdx i)))]
    rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R_t (topIdx i)) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [huNeg_lt_half i]
  -- Step 2: Post-loop `δ_strip'` shrinking for each `j : Idx`!
  have hδ_shrink : ∀ j : Idx,
      ∃ δ' : ℝ, 0 < δ' ∧ δ' < ρ' j / 4 ∧ δ' ≤ min (δ_strip j) ((disc j).r_top / 8) ∧
        (∀ i, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' →
          (disc i).wCore p ≠ Φ' j (parabSheetF (WithLp.toLp 2 ![s, t]))) ∧
        (∀ i, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ, |s| ≤ 1 + δ' → |t| ≤ δ' →
          (disc i).wCore p ≠ Φ' j (parabSheetG (WithLp.toLp 2 ![t, s]))) := by
    intro j
    let δ₀ : ℝ := min (min (δ_strip j) ((disc j).r_top / 8)) (ρ' j / 8)
    have hδ0_pos : 0 < δ₀ := lt_min (lt_min (hδs0 j) (by positivity [(disc j).hrtop_pos])) (by positivity [hρ'0 j])
    have hδ0_le_m : δ₀ ≤ min (δ_strip j) ((disc j).r_top / 8) := min_le_left _ _
    -- Finite set of ALL `v ∈ ClosedD2` on `M_B0 (capBIdx j)` hit by ANY `disc i`:
    let V_j : Set ClosedD2 :=
      {v : ClosedD2 | ∃ i : Idx, ∃ p ∈ parabLensInt2D, (disc i).wCore p = (M_B0 (capBIdx j)).disc.core v}
    have hVj_fin : V_j.Finite := by
      have hKcpt : IsCompact (Set.range (M_B0 (capBIdx j)).disc.core) := isCompact_range (M_B0 (capBIdx j)).disc.core.continuous
      have hIfin := hCol_lf.finite_nonempty_inter_compact hKcpt
      refine (hIfin.biUnion fun i _ => (hDisc_fin_MB i (capBIdx j)).image Prod.snd).subset fun v ⟨i, p, hp, hEq⟩ => ?_
      exact Set.mem_biUnion ⟨(disc i).wCore p, ⟨p, parabLensInt2D_subset_parabLens2D hp, rfl⟩, ⟨v, hEq.symm⟩⟩
        ⟨(p, v), ⟨hp, hEq⟩, rfl⟩
    obtain ⟨δ_F, hδF0, hδF_le, hδF⟩ := v6_exists_strip_shrink_F (φ := φ_F j) hVj_fin hδ0_pos (fun v ⟨i, p, hp, hEq⟩ s hs hv_eq => by
      have hΦ := hΦ'_sheetF j s 0 (by linarith) (by simp [(hδ0_pos.trans_le hδ0_le_m).le])
      rw [← hv_eq, discCoreMap4D_eq_core] at hΦ
      exact hDisc_off_Farc i j p hp s (by linarith) (hEq.trans hΦ.symm))
    -- Finite set of ALL `u ∈ ClosedD2` on `topCap0 (topIdx j)` hit by ANY `disc i` with `i ≠ j`:
    let U_j : Set ClosedD2 :=
      {u : ClosedD2 | ∃ i : Idx, i ≠ j ∧ ∃ p ∈ parabLensInt2D, (disc i).wCore p = (topCap0 (topIdx j)).disc.core u}
    have hUj_fin : U_j.Finite := (hUhits_fin (topIdx j)).subset fun u ⟨i, _, p, hp, hEq⟩ => ⟨i, p, hp, hEq⟩
    obtain ⟨δ_G, hδG0, hδG_le, hδG⟩ := v6_exists_strip_shrink_G (φ := φ_G j) hUj_fin hδ0_pos (fun u ⟨i, _, p, hp, hEq⟩ s hs hu_eq => by
      have hΦ := hΦ'_sheetG j 0 s (by linarith) (by simp [(hδ0_pos.trans_le hδ0_le_m).le])
      rw [← hu_eq, discCoreMap4D_eq_core] at hΦ
      exact hDisc_off_Garc i j p hp s (by linarith) (hEq.trans hΦ.symm))
    let δ' : ℝ := min δ_F δ_G
    have hδ'0 : 0 < δ' := lt_min hδF0 hδG0
    have hδ'_le_0 : δ' ≤ δ₀ := (min_le_left _ _).trans hδF_le
    refine ⟨δ', hδ'0, lt_of_le_of_lt (hδ'_le_0.trans (min_le_right _ _)) (by linarith [hρ'0 j]),
      hδ'_le_0.trans hδ0_le_m, ?_, ?_⟩
    · intro i p hp s t hs ht hEq
      have hδ'_m : δ' ≤ min (δ_strip j) ((disc j).r_top / 8) := hδ'_le_0.trans hδ0_le_m
      have hδ'_δ : δ' ≤ δ_strip j := hδ'_m.trans (min_le_left _ _)
      have hs_m : |s| ≤ 1 + min (δ_strip j) ((disc j).r_top / 8) := by linarith
      have ht_m : |t| ≤ min (δ_strip j) ((disc j).r_top / 8) := ht.trans hδ'_m
      have hv_cb : φ_F j (WithLp.toLp 2 ![s, t]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (hφF_ball j ⟨WithLp.toLp 2 ![s, t], ⟨by change |s| ≤ 1 + δ_strip j; linarith,
            by change |t| ≤ δ_strip j; exact ht.trans hδ'_δ⟩, rfl⟩))
      let vc : ClosedD2 := ⟨φ_F j (WithLp.toLp 2 ![s, t]), hv_cb⟩
      have hΦ := hΦ'_sheetF j s t hs_m ht_m
      rw [discCoreMap4D_eq_core _ vc] at hΦ
      exact hδF vc ⟨i, p, hp, hEq.trans hΦ⟩ s t (by linarith [min_le_left δ_F δ_G]) (ht.trans (min_le_left _ _)) rfl
    · intro i hij p hp t s hs ht hEq
      have hδ'_m : δ' ≤ min (δ_strip j) ((disc j).r_top / 8) := hδ'_le_0.trans hδ0_le_m
      have hδ'_δ : δ' ≤ δ_strip j := hδ'_m.trans (min_le_left _ _)
      have hs_m : |s| ≤ 1 + min (δ_strip j) ((disc j).r_top / 8) := by linarith
      have ht_m : |t| ≤ min (δ_strip j) ((disc j).r_top / 8) := ht.trans hδ'_m
      have hu_cb : φ_G j (WithLp.toLp 2 ![t, s]) ∈ Metric.closedBall (0 : Euc 2) 1 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (hφG_ball j ⟨WithLp.toLp 2 ![t, s], ⟨by change |t| ≤ δ_strip j; exact ht.trans hδ'_δ,
            by change |s| ≤ 1 + δ_strip j; linarith⟩, rfl⟩))
      let uc : ClosedD2 := ⟨φ_G j (WithLp.toLp 2 ![t, s]), hu_cb⟩
      have hΦ := hΦ'_sheetG j t s hs_m ht_m
      rw [discCoreMap4D_eq_core _ uc] at hΦ
      exact hδG uc ⟨i, hij, p, hp, hEq.trans hΦ⟩ t s (by linarith [min_le_right δ_F δ_G]) (ht.trans (min_le_right _ _)) rfl
  choose δ_strip' hδ'0 hδ'_lt hδ'_le_m hFstrip_disj hGstrip_ne_disj using hδ_shrink
  -- Assemble all post-loop fields!
  refine ⟨topCap0', uPos', uNeg', φ_G', δ_strip', hfr'_eq, hcr'_eq, hopen'_eq, hdp'_fin,
    fun i => by rw [hcore'_apply, hmapD_inv_mapD]; exact hHitPos i,
    fun i => by rw [hcore'_apply, hmapD_inv_mapD]; exact hHitNeg i,
    fun i => by
      rw [hsign' (topIdx i) _ _ _ (huPos'_lt_quarter i), hsign' (topIdx i) _ _ _ (huNeg'_lt_quarter i)]
      change manifoldTransverseSign4D P.orient _ _ ((φ_h (topIdx i)).symm (φ_h (topIdx i) (uPos i).1)) _ =
        - manifoldTransverseSign4D P.orient _ _ ((φ_h (topIdx i)).symm (φ_h (topIdx i) (uNeg i).1)) _
      rw [(φ_h (topIdx i)).symm_apply_apply, (φ_h (topIdx i)).symm_apply_apply]
      exact hOppSign i,
    fun k t u v hEq => by
      rw [hcore'_apply] at hEq
      obtain ⟨i, rfl, rfl, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩ := hCoverHits k t (mapD_inv t u) v hEq
      · exact ⟨i, rfl, rfl, Or.inl ⟨by rw [← hmapD_mapD_inv (topIdx i) u, hu], hv⟩⟩
      · exact ⟨i, rfl, rfl, Or.inr ⟨by rw [← hmapD_mapD_inv (topIdx i) u, hu], hv⟩⟩,
    fun i => (hφh_cd (topIdx i)).comp (hφG_cd i),
    fun i => (hφG_inv i).comp (hψh_cd (topIdx i)),
    fun i => ⟨hδ'0 i, hδ'_lt i, hδ'_le_m i⟩,
    fun i => ⟨by change φ_h (topIdx i) (φ_G i (WithLp.toLp 2 ![0, 1])) = φ_h (topIdx i) (uPos i).1; rw [(hφG_pts i).1],
      by change φ_h (topIdx i) (φ_G i (WithLp.toLp 2 ![0, -1])) = φ_h (topIdx i) (uNeg i).1; rw [(hφG_pts i).2]⟩,
    fun i => (Set.image_mono (f := φ_F i)
      (s := {p : Euc 2 | |p 0| ≤ 1 + δ_strip' i ∧ |p 1| ≤ δ_strip' i})
      (t := {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i})
      fun p hp => ⟨by linarith [hp.1, (hδ'_le_m i).trans (min_le_left _ _)],
        hp.2.trans ((hδ'_le_m i).trans (min_le_left _ _))⟩).trans (hφF_ball i),
    fun i => by
      rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
      have hqG : φ_G i q ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
        hφG_ball i ⟨q, ⟨hq0.trans ((hδ'_le_m i).trans (min_le_left _ _)),
          by linarith [(hδ'_le_m i).trans (min_le_left _ _)]⟩, rfl⟩
      have hnormG : ‖φ_G i q‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hqG
      have hleR : ‖φ_G i q‖ ≤ R_t (topIdx i) := hnormG.le.trans (hRt_gt (topIdx i)).le
      have hlt : ‖φ_h (topIdx i) (φ_G i q)‖ < 1 / 2 :=
        hψh_pull (topIdx i) (φ_h (topIdx i) (φ_G i q)) (by rwa [(φ_h (topIdx i)).symm_apply_apply])
      simpa [φ_G', Metric.mem_ball, dist_zero_right] using hlt,
    fun i s t hs ht => hΦ'_sheetF i s t (by linarith [hδ'_le_m i]) (ht.trans (hδ'_le_m i)),
    fun i t s hs ht => by
      rw [hΦ'_sheetG i t s (by linarith [hδ'_le_m i]) (ht.trans (hδ'_le_m i)), hcore'_eq (topIdx i)]
      change _ = discCoreMap4D (topCap0 (topIdx i)).disc ((φ_h (topIdx i)).symm (φ_h (topIdx i) (φ_G i (WithLp.toLp 2 ![t, s]))))
      rw [(φ_h (topIdx i)).symm_apply_apply],
    fun i k v s t hs ht hEq => hF_strip_clean i k v s t (by linarith [hδ'_le_m i]) (ht.trans (hδ'_le_m i)) hEq,
    fun i u t s hs ht hEq => by
      rw [hcore'_apply] at hEq
      have h1 := hG_strip_clean i (mapD_inv (topIdx i) u) t s (by linarith [hδ'_le_m i]) (ht.trans (hδ'_le_m i)) hEq
      change (φ_h (topIdx i)).symm u.1 = φ_G i (WithLp.toLp 2 ![t, s]) at h1
      change u.1 = φ_h (topIdx i) (φ_G i (WithLp.toLp 2 ![t, s]))
      rw [← h1, (φ_h (topIdx i)).apply_symm_apply],
    fun i t => by
      let mapPair : Euc 2 × ClosedD2 → Euc 2 × ClosedD2 := fun pu => (pu.1, mapD t pu.2)
      refine ((hDisc_fin_top i t).image mapPair).subset fun pu hpu => ?_
      refine ⟨(pu.1, mapD_inv t pu.2), ⟨hpu.1, by rw [← hcore'_apply]; exact hpu.2⟩, ?_⟩
      exact Prod.ext rfl (hmapD_mapD_inv t pu.2),
    fun i t p u hp hEq => by
      rw [hcore'_apply] at hEq
      have hR_le : ‖(mapD_inv t u : Euc 2)‖ ≤ R_t t := hRt_bd t (mapD_inv t u) ⟨i, p, hp, hEq⟩
      have hu_half : ‖(u : Euc 2)‖ < 1 / 2 := hψh_pull t u.1 hR_le
      have htr_orig := hDisc_transv_top_raw i t p (mapD_inv t u) hp hEq
      have htr_new : IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (topCap0' t).disc) p u.1 := by
        -- Transfer transversality from `discCoreMap4D (topCap0 t).disc` at `(φ_h t).symm u.1` via `φ_h t`:
        have htr' := stage3_transverse_transfer_right (h := φ_h t)
          (show φ_h t ((φ_h t).symm u.1) = u.1 from (φ_h t).apply_symm_apply u.1)
          ((hφh_cd t).differentiable (by simp) ((φ_h t).symm u.1))
          (by
            have hL : (φ_h t).symm ∘ (φ_h t) = id := funext (φ_h t).symm_apply_apply
            have hR : (φ_h t) ∘ (φ_h t).symm = id := funext (φ_h t).apply_symm_apply
            have hd1 := (hφh_cd t).differentiable (by simp) ((φ_h t).symm u.1)
            have hd2 := (hψh_cd t).differentiable (by simp) u.1
            have hc1 := ((by rw [(φ_h t).apply_symm_apply]; exact hd2 : DifferentiableAt ℝ (φ_h t).symm (φ_h t ((φ_h t).symm u.1))).hasFDerivAt.comp _ hd1.hasFDerivAt).fderiv
            rw [hL, fderiv_id] at hc1
            have hc2 := (hd1.hasFDerivAt.comp u.1 hd2.hasFDerivAt).fderiv
            rw [hR, fderiv_id] at hc2
            exact ⟨fun a b hab => by
              have ha := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T a) hc1
              have hb := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T b) hc1
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
              rw [ha, hb, hab],
              fun w => ⟨fderiv ℝ (φ_h t).symm u.1 w, by
                have hw := congrArg (fun T : Euc 2 →L[ℝ] Euc 2 => T w) hc2
                simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hw.symm⟩⟩)
          (swarmW03_contMDiff_discCoreMap4D (topCap0' t).disc).contMDiffAt
          (Filter.Eventually.of_forall fun v => by
            change discCoreMap4D (topCap0 t).disc v = discCoreMap4D (topCap0' t).disc (φ_h t v)
            rw [hcore'_eq t, Function.comp_apply, (φ_h t).symm_apply_apply])
          htr_orig
        exact htr'
      exact ⟨hu_half, htr_new⟩,
    fun i t p u hp hEq u' hu' => by
      rw [hcore'_apply] at hEq hu'
      have h1 := hDisc_top_no_dp_top_raw i t p (mapD_inv t u) hp hEq (mapD_inv t u') hu'
      exact Subtype.ext ((φ_h t).symm.injective (congrArg Subtype.val h1)),
    fun i j => hFstrip_disj j i,
    fun i p hp s hs => hDisc_off_Garc i i p hp s (by linarith [hδ'_le_m i]),
    fun i j hij => hGstrip_ne_disj j i hij⟩

end StepDHelpers

#print axioms v6attack_stepD_obs_and_lf_4d
#print axioms v6attack_stepD_idx_lf_shells_4d
#print axioms v6attack_stepD_postloop_compress_and_shrink_4d

end Poincare4DModern.Core
