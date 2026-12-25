import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02A_BasisBCorridorAndTinySlide4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.1` / `Sub3.2` Step C Helper — Module 02B: Globally `b_A ∪ b_B`-Clear Second Spheres
(`BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D`)

Upgrades `V0_01`'s unconditional second-sphere factory (`V0SecondSphereFamilyForeignBase`) using
**ZERO** extra hypotheses beyond `V0Round1WitnessV2` and **ZERO** changes to locked `V0_01B`, so
that EVERY second sphere `S'_m` is **100% globally disjoint from `⋃ k, b_A k ∪ b_B k`**:
```
∀ m k : Qv.Q.S.κ,
  Disjoint (Set.range (S'.sphere m).core)
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
     Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)
```

This eliminates the hidden latitude-circle obstruction `v0Scale1 δ '' exactNeck ∩ b_B l` in `Sub3.2`
Step C cleanly:
1. Passes `Z_ns := exactNeckAndSlab Qv m ∪ v0AllCapBdy Qv` into `exists_capB_twoStep_slabThin`
   (valid directly from `W.validMB.hInner_clear_neckSlab m m` + `W.hMB_inner_clear_capBdy m`).
2. Picks `η_0 ∈ (0, 1/4]` so `C_m.scaledEmbed '' v0BdyClosedThick η_0` avoids
   `Z_ext ∪ Set.range (Qv.Q.S.whitney m).core ∪ stage3WhitneyObstacle ∪ A_in` (valid because
   `v0ModelBdySlab ⊆ v0ModelOuterSlab ⊆ exactNeckAndSlab Qv m`).
3. Applies `Ψ_ang` (chart-lifted `v0_exists_tinyBdySlide_diffeo` from `V0_02A`) after `Ψ_δ`:
   - fixes `Z_ext`, `whitney m .core`, `stage3WhitneyObstacle`, and `Ψ_δ '' A_in` pointwise;
   - clears `v0ModelNeckAndSlab` off `v0ModelNeckAndSlab ∪ b_A m ∪ b_B m` by `v0_exists_tinyBdySlide_diffeo`
     and off foreign `b_A k ∪ b_B k` (`k ≠ m`) by `hCorner_pw`;
   - preserves `‖euc4SndCLM‖ < 63/128` on `{1/2 - r₀ ≤ ‖u‖ < 1/2}`, giving `cliffRhoSq > cliffR0 ^ 2`
     and hence clearing ALL `b_A k ∪ b_B k` via `v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Closedness of `v0AllCapBdy`, `v0ModelBdySlab` Thickenings & Chart-Lifted `φ_ang` -/

section V0CapBdyAndLiftHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Union of all Stage-3 attaching boundaries `b_A k ∪ b_B k` across all `k : Qv.Q.S.κ`. -/
def v0AllCapBdy
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ k : Qv.Q.S.κ,
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map

lemma v0AllCapBdy_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (v0AllCapBdy Qv) := by
  have hAtt_cpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  refine (Qv.Q.transverse_lf.subset fun m => Set.union_subset
      (((Qv.Q.transverseSurface m).body.basisA_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))
      (((Qv.Q.transverseSurface m).body.basisB_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))).isClosed_iUnion
        fun m => ?_
  exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).isEmbedding.continuous).isClosed.union
    (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed

lemma v0ModelBdySlab_nonempty : v0ModelBdySlab.Nonempty := by
  let u0 : ClosedD2 := ⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩
  let w0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨swarmModelMeridianB.framing (u0, w0), (u0, w0), ⟨by simp [u0, norm_torusBaseE0], rfl⟩, rfl⟩

lemma v0ModelBdySlab_norm_lt {z : Euc4} (hz : z ∈ v0ModelBdySlab) :
    ‖z‖ < 3 / 2 := by
  rcases hz with ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have hf := SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2
  have hs := v0ModelMeridianB_w1Zero_snd_norm p hp2
  rw [hp1, mul_one] at hs
  have hsq := v0_euc4_norm_sq_split (swarmModelMeridianB.framing p)
  rw [hf, hs] at hsq
  nlinarith [norm_nonneg (swarmModelMeridianB.framing p)]

/-- Closed `η`-thickening `{z : Euc4 | infDist z v0ModelBdySlab ≤ η}` of compact `v0ModelBdySlab`. -/
def v0BdyClosedThick (η : ℝ) : Set Euc4 :=
  {z : Euc4 | Metric.infDist z v0ModelBdySlab ≤ η}

lemma v0BdyClosedThick_isClosed (η : ℝ) : IsClosed (v0BdyClosedThick η) :=
  isClosed_le (Metric.continuous_infDist_pt v0ModelBdySlab) continuous_const

lemma v0ModelBdySlab_thickening_subset_closedThick (η : ℝ) :
    Metric.thickening η v0ModelBdySlab ⊆ v0BdyClosedThick η := by
  intro z hz
  rcases Metric.mem_thickening_iff.mp hz with ⟨y, hy, hdist⟩
  exact (Metric.infDist_le_dist_of_mem hy).trans hdist.le

lemma v0BdyClosedThick_subset_closedBall2 {η : ℝ} (hη : η ≤ 1 / 4) :
    v0BdyClosedThick η ⊆ Metric.closedBall (0 : Euc4) 2 := by
  intro z hz
  obtain ⟨y, hy, hdist⟩ := isCompact_v0ModelBdySlab.exists_infDist_eq_dist v0ModelBdySlab_nonempty z
  have hy_lt : ‖y‖ < 3 / 2 := v0ModelBdySlab_norm_lt hy
  have hzy : dist z y ≤ η := hdist ▸ hz
  rw [mem_closedBall_zero_iff]
  have htri : ‖z‖ ≤ ‖y‖ + dist z y := by
    have h := norm_add_le y (z - y)
    rw [add_sub_cancel] at h
    simpa [dist_eq_norm] using h
  linarith

lemma v0BdyClosedThick_isCompact {η : ℝ} (hη : η ≤ 1 / 4) :
    IsCompact (v0BdyClosedThick η) :=
  (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
    (v0BdyClosedThick_isClosed η) (v0BdyClosedThick_subset_closedBall2 hη)

omit [SecondCountableTopology M] in
/-- Any closed set `Z ⊆ M` disjoint from `C.scaledEmbed '' v0ModelBdySlab` stays disjoint from
`C.scaledEmbed '' v0BdyClosedThick η_Z` for some `η_Z ∈ (0, 1/4]`. -/
lemma v0_exists_bdySlab_closedThick_avoids_closed
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {Z : Set M} (hZ_cl : IsClosed Z) (hDisj : Disjoint (C.scaledEmbed '' v0ModelBdySlab) Z) :
    ∃ η_Z : ℝ, 0 < η_Z ∧ η_Z ≤ 1 / 4 ∧
      Disjoint (C.scaledEmbed '' v0BdyClosedThick η_Z) Z := by
  let S_bad : Set Euc4 := Metric.closedBall (0 : Euc4) 2 ∩ C.scaledEmbed ⁻¹' Z
  have hcont2 : ContinuousOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 2) :=
    (C.scaledEmbed_continuousOn hR.le).mono (Metric.closedBall_subset_closedBall (by norm_num))
  have hSbad_cl : IsClosed S_bad :=
    hcont2.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hZ_cl
  have hSbad_cpt : IsCompact S_bad :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hSbad_cl (fun _ h => h.1)
  by_cases hne : S_bad.Nonempty
  · obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
      hSbad_cpt.exists_isMinOn hne (Metric.continuous_infDist_pt v0ModelBdySlab).continuousOn
    obtain ⟨y_min, hy_min_mem, hdist_eq⟩ :=
      isCompact_v0ModelBdySlab.exists_infDist_eq_dist v0ModelBdySlab_nonempty z_min
    have hd_pos : 0 < Metric.infDist z_min v0ModelBdySlab := by
      rw [hdist_eq]
      refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
      have hzy : z_min = y_min := dist_eq_zero.mp h0.symm
      exact Set.disjoint_left.mp hDisj ⟨y_min, hy_min_mem, rfl⟩ (hzy ▸ hz_min_mem.2)
    refine ⟨min (1 / 4) (Metric.infDist z_min v0ModelBdySlab / 2),
      lt_min (by norm_num) (half_pos hd_pos), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz_th, rfl⟩ hzZ
    have hz_b2 : z ∈ Metric.closedBall (0 : Euc4) 2 :=
      v0BdyClosedThick_subset_closedBall2 (min_le_left _ _) hz_th
    have hge : Metric.infDist z_min v0ModelBdySlab ≤ Metric.infDist z v0ModelBdySlab :=
      hz_min ⟨hz_b2, hzZ⟩
    have hle : Metric.infDist z v0ModelBdySlab ≤ Metric.infDist z_min v0ModelBdySlab / 2 :=
      le_trans hz_th (min_le_right _ _)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 4, by norm_num, le_rfl, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz_th, rfl⟩ hzZ
    have hmem : z ∈ S_bad := ⟨v0BdyClosedThick_subset_closedBall2 le_rfl hz_th, hzZ⟩
    rw [hne] at hmem; exact hmem

omit [SecondCountableTopology M] in
/-- Lift a `v0ModelBdySlab`-supported `SmoothEucDiffeo 4` (`φ_ang`) through `C : SmoothChart4D M K`
to a global `SmoothDiffeo4D M` fixing everything outside `C.scaledEmbed '' Metric.thickening η_0 v0ModelBdySlab`. -/
lemma v0_lift_tinyBdySlide_diffeo
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {η_0 : ℝ} (φ_ang : SmoothEucDiffeo 4)
    (hφ_thick : ∀ z : Euc4, z ∉ Metric.thickening η_0 v0ModelBdySlab → φ_ang.toEquiv z = z)
    (hφ_ball2 : ∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → φ_ang.toEquiv z = z) :
    ∃ Ψ_ang : SmoothDiffeo4D M,
      (∀ z ∈ Metric.closedBall (0 : Euc4) 3,
        Ψ_ang (C.scaledEmbed z) = C.scaledEmbed (φ_ang.toEquiv z)) ∧
      (∀ x : M, x ∉ C.scaledEmbed '' Metric.thickening η_0 v0ModelBdySlab → Ψ_ang x = x) := by
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR
  have hΦ_inj : Set.InjOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall
  have hBK : Metric.ball (0 : Euc4) 3 ⊆ Metric.closedBall (0 : Euc4) 3 := Metric.ball_subset_closedBall
  have hKU : Metric.closedBall (0 : Euc4) 3 ⊆ Metric.ball (0 : Euc4) 4 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hφ_id : ∀ z : Euc4, z ∉ Metric.ball (0 : Euc4) 3 → φ_ang.toEquiv z = z := fun z hz =>
    hφ_ball2 z (by
      have hge : (3 : ℝ) ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)
      linarith)
  obtain ⟨Ψ_ang, hΨ_K, hΨ_out, -⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported (Φ := C.scaledEmbed)
      Metric.isOpen_ball Metric.isOpen_ball
      (isCompact_closedBall (0 : Euc4) 3) hBK hKU ch.smooth_on ch.regular hΦ_inj φ_ang hφ_id
  refine ⟨Ψ_ang, hΨ_K, fun x hx => ?_⟩
  by_cases hx3 : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 3
  · rcases hx3 with ⟨z, hz, rfl⟩
    have hz_not : z ∉ Metric.thickening η_0 v0ModelBdySlab := fun hth => hx ⟨z, hth, rfl⟩
    rw [hΨ_K z (hBK hz), hφ_thick z hz_not]
  · exact hΨ_out x hx3

omit [SecondCountableTopology M] in
/-- Any `SmoothDiffeo4D M` fixing `Z` pointwise preserves disjointness from `Z`. -/
lemma v0_diffeo_disj_of_fix (Ψ : SmoothDiffeo4D M) {A Z : Set M}
    (hDisj : Disjoint A Z) (hFix : ∀ z ∈ Z, Ψ z = z) :
    Disjoint (Ψ '' A) Z := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, haA, rfl⟩ hz
  have ha_eq : a = Ψ a := Ψ.toHomeomorph.injective (hFix (Ψ a) hz).symm
  exact Set.disjoint_left.mp hDisj haA (ha_eq ▸ hz)

end V0CapBdyAndLiftHelpers

/-! ## Section 2: Globally `b_A ∪ b_B`-Clear Single-Sphere Builder -/

section V0CapBdyClearSingleSphere

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Globally `b_A ∪ b_B`-Clear Single Second-Sphere Builder (`v0_exists_secondSphere_capBdy_clear_one`)**:
Strengthens `v0_exists_secondSphere_one` (`V0_01`) using ONLY `hMB_inner_clear_capBdy` (already a
field of `V0Round1WitnessV2`), additionally guaranteeing global disjointness of `Set.range S_fin.core`
from ALL Stage-3 attaching boundaries `b_A k ∪ b_B k` (`∀ k : Qv.Q.S.κ`)! -/
theorem v0_exists_secondSphere_capBdy_clear_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k).chart.imgBall (Qv.Q.cornerChart l).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (validMB : V0ValidCapBV2 Qv hLift (extra05_r1CapRadius η_fill) M_B)
    (hTor_clear_exact : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (hS2Body_clear_exact : ∀ k l j,
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)))
    (m : Qv.Q.S.κ)
    (hMB_inner_clear_capBdy : ∀ k : Qv.Q.S.κ,
      Disjoint ((M_B m).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (Z_extra_m : Set M) (hZex_cl : IsClosed Z_extra_m)
    (hZex_MB : Disjoint (Set.range (M_B m).disc.core) Z_extra_m)
    (hZex_NS : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) Z_extra_m) :
    ∃ (S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (x_hit : ClosedD2),
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
        (Set.range S_fin.framing) ∧
      (∀ l j, Disjoint (Set.range S_fin.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ l, m ≠ l → Disjoint (Set.range S_fin.core) (Set.range (Qv.Q.S.whitney l).core)) ∧
      (∀ l j, Disjoint (Set.range S_fin.core)
        ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)) ∧
      (∀ k, Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      (∀ l, Disjoint (Set.range S_fin.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      Disjoint (Set.range S_fin.core) Z_extra_m ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range S_fin.core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) ∧
      (x_hit : Euc 2) ∈ OpenD2 ∧
      ‖(x_hit : Euc 2)‖ < 1 / 2 ∧
      (∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖(x_hit : Euc 2) - (S1.C m).u j‖) ∧
      S_fin.core swarmContractionHitPole = (Qv.Q.S.whitney m).core x_hit ∧
      S_fin.core swarmContractionHitPole ∈ S1.B.swarmRetainedBase S1.ρ m ∧
      (∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
        y = swarmContractionHitPole) ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
        (sphereLocalCoreMap4D S_fin swarmContractionHitPole)
        x_hit.1 (sphereLocalCoord4D swarmContractionHitPole) ≠ 0 := by
  let C := (Qv.Q.cornerChart m).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart m).scale_four
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Assemble closed external obstacles `Z_ext` and `Z_ns_m := exactNeckAndSlab Qv m ∪ v0AllCapBdy Qv`.
  have hObs := SwarmV5.swarm_twoRound_candidate_grope_lf_and_closed S1 S2_r1
    (fun k j => (S2_r1.GA k j).childA) (fun k j => (S2_r1.GA k j).childB)
    (fun k j => (S2_r1.GB k j).childA) (fun k j => (S2_r1.GB k j).childB)
    (fun k j => S2_r1.branchSmall k (.inl j)) (fun k j => S2_r1.branchSmall k (.inr j))
  let Z_col : Set M := ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap
  let Z_w_for : Set M := ⋃ l : {l : Qv.Q.S.κ // l ≠ m}, Set.range (Qv.Q.S.whitney l.1).core
  let Z_tor : Set M := ⋃ l, ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D
  let Z_s2b : Set M := ⋃ l, (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier)
  let Z_ns_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m}, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k.1
  let Z_ext : Set M := (Z_col ∪ Z_w_for) ∪ (Z_tor ∪ Z_s2b) ∪ (Z_ns_for ∪ Z_extra_m)
  have hZwfor_cl : IsClosed Z_w_for := by
    have hlf : LocallyFinite (fun l : {l : Qv.Q.S.κ // l ≠ m} => Set.range (Qv.Q.S.whitney l.1).core) :=
      (Qv.Q.S.whitney_lf.comp_injective Subtype.val_injective).subset fun l =>
        (Qv.Q.S.whitney l.1).range_core_subset
    exact hlf.isClosed_iUnion fun l => (isCompact_range (Qv.Q.S.whitney l.1).core.continuous).isClosed
  have hNS_eq_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k =
        (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨z, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hModelNS_cpt : IsCompact v0ModelNeckAndSlab := by
    have hne_cl : IsClosed (swarmContractionNeck : Set SphereS2) :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const
    have hNeck_cpt : IsCompact v0ModelExactNeck :=
      hne_cl.isCompact.image ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const))
    have hsl_cl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    have hSlab_cpt : IsCompact v0ModelOuterSlab :=
      hsl_cl.isCompact.image swarmModelMeridianB.framing.continuous
    exact hNeck_cpt.union hSlab_cpt
  have hNS_cpt (k : Qv.Q.S.κ) : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    rw [hNS_eq_img k]
    exact hModelNS_cpt.image_of_continuousOn
      (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelNeckAndSlab_subset_ball2 hz)))
  have hNS_sub_img (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rw [hNS_eq_img k]
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v0ModelNeckAndSlab_subset_ball2 hz)), rfl⟩
  have hZnsfor_cl : IsClosed Z_ns_for := by
    have hlf : LocallyFinite (fun k : {k : Qv.Q.S.κ // k ≠ m} =>
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k.1) :=
      (Qv.swarm_corner_balls_lf.comp_injective (Subtype.val_injective (p := fun k => k ≠ m))).subset
        fun k => hNS_sub_img k.1
    exact hlf.isClosed_iUnion fun k => (hNS_cpt k.1).isClosed
  have hZext_cl : IsClosed Z_ext :=
    (((SwarmV5.swarm_twoRound_isClosed_allOuterCollars Qv).union hZwfor_cl).union
      (hObs.2.2.1.union hObs.2.2.2.1)).union (hZnsfor_cl.union hZex_cl)
  let Z_ns_m : Set M := SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ v0AllCapBdy Qv
  have hZns_m_cl : IsClosed Z_ns_m := (hNS_cpt m).isClosed.union (v0AllCapBdy_isClosed Qv)
  have hHalfSlab_eq : (M_B m).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} =
      C.scaledEmbed '' v0ModelOuterSlab := by
    ext x; constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, (validMB.hCollar m p hp.1).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, validMB.hCollar m p hp.1⟩
  have hNS_disj_Zext : Disjoint (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right ?_ hZex_NS)
    · refine disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun x hx hCol => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have hmem_car : C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
            Qv.swarmClosedTorusCarrier m := by
          have h1 := v0ModelExactNeck_fst_snd hu
          have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
            have hr1b := swarmR1_bounds (u.1 2)
            unfold cliffRhoSq cliffR0
            rw [h1.2.1, h1.2.2.1]
            have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
            have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith
          rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
          · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hD, rfl⟩
          · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq m p, hp]
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m l) hmem_car hCol
      · have hSlab' : x ∈ (M_B m).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)
        exact Set.disjoint_left.mp h1 (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))
    · refine disjoint_iUnion_right.mpr fun ⟨l, hlm⟩ => Set.disjoint_left.mpr fun x hx hW => ?_
      rcases hx with ⟨u, hu, rfl⟩ | hSlab
      · have hmem_car : C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ∈
            Qv.swarmClosedTorusCarrier m := by
          have h1 := v0ModelExactNeck_fst_snd hu
          have hrho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (u.1, 0)) ≤ cliffR0 ^ 2 := by
            have hr1b := swarmR1_bounds (u.1 2)
            unfold cliffRhoSq cliffR0
            rw [h1.2.1, h1.2.2.1]
            have hA : (1 - swarmR1 (u.1 2)) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1b.1, hr1b.2]
            have hB : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [h1.2.2.2.1, h1.2.2.2.2.1]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith
          rcases cliffRhoSq_le_mem_stage_union_puncture hrho with hD | ⟨p, hp⟩
          · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hD, rfl⟩
          · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq m p, hp]
        exact Set.disjoint_left.mp
          (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hlm.symm) hmem_car hW
      · have hSlab' : x ∈ (M_B m).disc.framing ''
            {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
          rw [hHalfSlab_eq]; exact hSlab
        have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)
        exact Set.disjoint_left.mp h1 (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
            (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (fun _ hp => hp.1) hSlab') (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j => (hTorNS m l j).symm
    · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).1.mono_right (extra05_neckSlab_sub_exactDualCore Qv m (M_B m) (validMB.hCollar m))).symm)
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).2.mono_right (extra05_neckSlab_sub_exactDualCore Qv m (M_B m) (validMB.hCollar m))).symm)
    · exact disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ =>
        (hCorner_pw hkm.symm).mono (hNS_sub_img m) (hNS_sub_img k)
  have hMB_core_disj_Zext : Disjoint (Set.range (M_B m).disc.core) Z_ext := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_))
      (Disjoint.union_right ?_ hZex_MB)
    · exact disjoint_iUnion_right.mpr (validMB.hOuterCollarCore m)
    · exact disjoint_iUnion_right.mpr fun l => validMB.hWhitneyCore m l.1
    · exact disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun j =>
        ((hTor_clear_exact m l j).mono_right Set.subset_union_right).symm
    · exact disjoint_iUnion_right.mpr fun l => Disjoint.union_right
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).1.mono_right Set.subset_union_right).symm)
        (disjoint_iUnion_right.mpr fun j =>
          ((hS2Body_clear_exact m l j).2.mono_right Set.subset_union_right).symm)
    · refine disjoint_iUnion_right.mpr fun ⟨k, hkm⟩ => Set.disjoint_left.mpr fun x ⟨u, hu⟩ hk => ?_
      by_cases hu_half : ‖(u : Euc 2)‖ < 1 / 2
      · exact Set.disjoint_left.mp (validMB.hInner_clear_neckSlab m k) ⟨u, hu_half, hu⟩ hk
      · have hslab : x ∈ C.scaledEmbed '' v0ModelOuterSlab := by
          rw [← hHalfSlab_eq]
          exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨not_lt.mp hu_half, rfl⟩, hu⟩
        exact Set.disjoint_left.mp (hCorner_pw hkm.symm)
          (hNS_sub_img m (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right hslab))
          (hNS_sub_img k hk)
  let Z_ext_sheets : Set M := Z_ext ∪ Set.range (Qv.Q.S.whitney m).core
  have hZextS_cl : IsClosed Z_ext_sheets :=
    hZext_cl.union (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
  have hSlab_disj_ZextS : Disjoint ((M_B m).disc.framing ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) Z_ext_sheets := by
    refine Disjoint.union_right (by
      rw [hHalfSlab_eq]
      exact hNS_disj_Zext.mono_left (by rw [hNS_eq_img m]; exact Set.image_mono Set.subset_union_right)) ?_
    have h1 := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv m (M_B m) (validMB.hCollar m)
    exact (h1.mono_left (Set.image_mono (s := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
        (t := {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) fun _ hp => hp.1)).mono_right fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)
  have hCore_disj_ZextS : Disjoint (Set.range (M_B m).disc.core) Z_ext_sheets :=
    Disjoint.union_right hMB_core_disj_Zext (validMB.hWhitneyCore m m)
  have hInner_disj_Zns : Disjoint ((M_B m).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z_ns_m :=
    Disjoint.union_right (validMB.hInner_clear_neckSlab m m)
      (disjoint_iUnion_right.mpr hMB_inner_clear_capBdy)
  -- Step 2: Two-step slab-preserving thinning of `M_B m` clearing `Z_ns_m := exactNeckAndSlab Qv m ∪ v0AllCapBdy Qv`!
  obtain ⟨M_B_thin, r₀, hr₀_pos, hr₀_lt, hThin_collar, hThin_sub, hThin_ext, hThin_ns_in, hThin_snd_collar⟩ :=
    exists_capB_twoStep_slabThin C hR4 (M_B m) (validMB.hCollar m)
      hZextS_cl hZns_m_cl hSlab_disj_ZextS hCore_disj_ZextS hInner_disj_Zns
  -- Step 3: Exact-neck contraction sphere `D_m` at `η_sph := extra05_r2WhitRadius η_fill`!
  have hChart_small : ∀ t : HalfLine,
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (extra05_r2WhitRadius η_fill) 3 (by omega) t := fun t =>
    (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
      ((extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((extra05_r1PreSlab_le_r1SlabClear η_fill t).trans
            ((extra05_r1SlabClear_le_r1Whit η_fill t).trans
              (extra05_r1Whit_le_r1Cap η_fill t)))))
  obtain ⟨D_m, hDm_neck, hDm_cap, hDm_core_eq⟩ :=
    SwarmV5.exists_swarmRound2_exact_contraction_of_capB Qv hLift m M_B_thin hThin_collar
      (fun s l => (hThin_ext s).mono_right fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩)))))
      (fun s l => (hThin_ext s).mono_right fun _ hy => by
        by_cases hlm : l = m
        · subst hlm; exact Or.inr hy
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hlm⟩, hy⟩)))))
      ((validMB.hSmall m).mono hThin_sub) hChart_small
  have hDm_core_mem : ∀ x ∈ Set.range D_m.sphere.core,
      (∃ u ∈ swarmContractionNeck,
        C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
      (∃ (s : Bool) (u : ClosedD2), M_B_thin.disc.framing (u, swarmContractionOffset s) = x) := by
    intro x hx
    rw [hDm_core_eq] at hx
    rcases hx with (⟨u, hu, hEq⟩ | ⟨u, hEq⟩) | ⟨u, hEq⟩
    · exact Or.inl ⟨u, hu, hEq⟩
    · exact Or.inr ⟨true, u, hEq⟩
    · exact Or.inr ⟨false, u, hEq⟩
  have hDm_core_sub_star : Set.range D_m.sphere.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    intro x hx
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Or.inl (hNS_sub_img m (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩))
    · exact Or.inr (hThin_sub ⟨(u, swarmContractionOffset s), rfl⟩)
  have hDm_disj_Zext : Disjoint (Set.range D_m.sphere.core) Z_ext := by
    rw [Set.disjoint_left]; intro x hx hz
    rcases hDm_core_mem x hx with ⟨u, hu, rfl⟩ | ⟨s, u, rfl⟩
    · exact Set.disjoint_left.mp hNS_disj_Zext
        (by rw [hNS_eq_img m]; exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩) hz
    · exact Set.disjoint_left.mp (hThin_ext s) ⟨u, rfl⟩ (Or.inl hz)
  -- Step 4: Inner-sheet compactum `A_in` and `η_0 > 0` isolating `v0ModelBdySlab` from ALL obstacles + `A_in`!
  let A_in : Set M := ⋃ s : Bool, (fun u : ClosedD2 => M_B_thin.disc.framing (u, swarmContractionOffset s)) ''
    {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀}
  have hAin_cpt : IsCompact A_in := by
    refine isCompact_iUnion fun s => ?_
    have hcl : IsClosed {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀} :=
      isClosed_le continuous_subtype_val.norm continuous_const
    exact hcl.isCompact.image
      (M_B_thin.disc.framing.continuous.comp (continuous_id.prodMk continuous_const))
  have hAin_disj_ns : Disjoint A_in Z_ns_m := by
    refine disjoint_iUnion_left.mpr fun s => Set.disjoint_left.mpr fun x ⟨u, hu, hEq⟩ hns => ?_
    dsimp only at hEq; rw [← hEq] at hns
    exact hThin_ns_in s u hu hns
  let Z_bdy_avoid : Set M := Z_ext_sheets ∪ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ A_in)
  have hZbdy_cl : IsClosed Z_bdy_avoid :=
    hZextS_cl.union (Qv.Q.S.isClosed_obstacleW.union hAin_cpt.isClosed)
  have hBdySlab_sub_outer : C.scaledEmbed '' v0ModelBdySlab ⊆
      (M_B m).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
    rw [hHalfSlab_eq]; exact Set.image_mono v0ModelBdySlab_subset_outerSlab
  have hBdySlab_disj_avoid : Disjoint (C.scaledEmbed '' v0ModelBdySlab) Z_bdy_avoid := by
    refine Disjoint.union_right (hSlab_disj_ZextS.mono_left hBdySlab_sub_outer)
      (Disjoint.union_right ?_ ?_)
    · exact (M_B m).disc.disjoint_K.mono_left
        (hBdySlab_sub_outer.trans (Set.image_subset_range _ _))
    · exact (hAin_disj_ns.symm).mono
        (by
          refine Set.Subset.trans ?_ Set.subset_union_left
          rw [hNS_eq_img m]; exact Set.image_mono v0ModelBdySlab_subset_neckAndSlab)
        Subset.rfl
  obtain ⟨η_0, hη0_pos, hη0_le, hη0_clear⟩ :=
    v0_exists_bdySlab_closedThick_avoids_closed C hR4 hZbdy_cl hBdySlab_disj_avoid
  let K_bdy_cl : Set M := C.scaledEmbed '' v0BdyClosedThick η_0
  have hKbdy_cl : IsClosed K_bdy_cl :=
    ((v0BdyClosedThick_isCompact hη0_le).image_of_continuousOn
      ((C.scaledEmbed_continuousOn hR4.le).mono
        ((v0BdyClosedThick_subset_closedBall2 hη0_le).trans
          (Metric.closedBall_subset_closedBall (by norm_num))))).isClosed
  have hAin_disj_Kbdy : Disjoint A_in K_bdy_cl :=
    (hη0_clear.mono_right fun _ ha => Or.inr (Or.inr ha)).symm
  -- Step 5: Compact `δ > 0` thresholds!
  obtain ⟨δ_diffeo, hδd_pos, hδd_le1, hδd_mk⟩ := exists_v0Scale1_diffeo_thresh
  obtain ⟨δ_ext, hδext_pos, _, hδext_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
    (isCompact_range D_m.sphere.core.continuous) hZext_cl hDm_disj_Zext
  obtain ⟨δ_obs, hδobs_pos, _, hδobs_clear⟩ := v0ChartPush_compact_avoids_closed C hR4
    (isCompact_range D_m.sphere.framing.continuous) Qv.Q.S.isClosed_obstacleW D_m.sphere.disjoint_K
  obtain ⟨δ_in, hδin_pos, _, hδin_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAin_cpt hZns_m_cl hAin_disj_ns
  obtain ⟨δ_bdy, hδbdy_pos, _, hδbdy_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAin_cpt hKbdy_cl hAin_disj_Kbdy
  let U_pole : Set SphereS2 := {y : SphereS2 | |y.1 2| < 1 / 2 ∧
    cliffRhoSq (swarmBlendNeckShifted (1 / 16) (y.1, 0)) < (cliffR0 / 2) ^ 2}
  have hUpole_open : IsOpen U_pole :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs continuous_const).inter
      (isOpen_lt (continuous_cliffRhoSq.comp
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)))
        continuous_const)
  have hpole_mem_U : swarmContractionHitPole ∈ U_pole := by
    refine ⟨by simp [swarmContractionHitPole], ?_⟩
    rw [swarmBlendNeckShifted_hitPole (1 / 16)]
    have h0 : cliffRhoSq (DiffTop.cliffordParam 1 (0, 0)) = 0 := by
      have hn1 : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4FstCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4FstCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith [norm_nonneg (euc4FstCLM (DiffTop.cliffordParam 1 (0, 0)))]
      have hn2 : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ = 1 := by
        have hsq : ‖euc4SndCLM (DiffTop.cliffordParam 1 (0, 0))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4SndCLM, euc4ToEuc2Prod, DiffTop.cliffordParam]
        nlinarith [norm_nonneg (euc4SndCLM (DiffTop.cliffordParam 1 (0, 0)))]
      unfold cliffRhoSq; rw [hn1, hn2]; norm_num
    rw [h0]; nlinarith [cliffR0_pos]
  have hAout_cpt : IsCompact (D_m.sphere.core '' U_poleᶜ) :=
    hUpole_open.isClosed_compl.isCompact.image D_m.sphere.core.continuous
  have hAout_disj_W : Disjoint (D_m.sphere.core '' U_poleᶜ) (Set.range (Qv.Q.S.whitney m).core) := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hyU, rfl⟩ ⟨x, hx⟩
    have hEq := (D_m.unique_whitney_hit m x y hx).2.2
    exact hyU (hEq ▸ hpole_mem_U)
  obtain ⟨δ_uniq, hδuniq_pos, _, hδuniq_clear⟩ := v0ChartPush_compact_avoids_closed C hR4 hAout_cpt
    (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed hAout_disj_W
  let B_bad : Set ClosedD2 := {x : ClosedD2 | 1 / 2 ≤ ‖(x : Euc 2)‖} ∪
    ⋃ j : Fin (S1.C m).g, {x : ClosedD2 | ‖(x : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j}
  have hBbad_cl : IsClosed B_bad :=
    (isClosed_le continuous_const continuous_subtype_val.norm).union
      (isClosed_iUnion_of_finite fun j =>
        isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)
  let Z_bad : Set M := (Qv.Q.S.whitney m).core '' B_bad
  have hZbad_cl : IsClosed Z_bad := (hBbad_cl.isCompact.image (Qv.Q.S.whitney m).core.continuous).isClosed
  have hq_not_Zbad : Disjoint ({Qv.Q.q m} : Set M) Z_bad := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨x, hx_bad, hx_eq⟩
    obtain ⟨x₀, hx₀_eq, _, hx₀_band, hx₀_uniq⟩ := Qv.Q.private_hit_room m
    have hxx0 : x = x₀ := congrArg Prod.snd (hx₀_uniq m x hx_eq)
    subst hxx0
    rcases hx_bad with hge | hj_mem
    · change (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ at hge
      linarith [Qv.Q.bandStart_lt_half m, hx₀_band]
    · rcases Set.mem_iUnion.mp hj_mem with ⟨j, hj⟩
      change ‖(x : Euc 2) - (S1.C m).u j‖ ≤ (S1.δ m).1 j at hj
      have hcl := (S1.C m).private_hit_clear x hx₀_eq j
      have hle := ((S1.δ m).2 j).2
      linarith
  obtain ⟨δ_bad, hδbad_pos, _, hδbad_clear⟩ :=
    v0ChartPush_compact_avoids_closed C hR4 isCompact_singleton hZbad_cl hq_not_Zbad
  let δ_min : ℝ := min
    (min (min (min δ_diffeo (cliffR0 / 8)) (min δ_ext δ_obs)) (min δ_in (min δ_uniq δ_bad)))
    (min δ_bdy (min (1 / 4096) (η_0 / 64)))
  let δ : ℝ := δ_min / 2
  have hδmin_pos : 0 < δ_min :=
    lt_min
      (lt_min (lt_min (lt_min hδd_pos (by linarith [cliffR0_pos])) (lt_min hδext_pos hδobs_pos))
        (lt_min hδin_pos (lt_min hδuniq_pos hδbad_pos)))
      (lt_min hδbdy_pos (lt_min (by norm_num) (by linarith)))
  have hδ_pos : 0 < δ := half_pos hδmin_pos
  have hδ_lt_min : δ < δ_min := half_lt_self hδmin_pos
  have hδ_lt_1 : δ < min (min (min δ_diffeo (cliffR0 / 8)) (min δ_ext δ_obs)) (min δ_in (min δ_uniq δ_bad)) :=
    hδ_lt_min.trans_le (min_le_left _ _)
  have hδ_lt_2 : δ < min δ_bdy (min (1 / 4096) (η_0 / 64)) :=
    hδ_lt_min.trans_le (min_le_right _ _)
  have hδ_lt_d : δ < δ_diffeo :=
    hδ_lt_1.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_lt_cliff : δ < cliffR0 / 4 := by
    have h1 : δ < cliffR0 / 8 :=
      hδ_lt_1.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    linarith [cliffR0_pos]
  have hδ_lt_ext : δ < δ_ext :=
    hδ_lt_1.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_obs : δ < δ_obs :=
    hδ_lt_1.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_lt_in : δ < δ_in :=
    hδ_lt_1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_uniq : δ < δ_uniq :=
    hδ_lt_1.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_lt_bad : δ < δ_bad :=
    hδ_lt_1.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_lt_bdy : δ < δ_bdy := hδ_lt_2.trans_le (min_le_left _ _)
  have hδ_le_ang : δ ≤ min (1 / 4096) (η_0 / 64) := (hδ_lt_2.trans_le (min_le_right _ _)).le
  have hδ1 : δ < 1 := by linarith [cliffR0_lt_16]
  -- Step 6: Lift `v0Scale1 δ` (`Ψ_δ`) AND `v0_exists_tinyBdySlide_diffeo` (`Ψ_ang`), transport `D_m.sphere`, shrink normal!
  obtain ⟨ψ_δ, hψ_δ⟩ := hδd_mk δ hδ_pos.le hδ_lt_d.le
  obtain ⟨Ψ_δ, hΨ_δ⟩ := v0ChartPush_diffeo C hR4 ψ_δ hψ_δ
  obtain ⟨φ_ang, hφ_norms, hφ_thick, hφ_ball2, hφ_ns, hφ_capBdy⟩ :=
    v0_exists_tinyBdySlide_diffeo hη0_pos hδ_pos hδ_le_ang
  obtain ⟨Ψ_ang, hΨa_chart, hΨa_fix⟩ := v0_lift_tinyBdySlide_diffeo C hR4 φ_ang hφ_thick hφ_ball2
  have hΨa_fix_of_not_Kbdy : ∀ x : M, x ∉ K_bdy_cl → Ψ_ang x = x := fun x hx =>
    hΨa_fix x fun hth => hx (Set.image_mono (v0ModelBdySlab_thickening_subset_closedThick η_0) hth)
  have hΨa_fix_avoid : ∀ x ∈ Z_bdy_avoid, Ψ_ang x = x := fun x hx =>
    hΨa_fix_of_not_Kbdy x fun hK => Set.disjoint_left.mp hη0_clear hK hx
  have hΨδ_obs : Disjoint (Ψ_δ '' Set.range D_m.sphere.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    have hEq : Ψ_δ '' Set.range D_m.sphere.framing = v0ChartPush C δ '' Set.range D_m.sphere.framing := by
      ext y; simp [hΨ_δ]
    rw [hEq]; exact hδobs_clear δ hδ_pos.le hδ_lt_obs.le
  obtain ⟨S_mid, hSmid_fr, hSmid_ext, hSmid_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M D_m.sphere Ψ_δ hΨδ_obs D_m.regular
  have hSmid_core : ∀ q : SphereS2, S_mid.core q = v0ChartPush C δ (D_m.sphere.core q) := fun q => by
    change S_mid.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hSmid_fr, hΨ_δ]; rfl
  have hΨa_obs : Disjoint (Ψ_ang '' Set.range S_mid.framing) (stage3WhitneyObstacle P Qv.Q.S.F') :=
    v0_diffeo_disj_of_fix Ψ_ang S_mid.disjoint_K
      fun x hx => hΨa_fix_avoid x (Or.inr (Or.inl hx))
  obtain ⟨S_raw, hSraw_fr, hSraw_ext, hSraw_reg⟩ :=
    exists_regular_sphere_mapDiffeo_M S_mid Ψ_ang hΨa_obs hSmid_reg
  have hSraw_core : ∀ q : SphereS2, S_raw.core q = Ψ_ang (S_mid.core q) := fun q => by
    change S_raw.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [hSraw_fr]; rfl
  have hSmid_core_sub_star : Set.range S_mid.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    rintro _ ⟨q, rfl⟩
    rw [hSmid_core q]
    by_cases h3 : D_m.sphere.core q ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
    · exact Or.inl (v0ChartPush_maps_imgBall C hR4 hδ_pos.le hδ1.le
        (C.scaledEmbed_subset_imgBall hR4.le
          ((Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 4))) h3)))
    · rw [v0ChartPush_eq_self_outside C hR4 δ h3]
      exact hDm_core_sub_star ⟨q, rfl⟩
  have hSraw_core_sub_star : Set.range S_raw.core ⊆ C.imgBall ∪ Set.range (M_B m).disc.framing := by
    rintro _ ⟨q, rfl⟩
    rw [hSraw_core q]
    by_cases hth : S_mid.core q ∈ C.scaledEmbed '' Metric.thickening η_0 v0ModelBdySlab
    · rcases hth with ⟨z, hz_th, hz_eq⟩
      have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 :=
        v0BdyClosedThick_subset_closedBall2 hη0_le
          (v0ModelBdySlab_thickening_subset_closedThick η_0 hz_th)
      have hz3 : z ∈ Metric.closedBall (0 : Euc4) 3 :=
        Metric.closedBall_subset_closedBall (by norm_num) hz2
      rw [← hz_eq, hΨa_chart z hz3]
      have hφ_norm : ‖φ_ang.toEquiv z‖ = ‖z‖ := by
        have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv z)
        have h2 := v0_euc4_norm_sq_split z
        rw [(hφ_norms z).1, (hφ_norms z).2] at h1
        nlinarith [norm_nonneg (φ_ang.toEquiv z), norm_nonneg z]
      refine Or.inl (C.scaledEmbed_subset_imgBall hR4.le ⟨φ_ang.toEquiv z, ?_, rfl⟩)
      rw [mem_closedBall_zero_iff, hφ_norm]
      exact (mem_closedBall_zero_iff.mp hz2).trans (by norm_num)
    · rw [hΨa_fix _ hth]
      exact hSmid_core_sub_star ⟨q, rfl⟩
  have hRW_1lip : ∀ a b : HalfLine,
      |extra05_r2WhitRadius η_fill a - extra05_r2WhitRadius η_fill b| ≤ dist a b := by
    unfold extra05_r2WhitRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  obtain ⟨S_fin, hSfin_core_eq, hSfin_ext0, hSfin_reg, hSfin_small⟩ :=
    v0_exists_normalShrink_hasControlDiameter P.continuous_r (extra05_r2WhitRadius η_fill) hRW_1lip
      S_raw hSraw_reg fun x hx y hy =>
        v0_star_union_tight_diameter Qv m (M_B m) (validMB.hCollar m) (validMB.hSmall m)
          x (hSraw_core_sub_star hx) y (hSraw_core_sub_star hy)
  have hSfin_core : ∀ q : SphereS2, S_fin.core q = Ψ_ang (S_mid.core q) := fun q =>
    (hSfin_core_eq q).trans (hSraw_core q)
  -- Step 7: Verify `Z_ext` clearance (`Ψ_ang` fixes `Z_ext` pointwise!) AND `Z_ns_m := exactNeckAndSlab Qv m ∪ v0AllCapBdy Qv`!
  have hSmid_disj_Zext : Disjoint (Set.range S_mid.core) Z_ext := by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hx
    rw [hSmid_core q] at hx
    exact Set.disjoint_left.mp (hδext_clear δ hδ_pos.le hδ_lt_ext.le) ⟨D_m.sphere.core q, ⟨q, rfl⟩, rfl⟩ hx
  have hSfin_disj_Zext : Disjoint (Set.range S_fin.core) Z_ext := by
    have hEq : Set.range S_fin.core = Ψ_ang '' Set.range S_mid.core := by
      ext y; constructor
      · rintro ⟨q, rfl⟩; exact ⟨S_mid.core q, ⟨q, rfl⟩, (hSfin_core q).symm⟩
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, hSfin_core q⟩
    rw [hEq]
    exact v0_diffeo_disj_of_fix Ψ_ang hSmid_disj_Zext
      fun x hx => hΨa_fix_avoid x (Or.inl (Or.inl hx))
  have hSfin_disj_Zns : Disjoint (Set.range S_fin.core) Z_ns_m := by
    -- Helper: any `z ∈ v0ModelNeckAndSlab` maps under `C.scaledEmbed ∘ φ_ang ∘ v0Scale1 δ` outside `Z_ns_m`!
    have hNS_model_clear : ∀ z ∈ v0ModelNeckAndSlab,
        Ψ_ang (v0ChartPush C δ (C.scaledEmbed z)) ∉ Z_ns_m := by
      intro z hz hmem
      have hz2 : z ∈ Metric.ball (0 : Euc4) 2 := v0ModelNeckAndSlab_subset_ball2 hz
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
      have hz'_b2 : v0Scale1 δ z ∈ Metric.ball (0 : Euc4) 2 := by
        rw [mem_ball_zero_iff]
        exact (v0Scale1_norm_le hδ_pos.le hδ1.le z).trans_lt (mem_ball_zero_iff.mp hz2)
      have hz'_3 : v0Scale1 δ z ∈ Metric.closedBall (0 : Euc4) 3 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz'_b2)
      rw [v0ChartPush_scaledEmbed C hR4 δ hz4, hΨa_chart _ hz'_3] at hmem
      set w := φ_ang.toEquiv (v0Scale1 δ z)
      have hw_norm : ‖w‖ = ‖v0Scale1 δ z‖ := by
        have h1 := v0_euc4_norm_sq_split w
        have h2 := v0_euc4_norm_sq_split (v0Scale1 δ z)
        rw [(hφ_norms (v0Scale1 δ z)).1, (hφ_norms (v0Scale1 δ z)).2] at h1
        nlinarith [norm_nonneg w, norm_nonneg (v0Scale1 δ z)]
      have hw_b2 : w ∈ Metric.ball (0 : Euc4) 2 := by
        rw [mem_ball_zero_iff, hw_norm]; exact mem_ball_zero_iff.mp hz'_b2
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw_b2)
      rcases hmem with hns | hcap
      · obtain ⟨w', hw', hw'Eq⟩ := (hNS_eq_img m) ▸ hns
        have hw'4 : w' ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 hw'))
        have hww' : w = w' := C.scaledEmbed_injOn hR4.le hw4 hw'4 hw'Eq.symm
        exact hφ_ns z hz (by change w ∈ v0ModelNeckAndSlab; rwa [hww'])
      · rcases Set.mem_iUnion.mp hcap with ⟨k, hA | hB⟩
        · rcases hA with ⟨p, hp⟩
          have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map p =
              (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
            rw [hLift.basisA_map_eq k p]; exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
          have hp4 : swarmModelMeridianA.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
          by_cases hkm : k = m
          · subst hkm
            have hEq := C.scaledEmbed_injOn hR4.le hw4 hp4 (hp.symm.trans hp_eq)
            exact (hφ_capBdy z hz p).2 hEq
          · have hm_img : C.scaledEmbed w ∈ C.imgBall := C.scaledEmbed_subset_imgBall hR4.le ⟨w, hw4, rfl⟩
            have hk_img : C.scaledEmbed w ∈ (Qv.Q.cornerChart k).chart.imgBall := by
              rw [← hp, hp_eq]
              exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
                ⟨_, hp4, rfl⟩
            exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) hm_img hk_img
        · rcases hB with ⟨p, hp⟩
          have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
              (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
            rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
          have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
          by_cases hkm : k = m
          · subst hkm
            have hEq := C.scaledEmbed_injOn hR4.le hw4 hp4 (hp.symm.trans hp_eq)
            exact (hφ_capBdy z hz p).1 hEq
          · have hm_img : C.scaledEmbed w ∈ C.imgBall := C.scaledEmbed_subset_imgBall hR4.le ⟨w, hw4, rfl⟩
            have hk_img : C.scaledEmbed w ∈ (Qv.Q.cornerChart k).chart.imgBall := by
              rw [← hp, hp_eq]
              exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
                ⟨_, hp4, rfl⟩
            exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) hm_img hk_img
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hmem
    rw [hSfin_core q, hSmid_core q] at hmem
    rcases hDm_core_mem (D_m.sphere.core q) ⟨q, rfl⟩ with ⟨u, hu, huEq⟩ | ⟨s, u, huEq⟩
    · rw [← huEq] at hmem
      exact hNS_model_clear _ (Or.inl ⟨u, hu, rfl⟩) hmem
    · rw [← huEq] at hmem
      by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · let p_h : StandardHandle := (u, swarmContractionOffset s)
        have hp_w1 : (p_h.2 : Euc 2) 1 = 0 := by cases s <;> simp [p_h, swarmContractionOffset]
        rw [hThin_collar p_h hge] at hmem
        exact hNS_model_clear _ (Or.inr ⟨p_h, ⟨hge, hp_w1⟩, rfl⟩) hmem
      · push Not at hge
        by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
        · -- Inner collar `{1/2 - r₀ ≤ ‖u‖ < 1/2}`: `‖euc4SndCLM‖ < 63/128` preserved by `v0Scale1 δ` AND `φ_ang`!
          obtain ⟨hz_in_b2, hz_snd_lt⟩ := hThin_snd_collar s u hmid hge
          rcases hz_in_b2 with ⟨z0, hz0_b2, hz0_eq⟩
          have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
          rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz_snd_lt
          have hz'_b2 : v0Scale1 δ z0 ∈ Metric.ball (0 : Euc4) 2 := by
            rw [mem_ball_zero_iff]
            exact (v0Scale1_norm_le hδ_pos.le hδ1.le z0).trans_lt (mem_ball_zero_iff.mp hz0_b2)
          have hz'_3 : v0Scale1 δ z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz'_b2)
          rw [← hz0_eq, v0ChartPush_scaledEmbed C hR4 δ hz0_4, hΨa_chart _ hz'_3] at hmem
          set w := φ_ang.toEquiv (v0Scale1 δ z0)
          have hw_norm : ‖w‖ = ‖v0Scale1 δ z0‖ := by
            have h1 := v0_euc4_norm_sq_split w
            have h2 := v0_euc4_norm_sq_split (v0Scale1 δ z0)
            rw [(hφ_norms (v0Scale1 δ z0)).1, (hφ_norms (v0Scale1 δ z0)).2] at h1
            nlinarith [norm_nonneg w, norm_nonneg (v0Scale1 δ z0)]
          have hw_b2 : w ∈ Metric.ball (0 : Euc4) 2 := by
            rw [mem_ball_zero_iff, hw_norm]; exact mem_ball_zero_iff.mp hz'_b2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw_b2)
          have hw_snd : ‖euc4SndCLM w‖ < 63 / 128 := by
            rw [(hφ_norms (v0Scale1 δ z0)).2, v0Scale1_snd]; exact hz_snd_lt
          rcases hmem with hns | hcap
          · obtain ⟨w', hw', hw'Eq⟩ := (hNS_eq_img m) ▸ hns
            have hw'4 : w' ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
                (v0ModelNeckAndSlab_subset_ball2 hw'))
            have hww' : w = w' := C.scaledEmbed_injOn hR4.le hw4 hw'4 hw'Eq.symm
            have h63 := (v0ModelNeckAndSlab_norm_bounds hw').2
            rw [← hww'] at h63; linarith
          · rcases Set.mem_iUnion.mp hcap with ⟨k, hk⟩
            have hrho_ne : cliffRhoSq w ≠ cliffR0 ^ 2 := by
              unfold cliffRhoSq cliffR0
              rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              have h1 : (65 / 128 : ℝ) < 1 - ‖euc4SndCLM w‖ := by linarith
              nlinarith [sq_nonneg (1 - ‖euc4FstCLM w‖), norm_nonneg (euc4SndCLM w)]
            exact v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne Qv hLift hCorner_pw m hw_b2 hrho_ne k hk
        · -- Core disk `{‖u‖ < 1/2 - r₀}`: `Ψ_δ(a) ∉ K_bdy_cl`, so `Ψ_ang` fixes it pointwise!
          push Not at hmid
          have ha_mem : M_B_thin.disc.framing (u, swarmContractionOffset s) ∈ A_in :=
            Set.mem_iUnion.mpr ⟨s, u, hmid.le, rfl⟩
          have hnot_Kbdy : v0ChartPush C δ (M_B_thin.disc.framing (u, swarmContractionOffset s)) ∉ K_bdy_cl :=
            fun hK => Set.disjoint_left.mp (hδbdy_clear δ hδ_pos.le hδ_lt_bdy.le) ⟨_, ha_mem, rfl⟩ hK
          rw [hΨa_fix_of_not_Kbdy _ hnot_Kbdy] at hmem
          exact Set.disjoint_left.mp (hδin_clear δ hδ_pos.le hδ_lt_in.le) ⟨_, ha_mem, rfl⟩ hmem
  -- Step 8: Unique transverse hit at `(u_hit := swarmContractionHitPole, x_hit)`!
  obtain ⟨hz_eq, hz_rho, hz_W, hz_b2⟩ := v0Scale1_cliffordParam_zero hδ_pos hδ1
  have hHit_Smid : S_mid.core swarmContractionHitPole =
      C.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))) := by
    rw [hSmid_core swarmContractionHitPole, hDm_neck swarmContractionHitPole
      (by simp [swarmContractionNeck, swarmContractionHitPole]),
      swarmBlendNeckShifted_hitPole (1 / 16)]
    have hcl4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    exact v0ChartPush_scaledEmbed C hR4 δ hcl4
  obtain ⟨x_hit, hx_hit_eq⟩ :=
    SwarmV5Geom.v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift m
      (by rw [hz_rho]; nlinarith [cliffR0_pos]) hz_W
  have hHit_S : S_fin.core swarmContractionHitPole =
      C.scaledEmbed (v0Scale1 δ (DiffTop.cliffordParam 1 (0, 0))) := by
    rw [hSfin_core swarmContractionHitPole, hHit_Smid, ← hx_hit_eq]
    exact hΨa_fix_avoid _ (Or.inl (Or.inr ⟨x_hit, rfl⟩))
  have hHit_not_bad : x_hit ∉ B_bad := by
    intro hbad
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse m
    have hpush_q : v0ChartPush C δ (Qv.Q.q m) = (Qv.Q.S.whitney m).core x_hit := by
      rw [hx_hit_eq, hq_eq]
      have hcl4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
        nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
      exact v0ChartPush_scaledEmbed C hR4 δ hcl4
    exact Set.disjoint_left.mp (hδbad_clear δ hδ_pos.le hδ_lt_bad.le)
      ⟨Qv.Q.q m, rfl, hpush_q⟩ ⟨x_hit, hbad, rfl⟩
  have hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2 := by
    by_contra hle; push Not at hle; exact hHit_not_bad (Or.inl hle)
  have hx_open : (x_hit : Euc 2) ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; linarith
  have hx_ret : ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖(x_hit : Euc 2) - (S1.C m).u j‖ := by
    intro j; by_contra hle; push Not at hle; exact hHit_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨j, hle⟩))
  have hHit_mem_base : S_fin.core swarmContractionHitPole ∈ S1.B.swarmRetainedBase S1.ρ m := by
    rw [hHit_S, ← hx_hit_eq]
    refine ⟨handleToEuc4 (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨(x_hit, ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hx_ret j).le, rfl⟩, ?_⟩
    change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m)
      (euc2ProdToEuc4 (x_hit.1, (0 : Euc 2)))) = (Qv.Q.S.whitney m).core x_hit
    rw [preparedThinMap_product_eq_v3, smul_zero]
    exact (Qv.Q.S.whitney m).extMap_eq (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hHit_uniq : ∀ y : SphereS2, S_fin.core y ∈ Set.range (Qv.Q.S.whitney m).core →
      y = swarmContractionHitPole := by
    intro y hyW
    have hSmid_eq_fin : S_mid.core y = S_fin.core y :=
      Ψ_ang.toHomeomorph.injective ((hSfin_core y).symm.trans (hΨa_fix_avoid _ (Or.inl (Or.inr hyW))).symm)
    have hyW_mid : S_mid.core y ∈ Set.range (Qv.Q.S.whitney m).core := hSmid_eq_fin ▸ hyW
    by_cases hyU : y ∈ U_pole
    · have hy_neck : y ∈ swarmContractionNeck := hyU.1.le
      have hyn_eq := hDm_neck y hy_neck
      have hz2 : ‖swarmBlendNeckShifted (1 / 16) (y.1, 0)‖ ≤ 2 :=
        (mem_ball_zero_iff.mp (v0ModelExactNeck_fst_snd hy_neck).2.2.2.2.2).le
      have hz4 : swarmBlendNeckShifted (1 / 16) (y.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4) (mem_closedBall_zero_iff.mpr hz2)
      have hSy : S_mid.core y = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (y.1, 0))) := by
        rw [hSmid_core y, hyn_eq, v0ChartPush_scaledEmbed C hR4 δ hz4]
      let w0 : Euc4 := swarmBlendNeckShifted (1 / 16) (y.1, 0)
      have hw0_rho : cliffRhoSq w0 < (cliffR0 / 2) ^ 2 := hyU.2
      have hw0_n1_le : ‖euc4FstCLM w0‖ ≤ 1 := by
        rw [(v0ModelExactNeck_fst_snd hy_neck).2.1]; exact (swarmR1_bounds (y.1 2)).2
      have hrho_sc : cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 := by
        have h1d : 0 ≤ 1 - δ := by linarith
        have hf_n : ‖euc4FstCLM (v0Scale1 δ w0)‖ = (1 - δ) * ‖euc4FstCLM w0‖ := by
          rw [v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg h1d]
        have hs_n : ‖euc4SndCLM (v0Scale1 δ w0)‖ = ‖euc4SndCLM w0‖ := by rw [v0Scale1_snd]
        have h1_diff : |1 - ‖euc4FstCLM w0‖| ≤ cliffR0 / 2 := by
          have hsq : (1 - ‖euc4FstCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
            unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4SndCLM w0‖)]
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - ‖euc4FstCLM w0‖), cliffR0_pos]
        have h2_diff : (1 - ‖euc4SndCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
          unfold cliffRhoSq at hw0_rho; nlinarith [sq_nonneg (1 - ‖euc4FstCLM w0‖)]
        have h1_sc : |1 - ‖euc4FstCLM (v0Scale1 δ w0)‖| ≤ 3 * cliffR0 / 4 := by
          rw [hf_n]
          have h1 : 1 - (1 - δ) * ‖euc4FstCLM w0‖ = (1 - ‖euc4FstCLM w0‖) + δ * ‖euc4FstCLM w0‖ := by ring
          rw [h1]
          have hpos_d : 0 ≤ δ * ‖euc4FstCLM w0‖ := mul_nonneg hδ_pos.le (norm_nonneg _)
          have hle_d : δ * ‖euc4FstCLM w0‖ ≤ cliffR0 / 4 := by nlinarith [norm_nonneg (euc4FstCLM w0)]
          rw [abs_le] at h1_diff ⊢
          constructor <;> linarith
        unfold cliffRhoSq; rw [hs_n]
        have h1sq : (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖) ^ 2 ≤ (3 * cliffR0 / 4) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖), cliffR0_pos]
        nlinarith [cliffR0_pos]
      have hmem_car : S_mid.core y ∈ Qv.swarmClosedTorusCarrier m := by
        rw [hSy]
        rcases cliffRhoSq_le_mem_stage_union_puncture hrho_sc with hD | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq m]; exact ⟨_, hD, rfl⟩
        · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq m p, hp]
      obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model m ⟨hyW_mid, hmem_car⟩
      have hsc_w' : v0Scale1 δ w0 = w' := C.scaledEmbed_injOn hR4.le
        (by rw [mem_closedBall_zero_iff]; exact ((v0Scale1_norm_le hδ_pos.le hδ1.le _).trans hz2).trans (by norm_num))
        hw'4 (hSy.symm.trans hw'Eq.symm)
      have hw0_Q : w0 ∈ DiffTop.ModelWhitneyQuarter :=
        (v0Scale1_mem_modelWhitneyQuarter_iff hδ_pos hδ1 hz2).mp (hsc_w'.symm ▸ hw'Q)
      exact (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hy_neck).mp hw0_Q
    · exfalso
      rw [hSmid_core y] at hyW_mid
      exact Set.disjoint_left.mp (hδuniq_clear δ hδ_pos.le hδ_lt_uniq.le)
        ⟨D_m.sphere.core y, ⟨y, hyU, rfl⟩, rfl⟩ hyW_mid
  -- Local agreement of `S_fin.extMap` near `(swarmContractionHitPole, 0)` for transversality!
  have hExt_near : (fun v : Euc 2 => S_fin.extMap
      (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) =ᶠ[𝓝 (0 : Euc 2)]
      fun v : Euc 2 => C.scaledEmbed
        (v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) := by
    have hcont_z2 : Continuous (fun v : Euc 2 =>
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v)) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous)
    have hcont_sc : Continuous (fun v : Euc 2 =>
        v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
          (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) :=
      (contDiff_v0Scale1_joint.continuous.comp (continuous_const.prodMk continuous_id)).comp
        ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
          (((contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous).prodMk continuous_const))
    have h0_lt : |(sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0)) 2| < 1 / 2 := by
      have h0 : sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
        rw [sphereReflectTo_hitPole]
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]
      rw [h0]; simp [swarmContractionHitPole]
    have h0_not_th : v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0), 0)) ∉ v0BdyClosedThick η_0 := by
      intro hmem
      have h0 : sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
        rw [sphereReflectTo_hitPole]
        ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]
      rw [h0, swarmBlendNeckShifted_hitPole (1 / 16)] at hmem
      exact Set.disjoint_left.mp hη0_clear ⟨_, hmem, rfl⟩ (Or.inl (Or.inr ⟨x_hit, hx_hit_eq⟩))
    have hU_open : IsOpen ((fun v : Euc 2 => v0Scale1 δ (swarmBlendNeckShifted (1 / 16)
        (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0))) ⁻¹' (v0BdyClosedThick η_0)ᶜ) :=
      (v0BdyClosedThick_isClosed η_0).isOpen_compl.preimage hcont_sc
    filter_upwards [(isOpen_lt hcont_z2.abs continuous_const).mem_nhds h0_lt,
      hU_open.mem_nhds h0_not_th] with v hv hv_not_th
    let q : SphereS2 := ⟨sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere swarmContractionHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
    have hq_neck : q ∈ swarmContractionNeck := hv.le
    have hz2 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.ball (0 : Euc4) 2 :=
      (v0ModelExactNeck_fst_snd hq_neck).2.2.2.2.2
    have hz4 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)
    have hz'_3 : v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)) ∈ Metric.closedBall (0 : Euc4) 3 := by
      rw [mem_closedBall_zero_iff]
      exact ((v0Scale1_norm_le hδ_pos.le hδ1.le _).trans (mem_ball_zero_iff.mp hz2).le).trans (by norm_num)
    have hnot_open_th : v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)) ∉
        Metric.thickening η_0 v0ModelBdySlab := fun hth =>
      hv_not_th (v0ModelBdySlab_thickening_subset_closedThick η_0 hth)
    change S_fin.extMap (q.1, 0) = C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    rw [hSfin_ext0 q, hSraw_ext (q.1, 0), hSmid_ext (q.1, 0), hΨ_δ,
      D_m.sphere.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
    change Ψ_ang (v0ChartPush C δ (D_m.sphere.core q)) = _
    rw [hDm_neck q hq_neck, v0ChartPush_scaledEmbed C hR4 δ hz4, hΨa_chart _ hz'_3, hφ_thick _ hnot_open_th]
  have hTransv := v0_shifted_hit_transverse Qv hLift m S_fin hδ_pos hδ_lt_cliff
    hx_open hx_hit_eq hHit_S hExt_near
  refine ⟨S_fin, x_hit, hSfin_reg, hSfin_small,
    fun l j => hSfin_disj_Zext.mono_right fun _ hy => Or.inl (Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨l, j, hy⟩))),
    fun l hml => hSfin_disj_Zext.mono_right fun _ hy =>
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hml.symm⟩, hy⟩))),
    fun l j => hSfin_disj_Zext.mono_right fun _ hy => Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l,
      by rcases hy with hA | hB; exact Or.inl (Set.mem_iUnion.mpr ⟨j, hA⟩); exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)⟩))),
    fun k => by
      by_cases hkm : k = m
      · subst hkm; exact hSfin_disj_Zns.mono_right Set.subset_union_left
      · exact hSfin_disj_Zext.mono_right fun _ hy => Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hy⟩)),
    fun l => hSfin_disj_Zext.mono_right fun _ hy => Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩))),
    hSfin_disj_Zext.mono_right fun _ hy => Or.inr (Or.inr hy),
    fun k => hSfin_disj_Zns.mono_right (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨k, hy⟩)),
    hx_open, hx_inner, hx_ret, hHit_S.trans hx_hit_eq.symm, hHit_mem_base, hHit_uniq, hTransv⟩

end V0CapBdyClearSingleSphere

/-! ## Section 3: Unconditional V2 `Sub3.1` Factory with Global `b_A ∪ b_B` Clearance -/

section V0Sub31CapBdyClearFactory

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL GLOBALLY `b_A ∪ b_B`-CLEAR `Sub3.1_V2` FACTORY (`ExtraCore`)**:
from bare `V0Round1WitnessV2` (zero extra hypotheses, zero changes to `V0_01B`!), constructs
`S' : V0SecondSphereFamilyForeignBase` whose 2D sphere cores are **100% globally disjoint** from
ALL Stage-3 attaching boundaries `b_A k ∪ b_B k` (`∀ m k`)! -/
theorem swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraCore
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : SwarmP1AStage3ExtraCorePred (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) :
    ∃ S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B,
      ∀ m k : Qv.Q.S.κ,
        Disjoint (Set.range (S'.sphere m).core)
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) := by
  have hEach (m : Qv.Q.S.κ) :=
    v0_exists_secondSphere_capBdy_clear_one Qv hLift hEx.cornerChart_imgBall_pairwise_disjoint
      S1 hTorNS S2_r1 W.M_B W.validMB W.hTor_clear_exact W.hS2Body_clear_exact
      m (W.hMB_inner_clear_capBdy m)
      (⋃ l : {l : Qv.Q.S.κ // l ≠ m}, S1.B.swarmRetainedBase S1.ρ l.1)
      (v0_isClosed_foreignRetBase S1 m)
      (disjoint_iUnion_right.mpr fun l => (W.hRetBase_clear_MB m l.1).symm)
      (disjoint_iUnion_right.mpr fun l => (W.hRetBase_clear_foreignNeckSlab m l.1 l.2.symm).symm)
  choose sph x_hit hBij hSmall hTor hForW hS2 hNS hCol hForBase hCapBdy hxO hxI hxR hHitE hHitB hHitU hTr
    using hEach
  exact ⟨{
    sphere := sph
    hBij := hBij
    hSmall := hSmall
    hDisj_tor := hTor
    hDisj_foreignWhitney := hForW
    hDisj_s2Body := hS2
    hDisj_neckSlab := hNS
    hDisj_collar := hCol
    u_hit := fun _ => swarmContractionHitPole
    x_hit := x_hit
    hx_open := hxO
    hx_inner := hxI
    hx_retained := hxR
    hHit_eq := hHitE
    hHit_mem_base := hHitB
    hHit_unique := hHitU
    hHit_transv := hTr
    hDisj_foreignBase := fun m l hml =>
      (hForBase m).mono_right (Set.subset_iUnion
        (fun j : {j : Qv.Q.S.κ // j ≠ m} => S1.B.swarmRetainedBase S1.ρ j.1) ⟨l, hml.symm⟩)
  }, hCapBdy⟩

/-- **UNCONDITIONAL GLOBALLY `b_A ∪ b_B`-CLEAR `Sub3.1_V2` FACTORY (`ExtraFull`)**. -/
theorem swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFullPred (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1) :
    ∃ S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B,
      ∀ m k : Qv.Q.S.κ,
        Disjoint (Set.range (S'.sphere m).core)
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) :=
  swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraCore η_fill Qv hLift
    hFull.toExtraCore S1 hTorNS S2_r1 W

end V0Sub31CapBdyClearFactory

#print axioms v0AllCapBdy_isClosed
#print axioms v0_exists_bdySlab_closedThick_avoids_closed
#print axioms v0_lift_tinyBdySlide_diffeo
#print axioms v0_exists_secondSphere_capBdy_clear_one
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraCore
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull

end Poincare4DModern.Core
