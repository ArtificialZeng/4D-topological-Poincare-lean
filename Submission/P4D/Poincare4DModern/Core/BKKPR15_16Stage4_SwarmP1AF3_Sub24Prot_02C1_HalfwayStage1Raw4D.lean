import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01B_PreStage1Round1Spheres4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02A_HalfwayGluedNeck4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02B2_TwoShellGuideStrips4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protective Route — Module 02C1: Halfway Monotone-Entry Stage-1 Raw Builder
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C1_HalfwayStage1Raw4D`)

Surgical upgrade of `V0_03D_02A_Stage1ClosedLocalFillRaw4D` wiring:
1. Two-shell guide strips (`Sub24Prot_02B2.sub24Prot_exists_twoShell_guideStrips`),
2. Halfway-split glued necks (`Sub24Prot_02A.sub24Prot_exists_glued_neck_torus_chart_4d_halfway`),
3. Pre-Stage-1 Round-1 contraction sphere clearance (`Sub24Prot_01B.Sub24ProtPreSphereOneGen`),
4. Arbitrary `.localFill` puncture radius caps `δ_cap k j > 0`.

Exports:
- `Poincare4DModern.Core.Sub24ProtStage1HalfwayNeck`
- `Poincare4DModern.Core.SwarmV5.sub24Prot_exists_stage1_monotone_raw`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- **Two-Shell Halfway-Split Stage-1 Neck Property (`Sub24ProtStage1HalfwayNeck`)**:
For every `.parallelTorus` puncture `(k, j)` of `S1`:
- First half (`1/4 ≤ ‖q‖ ≤ 9/32`): `(S1.t k).torusMap j z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)`.
- Second half (`9/32 ≤ ‖q‖ < 5/16`): `(S1.t k).torusMap j z ∈ interior (sub24NarrowClosedShellUnionC Qv (1 / 256))`. -/
structure Sub24ProtStage1HalfwayNeck
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop where
  firstHalf_avoid_512 : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    S1.isParTorus k j →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 9 / 32 →
      (S1.t k).torusMap j z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)
  secondHalf_in_256 : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    S1.isParTorus k j →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
      (S1.t k).torusMap j z ∈ interior (sub24NarrowClosedShellUnionC Qv (1 / 256))
  outer_collar_eq : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    S1.isParTorus k j →
    ∃ b_q : Bool, ∀ (q v : Euc 2),
      1 / 4 - 1 / 1024 < ‖q‖ → ‖q‖ < 1 / 4 + 1 / 1024 → ‖v‖ < 9 / 8 →
      (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q, v))) =
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q q, v))
  parTorus_not_mem_carrier : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    S1.isParTorus k j →
    (Qv.Q.S.whitney k).core ⟨(S1.C k).u j,
      mem_closedBall_zero_iff.mpr (by
        linarith [(S1.C k).half j, (S1.C k).radiusMax_pos j])⟩ ∉ Qv.swarmClosedTorusCarrier k

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage1NecksHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private lemma s1n_exists_band_in_open
    {U : Set StandardHandle} (hU : IsOpen U)
    (hband : {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ U)
    {a : ℝ} (ha : a < 1 / 2) :
    ∃ a' : ℝ, a < a' ∧ a' < 1 / 2 ∧ {p : StandardHandle | a' ≤ ‖(p.1 : Euc 2)‖} ⊆ U := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  by_cases hne : (Uᶜ).Nonempty
  · have hC : IsCompact Uᶜ := hU.isClosed_compl.isCompact
    have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨p, hp, hMax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
    have hpLt : ‖(p.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun h => hp (hband h)
    let a' : ℝ := max ((a + 1 / 2) / 2) ((‖(p.1 : Euc 2)‖ + 1 / 2) / 2)
    refine ⟨a', (by linarith : a < (a + 1 / 2) / 2).trans_le (le_max_left _ _),
      max_lt (by linarith) (by linarith), fun q hq => ?_⟩
    by_contra hq'
    have hbound : ‖(q.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2)‖ := hMax hq'
    have hsmall : ‖(p.1 : Euc 2)‖ < a' :=
      (by linarith : ‖(p.1 : Euc 2)‖ < (‖(p.1 : Euc 2)‖ + 1 / 2) / 2).trans_le (le_max_right _ _)
    exact (not_le_of_gt hsmall) (hq.trans hbound)
  · refine ⟨(a + 1 / 2) / 2, by linarith, by linarith, fun p _ => ?_⟩
    by_contra h
    exact hne ⟨p, h⟩

private lemma s1n_locallyFinite_union {α β : Type*} [TopologicalSpace α]
    {A B : β → Set α} (hA : LocallyFinite A) (hB : LocallyFinite B) :
    LocallyFinite (fun i => A i ∪ B i) := by
  intro x
  obtain ⟨U, hUx, hUA⟩ := hA x
  obtain ⟨V, hVx, hVB⟩ := hB x
  refine ⟨U ∩ V, Filter.inter_mem hUx hVx, (hUA.union hVB).subset ?_⟩
  rintro i ⟨y, hyA | hyB, hyU, hyV⟩
  · left; exact ⟨y, hyA, hyU⟩
  · right; exact ⟨y, hyB, hyV⟩

private lemma s1n_locallyFinite_reindex {α β γ : Type*} [TopologicalSpace α]
    {A : γ → Set α} {f : β → γ} (hA : LocallyFinite A)
    (hf : ∀ c : γ, {b : β | f b = c}.Finite) :
    LocallyFinite (fun b => A (f b)) := by
  intro x
  obtain ⟨U, hUx, hUA⟩ := hA x
  refine ⟨U, hUx, (hUA.biUnion fun c _ => hf c).subset ?_⟩
  intro b hb
  exact Set.mem_iUnion₂.mpr ⟨f b, hb, rfl⟩

private lemma s1n_closedTorusCarrier_lf
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    LocallyFinite Qv.swarmClosedTorusCarrier := by
  refine (s1n_locallyFinite_union Qv.Q.transverse_lf Qv.swarm_corner_balls_lf).subset fun k => ?_
  rintro y (hB | ⟨p, rfl⟩)
  · left; exact Or.inl (Or.inl hB)
  · right
    rw [hLift.puncture_framing_eq k p]
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨swarmModelPuncture.framing p,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (by rw [← swarmModelPuncture.extMap_eq p]; exact swarmModelPunctureExt_mem_ball2 _)), rfl⟩

private lemma s1n_isClosed_caps_union (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
      Set.range (Qv.capSmooth m c).disc.framing) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hsub : ∀ m, (⋃ c : PreparedCapIndex (Qv.Q.transverseSurface m),
      Set.range (Qv.capSmooth m c).disc.framing) ⊆ (Qv.Q.transverseSurface m).carrier := by
    intro m _ hx
    rcases Set.mem_iUnion.mp hx with ⟨c, p, rfl⟩
    rw [Qv.capSmooth_eq m c]
    rcases c with a | b
    · left; right; exact Set.mem_iUnion.mpr ⟨a, ⟨p, rfl⟩⟩
    · right; exact Set.mem_iUnion.mpr ⟨b, ⟨p, rfl⟩⟩
  refine (Qv.Q.transverse_lf.subset hsub).isClosed_iUnion fun m => ?_
  exact isClosed_iUnion_of_finite fun c => (isCompact_range (Qv.capSmooth m c).disc.framing.continuous).isClosed

private lemma s1n_isClosed_outerCollars_union (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hcpt : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
    (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed

private lemma s1n_isClosed_torusCarriers_sub
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (Q : Qv.Q.S.κ → Prop) :
    IsClosed (⋃ (m : Qv.Q.S.κ) (_ : Q m), Qv.swarmClosedTorusCarrier m) := by
  refine ((s1n_closedTorusCarrier_lf Qv hLift).subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hm⟩; exact hm
  · by_cases hm : Q m
    · simp only [hm, Set.iUnion_true]; exact (Qv.swarm_closed_torus_carrier_compact m).isClosed
    · simp only [hm, Set.iUnion_false]; exact isClosed_empty

private lemma s1n_isClosed_whitneyCores_sub
    (Qv : P1APreparedStage3Output_v5 η P) (Q : Qv.Q.S.κ → Prop) :
    IsClosed (⋃ (m : Qv.Q.S.κ) (_ : Q m), Set.range (Qv.Q.S.whitney m).core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  refine (Qv.Q.S.whitney_lf.subset fun m => ?_).isClosed_iUnion fun m => ?_
  · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, x, rfl⟩
    exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  · by_cases hm : Q m
    · simp only [hm, Set.iUnion_true]
      exact (isCompact_range (Qv.Q.S.whitney m).core.continuous).isClosed
    · simp only [hm, Set.iUnion_false]; exact isClosed_empty

private def s1nParPuncSet (r₀ : ℝ) : Set Euc4 :=
  swarmFullThickTorus4D ∩
    {z : Euc4 | r₀ ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}

private lemma s1n_isCompact_parPuncSet (r₀ : ℝ) : IsCompact (s1nParPuncSet r₀) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let D : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
    {p | r₀ ^ 2 ≤ ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(p.1.2 : Euc 2) - torusBaseE0‖ ^ 2}
  have hD_cl : IsClosed D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub
          continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
          continuous_const).norm.pow 2))
  let f : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 :=
    fun p => torusThickMap p.1.1.1 p.1.2.1 p.2.1
  have hf_cont : Continuous f := by
    dsimp only [f]; unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hEq : s1nParPuncSet r₀ = f '' D := by
    ext z; constructor
    · rintro ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hge⟩
      have hv0 : |v 0| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv).trans_lt (by norm_num)
      have hv1 : |v 1| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans_lt (by norm_num)
      obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
      refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ?_, rfl⟩
      change r₀ ^ 2 ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2
      change r₀ ^ 2 ≤ _ at hge
      rwa [k1, k2] at hge
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, hge, rfl⟩
      have hθ := mem_sphere_zero_iff_norm.mp θ.2
      have hφ := mem_sphere_zero_iff_norm.mp φ.2
      have hv := mem_closedBall_zero_iff.mp v.2
      have hv0 : |v.1 0| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num)
      have hv1 : |v.1 1| < 2 :=
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num)
      obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
      refine ⟨⟨θ.1, φ.1, v.1, hθ, hφ, hv, rfl⟩, ?_⟩
      change r₀ ^ 2 ≤ _; rw [k1, k2]; exact hge
  rw [hEq]
  exact hD_cl.isCompact.image hf_cont

private lemma s1n_parPuncSet_mono {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    s1nParPuncSet r₂ ⊆ s1nParPuncSet r₁ := fun _ ⟨hfull, hge⟩ =>
  ⟨hfull, le_trans (show r₁ ^ 2 ≤ r₂ ^ 2 by nlinarith) hge⟩

private lemma s1n_parTorus_mid_sub_parPuncSet {r₀ ρ' : ℝ}
    (hr0 : 0 ≤ r₀) (hρ' : ρ' ≤ 1) :
    torusChordMap '' {w : Euc4 |
      r₀ ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ ρ'} ⊆ s1nParPuncSet r₀ := by
  rintro _ ⟨w, ⟨hqlo, hqhi, hvle⟩, rfl⟩
  set q := (euc4ToEuc2Prod w).1
  set v := (euc4ToEuc2Prod w).2
  have hθ : ‖chordS1 (q 0)‖ = 1 :=
    norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqhi).trans (by norm_num))
  have hφ : ‖chordS1 (q 1)‖ = 1 :=
    norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqhi).trans (by norm_num))
  have hv1 : ‖v‖ ≤ 1 := hvle.trans hρ'
  have hcd := torusChordInv_torusChordMap (w := w) (by linarith) (by linarith)
  have hsq := torusChordInv_fst_norm_sq hcd.1
  rw [hcd.2] at hsq
  refine ⟨⟨chordS1 (q 0), chordS1 (q 1), v, hθ, hφ, hv1, rfl⟩, ?_⟩
  change r₀ ^ 2 ≤ _; rw [← hsq]; nlinarith [norm_nonneg q]

private lemma s1n_parTorus_punctured_disj_whitney
    (Qv : P1APreparedStage3Output_v5 η P)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (m : Qv.Q.S.κ) :
    Disjoint (T.torusMap '' s1nParPuncSet r₀) (Set.range (Qv.Q.S.whitney m).core) := by
  by_cases hml : m = l
  · subst hml
    rw [Set.disjoint_left]
    rintro y ⟨z, ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hge⟩, rfl⟩ hyW
    have hz_full : torusThickMap θ φ v ∈ swarmFullThickTorus4D := ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    have hyBP := T.subset_body_union_puncture ⟨_, hz_full, rfl⟩
    rcases Qv.body_own_whitney_model m ⟨hyW, hyBP⟩ with ⟨w, ⟨hwQ, hw4⟩, hEq⟩
    have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ φ v) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgn hα hρ0 hρ hz_full))
    have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
    have hzw : w = swarmParTorusMap sgn α ρ (torusThickMap θ φ v) :=
      hInj4 hw4 hz4 (hEq.trans (T.torusMap_eq _))
    have ⟨h1, h2⟩ := (swarmParTorusMap_mem_whitneyQuarter_iff sgn hα hρ0 hρ hθ hφ hv).mp (hzw ▸ hwQ)
    have hv0 : |v 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv).trans_lt (by norm_num)
    have hv1 : |v 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans_lt (by norm_num)
    obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
    change r₀ ^ 2 ≤ _ at hge
    rw [k1, k2, h1, h2, sub_self, norm_zero] at hge
    nlinarith
  · exact (T.disjoint_foreign_whitney m hml).mono_left (Set.image_mono Set.inter_subset_left)

private lemma s1n_parTorus_coreChord_inter_whitney
    (Qv : P1APreparedStage3Output_v5 η P)
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32}
    (T : SwarmLiftedParallelTorus Qv l sgn α ρ hα hρ0 hρ)
    {y : M}
    (hyT : y ∈ T.torusMap '' (torusChordMap '' {w : Euc4 |
      ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ (euc4ToEuc2Prod w).2 = 0}))
    (hyW : y ∈ Set.range (Qv.Q.S.whitney l).core) :
    y = T.torusMap (torusChordMap 0) := by
  rcases hyT with ⟨_, ⟨w, ⟨hqhi, hv0⟩, rfl⟩, rfl⟩
  by_cases hq0 : (euc4ToEuc2Prod w).1 = 0
  · have hw0 : w = 0 := by
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod w, show euc4ToEuc2Prod w = (0, 0) from Prod.ext hq0 hv0]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hw0]
  · exfalso
    have hr0 : 0 < ‖(euc4ToEuc2Prod w).1‖ := norm_pos_iff.mpr hq0
    have hmem : torusChordMap w ∈ s1nParPuncSet ‖(euc4ToEuc2Prod w).1‖ :=
      s1n_parTorus_mid_sub_parPuncSet hr0.le (by norm_num : (0 : ℝ) ≤ 1)
        ⟨w, ⟨le_rfl, hqhi, by rw [hv0, norm_zero]⟩, rfl⟩
    exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv T hr0 l) ⟨_, hmem, rfl⟩ hyW

private lemma s1n_central_core_disj_own_collar
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {x : ClosedD2} (hx : ‖(x : Euc 2)‖ < 1 / 2) :
    (Qv.Q.S.whitney l).core x ∉ Set.range (Qv.Q.S.outerCollar l).collarMap := by
  rintro ⟨p, hp⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
  · exact Qv.Q.central_core_clear l x (by linarith) ⟨p, hhalf, hp⟩
  · have hle : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := le_of_not_ge hhalf
    rw [Qv.Q.inner_match l p hle] at hp
    let q : StandardHandle := preparedInnerHandle p hle
    have hqn : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hp14 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
      linarith
    have hne_xq : x ≠ q.1 := fun h => by rw [h] at hx; linarith
    by_cases hqv : (q.2 : Euc 2) = 0
    · have hqc : (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).core q.1 :=
        congrArg _ (Prod.ext rfl (Subtype.ext hqv))
      have hbad : q.1 ∈ Qv.Q.whitneyBad l :=
        ⟨l, x, fun h => hne_xq (congrArg Prod.snd h).symm, hqc.symm.trans hp⟩
      linarith [Qv.badCentral l q.1 hbad]
    · have hpeq := Qv.Q.band_regular_injective l (x, ⟨0, mem_closedBall_self zero_le_one⟩) q
        (Or.inl rfl) (Or.inr ((Qv.Q.bandStart_lt_half l).le.trans hqn)) (Or.inr hqv) hp.symm
      exact hne_xq (congrArg Prod.fst hpeq)

omit [SecondCountableTopology M] in
private lemma s1n_transverse_comp_diffeo
    {f g : Euc 2 → M} {φ₁ φ₂ : Euc 2 → Euc 2} {a b : Euc 2}
    (hTr : IsManifoldTransverseAt 4 f g (φ₁ a) (φ₂ b))
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f (φ₁ a))
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g (φ₂ b))
    (hφ₁ : ContDiffAt ℝ ∞ φ₁ a) (hφ₂ : ContDiffAt ℝ ∞ φ₂ b)
    (hs₁ : Function.Surjective (fderiv ℝ φ₁ a))
    (hs₂ : Function.Surjective (fderiv ℝ φ₂ b)) :
    IsManifoldTransverseAt 4 (f ∘ φ₁) (g ∘ φ₂) a b := by
  intro hEq
  have hbase := hTr hEq
  let e := chartAt Euc4 (f (φ₁ a))
  have hef : ContDiffAt ℝ ∞ (e ∘ f) (φ₁ a) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f (φ₁ a))).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (φ₁ a) hf)
  have heg : ContDiffAt ℝ ∞ (e ∘ g) (φ₂ b) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := f (φ₁ a))).contMDiffAt
          (by rw [show g (φ₂ b) = f (φ₁ a) from hEq.symm]
              exact e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (φ₂ b) hg)
  have hfd1 : fderiv ℝ (e ∘ (f ∘ φ₁)) a = (fderiv ℝ (e ∘ f) (φ₁ a)).comp (fderiv ℝ φ₁ a) :=
    fderiv_comp a (hef.differentiableAt (by simp)) (hφ₁.differentiableAt (by simp))
  have hfd2 : fderiv ℝ (e ∘ (g ∘ φ₂)) b = (fderiv ℝ (e ∘ g) (φ₂ b)).comp (fderiv ℝ φ₂ b) :=
    fderiv_comp b (heg.differentiableAt (by simp)) (hφ₂.differentiableAt (by simp))
  change LinearMap.range (fderiv ℝ (e ∘ (f ∘ φ₁)) a).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ (g ∘ φ₂)) b).toLinearMap = ⊤
  rw [hfd1, hfd2, eq_top_iff]
  intro y _
  have hym : y ∈ LinearMap.range (fderiv ℝ (e ∘ f) (φ₁ a)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ g) (φ₂ b)).toLinearMap := by
    change _ = ⊤ at hbase; rw [hbase]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hym with ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, hsum⟩
  obtain ⟨u', hu'⟩ := hs₁ u
  obtain ⟨v', hv'⟩ := hs₂ v
  refine Submodule.mem_sup.mpr ⟨_, ⟨u', rfl⟩, _, ⟨v', rfl⟩, ?_⟩
  change fderiv ℝ (e ∘ f) (φ₁ a) (fderiv ℝ φ₁ a u') +
    fderiv ℝ (e ∘ g) (φ₂ b) (fderiv ℝ φ₂ b v') = y
  rw [hu', hv']; exact hsum

/-- Step 5 helper: selects full-width outer band thresholds `a_band k ∈ (a_fl k, 1/2)` whose
images `W_k.framing '' {a_band k ≤ ‖p.1‖}` are pairwise disjoint and avoid all
`swarmClosedTorusCarrier m`, all `capSmooth m c`, and all foreign `W_m.core`. -/
private lemma s1n_exists_outer_bands
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (a_fl : Qv.Q.S.κ → ℝ) (hfl_lt : ∀ k, a_fl k < 1 / 2) :
    ∃ a_band : Qv.Q.S.κ → ℝ,
      (∀ k, a_fl k < a_band k ∧ a_band k < 1 / 2) ∧
      (Pairwise fun k l : Qv.Q.S.κ =>
        Disjoint ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_band k ≤ ‖(p.1 : Euc 2)‖})
          ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | a_band l ≤ ‖(p.1 : Euc 2)‖})) ∧
      (∀ k m, Disjoint
        ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_band k ≤ ‖(p.1 : Euc 2)‖})
        (Qv.swarmClosedTorusCarrier m)) ∧
      (∀ k m c, Disjoint
        ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_band k ≤ ‖(p.1 : Euc 2)‖})
        (Set.range (Qv.capSmooth m c).disc.framing)) ∧
      (∀ k m, k ≠ m → Disjoint
        ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_band k ≤ ‖(p.1 : Euc 2)‖})
        (Set.range (Qv.Q.S.whitney m).core)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A₁ : Set StandardHandle := {p | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  have hA₁_cl : IsClosed A₁ :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  let A (k : Qv.Q.S.κ) : Set M := (Qv.Q.S.whitney k).framing '' A₁
  have hA_col : ∀ k, A k ⊆ Set.range (Qv.Q.S.outerCollar k).collarMap :=
    fun k => Qv.Q.protected_band_subset_collar k
  obtain ⟨N, _, hAN, _, hN_pw, _, _⟩ := exists_disjoint_controlled_compact_nbhds
    P.continuous_r P.proper_r Qv.Q.S.isClosed_obstacleW
    (fun k => hA₁_cl.isCompact.image (Qv.Q.S.whitney k).framing.continuous)
    (fun k => (Qv.Q.S.whitney k).disjoint_K.mono_left (Set.image_subset_range _ _))
    (fun k l hkl => (Qv.Q.S.outerCollar_pw hkl).mono (hA_col k) (hA_col l))
    (Qv.Q.S.whitney_lf.subset fun k => Set.image_subset_range _ _)
    (fun k => hasControlDiameter_mono_radius
      (fun t => chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η)
        (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) t)
      ((Qv.Q.S.whitney_small k).mono (Set.image_subset_range _ _)))
  let Z_tor : Set M := ⋃ (m : Qv.Q.S.κ) (_ : True), Qv.swarmClosedTorusCarrier m
  have hZtor_cl : IsClosed Z_tor := s1n_isClosed_torusCarriers_sub Qv hLift (fun _ => True)
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  have hZcaps_cl : IsClosed Z_caps := s1n_isClosed_caps_union Qv
  have hpick (k : Qv.Q.S.κ) : ∃ a : ℝ, a_fl k < a ∧ a < 1 / 2 ∧
      (Qv.Q.S.whitney k).framing '' {p : StandardHandle | a ≤ ‖(p.1 : Euc 2)‖} ⊆
        interior (N k) ∩ (Z_tor ∪ Z_caps ∪
          ⋃ (m : Qv.Q.S.κ) (_ : m ≠ k), Set.range (Qv.Q.S.whitney m).core)ᶜ := by
    let Zk := Z_tor ∪ Z_caps ∪ ⋃ (m : Qv.Q.S.κ) (_ : m ≠ k), Set.range (Qv.Q.S.whitney m).core
    have hZk_cl : IsClosed Zk :=
      (hZtor_cl.union hZcaps_cl).union (s1n_isClosed_whitneyCores_sub Qv (fun m => m ≠ k))
    let Uk := (Qv.Q.S.whitney k).framing ⁻¹' (interior (N k) ∩ Zkᶜ)
    have hUk_open : IsOpen Uk :=
      (isOpen_interior.inter hZk_cl.isOpen_compl).preimage (Qv.Q.S.whitney k).framing.continuous
    have hA₁_sub : A₁ ⊆ Uk := by
      intro p hp
      have hcol : (Qv.Q.S.whitney k).framing p ∈ Set.range (Qv.Q.S.outerCollar k).collarMap :=
        hA_col k ⟨p, hp, rfl⟩
      refine ⟨hAN k ⟨p, hp, rfl⟩, ?_⟩
      rintro ((ht | hc) | hw)
      · rcases Set.mem_iUnion₂.mp ht with ⟨m, _, hm⟩
        exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear m k) hm hcol
      · rcases Set.mem_iUnion₂.mp hc with ⟨m, c, q, hq⟩
        rw [Qv.capSmooth_eq m c] at hq
        have hcar : (Qv.Q.S.whitney k).framing p ∈ (Qv.Q.transverseSurface m).carrier := by
          rw [← hq]; rcases c with a | b
          · left; right; exact Set.mem_iUnion.mpr ⟨a, ⟨q, rfl⟩⟩
          · right; exact Set.mem_iUnion.mpr ⟨b, ⟨q, rfl⟩⟩
        exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear m k) hcar hcol
      · rcases Set.mem_iUnion₂.mp hw with ⟨m, hmk, hm⟩
        exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear m k hmk) hm hcol
    obtain ⟨a, ha1, ha2, hsub⟩ := s1n_exists_band_in_open hUk_open hA₁_sub (hfl_lt k)
    exact ⟨a, ha1, ha2, by rintro _ ⟨p, hp, rfl⟩; exact hsub hp⟩
  choose a_band ha_lo ha_hi ha_sub using hpick
  refine ⟨a_band, fun k => ⟨ha_lo k, ha_hi k⟩,
    fun k l hkl => (hN_pw hkl).mono
      ((ha_sub k).trans (Set.inter_subset_left.trans interior_subset))
      ((ha_sub l).trans (Set.inter_subset_left.trans interior_subset)),
    fun k m => Set.disjoint_left.mpr fun y hy hm =>
      (ha_sub k hy).2 (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨m, trivial, hm⟩))),
    fun k m c => Set.disjoint_left.mpr fun y hy hm =>
      (ha_sub k hy).2 (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, c, hm⟩))),
    fun k m hkm => Set.disjoint_left.mpr fun y hy hm =>
      (ha_sub k hy).2 (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hkm.symm, hm⟩))⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s1n_box_in_open_around_seg
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4} {R_i ε_i : ℝ}
    (hRi : 0 < R_i) (hεi : 0 < ε_i)
    (hU_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < 2 * R_i ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧
      |(euc4ToEuc2Prod p).2 1| < 2 * ε_i} ⊆ U_Ψ)
    (hU_open : IsOpen U_Ψ) (hΨ_cont : ContinuousOn Ψ U_Ψ)
    {O : Set M} (hO_open : IsOpen O)
    (hseg_O : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∈ O) :
    ∃ (R_cap ε_cap : ℝ), 0 < R_cap ∧ R_cap ≤ R_i ∧ 0 < ε_cap ∧ ε_cap ≤ ε_i ∧
      ({p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ U_Ψ) ∧
      (Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ O) := by
  let seg : ℝ → Euc4 := fun t => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
  have hseg_cont : Continuous seg :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)))
  have hK_cpt : IsCompact (seg '' Set.Icc 0 1) := isCompact_Icc.image hseg_cont
  let W : Set Euc4 := U_Ψ ∩ Ψ ⁻¹' O
  have hW_open : IsOpen W := hΨ_cont.isOpen_inter_preimage hU_open hO_open
  have hK_W : seg '' Set.Icc 0 1 ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hU_sub ⟨?_, ?_, ?_⟩, hseg_O t ht⟩
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; linarith
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp; linarith
  obtain ⟨d, hd, hth⟩ := hK_cpt.exists_thickening_subset_open hW_open hK_W
  let R_cap : ℝ := min R_i (d / 4)
  let ε_cap : ℝ := min ε_i (d / 4)
  have hRc : 0 < R_cap := lt_min hRi (by positivity)
  have hεc : 0 < ε_cap := lt_min hεi (by positivity)
  have hbox_W : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ W := by
    rintro p ⟨hy, hs0, hs1⟩
    apply hth
    let t : ℝ := max 0 (min 1 ((euc4ToEuc2Prod p).2 0))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    refine Metric.mem_thickening_iff.mpr ⟨seg t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdt : |(euc4ToEuc2Prod p).2 0 - t| ≤ ε_cap := by
      dsimp only [t]; rw [abs_le]
      rcases le_total ((euc4ToEuc2Prod p).2 0) 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]; constructor <;> linarith [hs0.1]
      · rcases le_total ((euc4ToEuc2Prod p).2 0) 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0]; constructor <;> linarith
        · rw [min_eq_left h1, max_eq_right zero_le_one]; constructor <;> linarith [hs0.2]
    have hsq : ‖p - seg t‖ ^ 2 =
        ‖(euc4ToEuc2Prod p).1‖ ^ 2 +
          ((euc4ToEuc2Prod p).2 0 - t) ^ 2 + ((euc4ToEuc2Prod p).2 1) ^ 2 := by
      have hs0' : (seg t) 0 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs1' : (seg t) 1 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs2' : (seg t) 2 = t := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs3' : (seg t) 3 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hp0 : (euc4ToEuc2Prod p).1 0 = p 0 := rfl
      have hp1 : (euc4ToEuc2Prod p).1 1 = p 1 := rfl
      have hp2 : (euc4ToEuc2Prod p).2 0 = p 2 := rfl
      have hp3 : (euc4ToEuc2Prod p).2 1 = p 3 := rfl
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hs0', hs1', hs2', hs3',
        hp0, hp1, hp2, hp3]
      ring
    have h1 : ‖(euc4ToEuc2Prod p).1‖ ≤ d / 4 := hy.trans (min_le_right _ _)
    have h2 : |(euc4ToEuc2Prod p).2 0 - t| ≤ d / 4 := hdt.trans (min_le_right _ _)
    have h3 : |(euc4ToEuc2Prod p).2 1| ≤ d / 4 := hs1.trans (min_le_right _ _)
    have ha1 : ‖(euc4ToEuc2Prod p).1‖ ^ 2 ≤ (d / 4) ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod p).1]
    have ha2 : ((euc4ToEuc2Prod p).2 0 - t) ^ 2 ≤ (d / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod p).2 0 - t)]
    have ha3 : ((euc4ToEuc2Prod p).2 1) ^ 2 ≤ (d / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod p).2 1)]
    nlinarith [norm_nonneg (p - seg t), hsq, ha1, ha2, ha3, hd]
  exact ⟨R_cap, ε_cap, hRc, min_le_left _ _, hεc, min_le_left _ _,
    hbox_W.trans Set.inter_subset_left, by rintro _ ⟨p, hp, rfl⟩; exact (hbox_W hp).2⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in
private lemma s1n_box_in_open_around_subseg
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4} {R_i ε_i a b : ℝ}
    (hRi : 0 < R_i) (hεi : 0 < ε_i) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hU_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < 2 * R_i ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧
      |(euc4ToEuc2Prod p).2 1| < 2 * ε_i} ⊆ U_Ψ)
    (hU_open : IsOpen U_Ψ) (hΨ_cont : ContinuousOn Ψ U_Ψ)
    {O : Set M} (hO_open : IsOpen O)
    (hseg_O : ∀ t ∈ Set.Icc a b, Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∈ O) :
    ∃ (R_cap ε_cap : ℝ), 0 < R_cap ∧ R_cap ≤ R_i ∧ 0 < ε_cap ∧ ε_cap ≤ ε_i ∧
      (Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (a - ε_cap) (b + ε_cap) ∧
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ O) := by
  let seg : ℝ → Euc4 := fun t => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
  have hseg_cont : Continuous seg :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)))
  have hK_cpt : IsCompact (seg '' Set.Icc a b) := isCompact_Icc.image hseg_cont
  let W : Set Euc4 := U_Ψ ∩ Ψ ⁻¹' O
  have hW_open : IsOpen W := hΨ_cont.isOpen_inter_preimage hU_open hO_open
  have hK_W : seg '' Set.Icc a b ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hU_sub ⟨?_, ?_, ?_⟩, hseg_O t ht⟩
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; linarith
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by simp; linarith [ht.1, ha0, hεi], by simp; linarith [ht.2, hb1, hεi]⟩
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp; linarith
  obtain ⟨d, hd, hth⟩ := hK_cpt.exists_thickening_subset_open hW_open hK_W
  let R_cap : ℝ := min R_i (d / 4)
  let ε_cap : ℝ := min ε_i (d / 4)
  have hRc : 0 < R_cap := lt_min hRi (by positivity)
  have hεc : 0 < ε_cap := lt_min hεi (by positivity)
  have hbox_W : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (a - ε_cap) (b + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ W := by
    rintro p ⟨hy, hs0, hs1⟩
    apply hth
    let t : ℝ := max a (min b ((euc4ToEuc2Prod p).2 0))
    have ht : t ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    refine Metric.mem_thickening_iff.mpr ⟨seg t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdt : |(euc4ToEuc2Prod p).2 0 - t| ≤ ε_cap := by
      dsimp only [t]; rw [abs_le]
      rcases le_total ((euc4ToEuc2Prod p).2 0) a with h0 | h0
      · rw [min_eq_right (h0.trans hab), max_eq_left h0]; constructor <;> linarith [hs0.1, hεc]
      · rcases le_total ((euc4ToEuc2Prod p).2 0) b with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0]; constructor <;> linarith [hεc]
        · rw [min_eq_left h1, max_eq_right hab]; constructor <;> linarith [hs0.2, hεc]
    have hsq : ‖p - seg t‖ ^ 2 =
        ‖(euc4ToEuc2Prod p).1‖ ^ 2 +
          ((euc4ToEuc2Prod p).2 0 - t) ^ 2 + ((euc4ToEuc2Prod p).2 1) ^ 2 := by
      have hs0' : (seg t) 0 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs1' : (seg t) 1 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs2' : (seg t) 2 = t := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs3' : (seg t) 3 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hp0 : (euc4ToEuc2Prod p).1 0 = p 0 := rfl
      have hp1 : (euc4ToEuc2Prod p).1 1 = p 1 := rfl
      have hp2 : (euc4ToEuc2Prod p).2 0 = p 2 := rfl
      have hp3 : (euc4ToEuc2Prod p).2 1 = p 3 := rfl
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hs0', hs1', hs2', hs3',
        hp0, hp1, hp2, hp3]
      ring
    have h1 : ‖(euc4ToEuc2Prod p).1‖ ≤ d / 4 := hy.trans (min_le_right _ _)
    have h2 : |(euc4ToEuc2Prod p).2 0 - t| ≤ d / 4 := hdt.trans (min_le_right _ _)
    have h3 : |(euc4ToEuc2Prod p).2 1| ≤ d / 4 := hs1.trans (min_le_right _ _)
    have ha1 : ‖(euc4ToEuc2Prod p).1‖ ^ 2 ≤ (d / 4) ^ 2 := by nlinarith [norm_nonneg (euc4ToEuc2Prod p).1]
    have ha2 : ((euc4ToEuc2Prod p).2 0 - t) ^ 2 ≤ (d / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod p).2 0 - t)]
    have ha3 : ((euc4ToEuc2Prod p).2 1) ^ 2 ≤ (d / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod p).2 1)]
    nlinarith [norm_nonneg (p - seg t), hsq, ha1, ha2, ha3, hd]
  exact ⟨R_cap, ε_cap, hRc, min_le_left _ _, hεc, min_le_left _ _,
    by rintro _ ⟨p, hp, rfl⟩; exact (hbox_W hp).2⟩

end Stage1NecksHelpers


section SingleGluedNeck

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Output record for a single tubed puncture `t`, fixing `r_H, R_cap, ε_cap, G` together with
all compact clearance certificates required for Step 10 simultaneous normal thinning. -/
private structure S1BuiltNeck
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {k l : Qv.Q.S.κ} (j : Fin (swarmS1Choice Qv k).g)
    {α ρ_par : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (Φ : Euc 2 ≃ₜ Euc 2) (V_arc : Set M)
    (otherT : List (Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
      SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
      SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ')) where
  r_H : ℝ
  R_cap : ℝ
  ε_cap : ℝ
  hrH_pos : 0 < r_H
  hrH_le_rad : r_H ≤ (swarmS1Choice Qv k).radiusMax j
  G : SwarmGluedNeckFamily
        (fun p : Euc4 => (Qv.Q.S.whitney l).extMap
          (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod p).2, (euc4ToEuc2Prod p).1)))
        (fun w : Euc4 => (Qv.Q.S.whitney k).extMap
          (euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) + w))
        (fun s => (swarmLiftParTorus Qv hLift l s hα hρ0 hρ).torusMap)
        1 R_cap ε_cap r_H
  htor_ext_open_and_eq : ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l G.sgnV1 hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ G.torusOpenDom ρ' ∧
      G.torusMap ρ' z = (swarmLiftParTorus Qv hLift l G.sgnV1 hα hρ0 hρ).torusMap z
  himg_split_516 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D,
      (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
        G.torusMap ρ' z ∈ G.K_neck) ∧
      (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
        G.torusMap ρ' z ∈
          (swarmLiftParTorus Qv hLift l G.sgnV1 hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
  hr_le_half_rad : G.r ≤ (swarmS1Choice Qv k).radiusMax j / 2
  hK_sub_V : G.K_neck ⊆ interior V_arc
  hK_near_γ : ∀ x ∈ G.K_neck,
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      let a := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0))
      dist (r x) (r a) < stage4PieceRadius_A3 η (r x) ∧
      dist (r a) (r x) < stage4PieceRadius_A3 η (r a)
  hK_disj_foreign_tor : ∀ m, m ≠ l → Disjoint G.K_neck (Qv.swarmClosedTorusCarrier m)
  hK_disj_other_far : ∀ e ∈ otherT,
    Disjoint G.K_neck (e.2.2.2.2.2.1.torusMap '' s1nParPuncSet (3 / 8)) ∧
    Disjoint G.K_neck (e.2.2.2.2.2.2.torusMap '' s1nParPuncSet (3 / 8))
  hK_disj_other_coreChord : ∀ e ∈ otherT,
    Disjoint G.K_neck (e.2.2.2.2.2.1.torusMap '' (torusChordMap ''
      {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ (euc4ToEuc2Prod w).2 = 0}))
  hK_disj_other_W : ∀ m, m ≠ k → Disjoint G.K_neck (Set.range (Qv.Q.S.whitney m).core)
  hK_disj_own_W_far :
    Disjoint G.K_neck
      ((Qv.Q.S.whitney k).core '' {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - (swarmS1Choice Qv k).u j‖})
  hNeck_firstHalf_avoid_512 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 9 / 32 →
      G.torusMap ρ' z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)
  hNeck_secondHalf_in_256 : ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
      9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
      G.torusMap ρ' z ∈ interior (sub24NarrowClosedShellUnionC Qv (1 / 256))
  hNeck_outer_eq : ∃ b_q : Bool, ∀ {ρ'}, 0 < ρ' → ρ' ≤ G.ρ_max →
    ∀ z ∈ torusChordOpenDom,
      1 / 4 - 1 / 1024 < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
      ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 4 + 1 / 1024 →
      ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 9 / 8 →
      G.torusMap ρ' z = (Qv.Q.S.whitney k).extMap
        (euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
          euc2ProdToEuc4 (G.r • swarmNeckU b_q (euc4ToEuc2Prod (torusChordInv z)).1,
            ρ' • (euc4ToEuc2Prod (torusChordInv z)).2))

set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Step 8 standalone builder for a single tubed puncture `(k, j)` guided along `W_l ∘ Φ`. -/
private theorem s1n_build_single_glued_neck
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {k l : Qv.Q.S.κ} (j : Fin (swarmS1Choice Qv k).g) (j_p : Fin (swarmS1Choice Qv l).g)
    (hne_p : (⟨k, j⟩ : SwarmS1PIdx Qv) ≠ ⟨l, j_p⟩)
    (hhit_p : (Qv.Q.S.whitney k).core (swarmS1PuncPt Qv ⟨k, j⟩) =
      (Qv.Q.S.whitney l).core (swarmS1PuncPt Qv ⟨l, j_p⟩))
    {α ρ_par : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    {z_end : ClosedD2}
    (hhit_end : (Qv.Q.S.whitney l).core z_end =
      (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap (torusChordMap 0))
    (htr_end : IsManifoldTransverseAt 4
      (fun q : Euc 2 => (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap
        (torusChordMap (euc2ProdToEuc4 (q, 0))))
      (discCoreMap4D (Qv.Q.S.whitney l)) 0 z_end.1)
    {Φ : Euc 2 ≃ₜ Euc 2} (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bij : ∀ s : Euc 2, Function.Bijective (fderiv ℝ Φ s))
    {ε_strip : ℝ} (hεs : 0 < ε_strip)
    (hΦ0 : Φ 0 = (swarmS1Choice Qv l).u j_p)
    (hΦ1 : Φ (WithLp.toLp 2 ![(1 : ℝ), 0]) = z_end.1)
    (hStrip_in : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      Φ s ∈ OpenD2)
    (hStrip_no_other_u : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      ∀ j' : Fin (swarmS1Choice Qv l).g, j' ≠ j_p → Φ s ≠ (swarmS1Choice Qv l).u j')
    {V_arc : Set M}
    (hγ_in_V : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) ∈ interior V_arc)
    (otherT : List (Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
      SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
      SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ'))
    (hγ_no_other_center : ∀ e ∈ otherT, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) ≠
        e.2.2.2.2.2.1.torusMap (torusChordMap 0))
    (hLF_corner : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall)
    (hStrip_first_avoid : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (3 / 5) → |s 1| ≤ ε_strip →
      discCoreMap4D (Qv.Q.S.whitney l) (Φ s) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512))
    (hStrip_second_in : ∀ s : Euc 2, s 0 ∈ Set.Icc (2 / 5) (1 + ε_strip) → |s 1| ≤ ε_strip →
      discCoreMap4D (Qv.Q.S.whitney l) (Φ s) ∈ interior (sub24NarrowClosedShellUnionC Qv (1 / 256)))
    {r_cap_par : ℝ} (hr_cap_par : 0 < r_cap_par) :
    Nonempty { bn : S1BuiltNeck Qv hLift j hα hρ0 hρ Φ V_arc otherT // bn.G.r ≤ r_cap_par } := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Wl := Qv.Q.S.whitney l
  let Wk := Qv.Q.S.whitney k
  let Ck := swarmS1Choice Qv k
  let Cl := swarmS1Choice Qv l
  let Ψ : Euc4 → M := fun p => Wl.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod p).2, (euc4ToEuc2Prod p).1))
  let F_start : Euc4 → M := fun w => Wk.extMap (euc2ProdToEuc4 (Ck.u j, 0) + w)
  let T_end (s : Bool) : SwarmLiftedParallelTorus Qv l s α ρ_par hα hρ0 hρ :=
    swarmLiftParTorus Qv hLift l s hα hρ0 hρ
  have hseg_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x : ClosedD2, x.1 = Φ (WithLp.toLp 2 ![t, 0]) ∧
      Wl.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)) = Wl.core x := by
    intro t ht
    have hm := hStrip_in (WithLp.toLp 2 ![t, 0]) (by simp; constructor <;> linarith [ht.1, ht.2])
      (by simp; linarith)
    refine ⟨⟨Φ (WithLp.toLp 2 ![t, 0]), Metric.ball_subset_closedBall hm⟩, rfl, ?_⟩
    exact Wl.extMap_eq (⟨_, Metric.ball_subset_closedBall hm⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCore_inj : Set.InjOn (fun t : ℝ => Wl.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)))
      (Set.Icc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    by_contra hne
    obtain ⟨x₁, hx₁, he₁⟩ := hseg_pt t₁ ht₁
    obtain ⟨x₂, hx₂, he₂⟩ := hseg_pt t₂ ht₂
    have hxn : x₁ ≠ x₂ := fun h => hne (by
      have := Φ.injective (hx₁.symm.trans ((congrArg Subtype.val h).trans hx₂))
      simpa using congrArg (fun u : Euc 2 => u 0) this)
    obtain ⟨j₁, hj₁⟩ := Cl.hits x₁ ⟨l, x₂, fun h => hxn (congrArg Prod.snd h),
      he₁.symm.trans (hEq.trans he₂)⟩
    obtain ⟨j₂, hj₂⟩ := Cl.hits x₂ ⟨l, x₁, fun h => hxn (congrArg Prod.snd h).symm,
      he₂.symm.trans (hEq.symm.trans he₁)⟩
    have h1eq : j₁ = j_p := by
      by_contra hjne
      exact hStrip_no_other_u _ (by simp; constructor <;> linarith [ht₁.1, ht₁.2])
        (by simp; linarith) j₁ hjne (hx₁.symm.trans hj₁.symm)
    have h2eq : j₂ = j_p := by
      by_contra hjne
      exact hStrip_no_other_u _ (by simp; constructor <;> linarith [ht₂.1, ht₂.2])
        (by simp; linarith) j₂ hjne (hx₂.symm.trans hj₂.symm)
    exact hxn (Subtype.ext (hj₁.symm.trans ((congrArg Cl.u (h1eq.trans h2eq.symm)).trans hj₂)))
  obtain ⟨R_i, ε_i, hRi, _, hεi, hεi_le, hUi_open, hΨ_cd, hΨ_bij, hΨ_inj⟩ :=
    swarmS1_guide_strip_chart Wl (Qv.Q.S.whitney_bij_fderiv l) Φ hΦ_cd hΦ_bij hεs hStrip_in hCore_inj
  let U_i : Set Euc4 := {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < 2 * R_i ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧
    |(euc4ToEuc2Prod p).2 1| < 2 * ε_i}
  have h0_Ui : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ U_i := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_zero]; linarith
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · simp; linarith
  have h1_Ui : euc2ProdToEuc4 ((0 : Euc 2), WithLp.toLp 2 ![(1 : ℝ), 0]) ∈ U_i := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_zero]; linarith
    · exact ⟨by simp; linarith, by simp; linarith⟩
    · simp; linarith
  -- Pullback germ `H_start` at `s₀ = 0`
  have hFs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_start 0) ∘ F_start) 0) := by
    let p0 : StandardHandle := (swarmS1PuncPt Qv ⟨k, j⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp0_eq : handleToEuc4 p0 = euc2ProdToEuc4 (Ck.u j, 0) := rfl
    have htr_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (Ck.u j, 0) + w) 0 :=
      contDiffAt_const.add contDiffAt_id
    have htr_fd : fderiv ℝ (fun w : Euc4 => euc2ProdToEuc4 (Ck.u j, 0) + w) 0 =
        ContinuousLinearMap.id ℝ Euc4 := by
      have := (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc4)).const_add (euc2ProdToEuc4 (Ck.u j, 0))
      exact this.fderiv
    have hF0 : F_start 0 = Wk.extMap (handleToEuc4 p0) := by dsimp only [F_start]; rw [add_zero, hp0_eq]
    have hW_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (Wk.extMap (handleToEuc4 p0)) ∘ Wk.extMap)
        (handleToEuc4 p0) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Wk.extMap (handleToEuc4 p0))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          Wk.contMDiff_extMap.contMDiffAt)
    have h0tr : (fun w : Euc4 => euc2ProdToEuc4 (Ck.u j, 0) + w) 0 = handleToEuc4 p0 := by
      dsimp only; rw [add_zero, hp0_eq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_start 0) ∘ Wk.extMap) ∘
      fun w => euc2ProdToEuc4 (Ck.u j, 0) + w) 0)
    rw [hF0, fderiv_comp (0 : Euc4) (h0tr.symm ▸ hW_cd.differentiableAt (by simp))
      (htr_cd.differentiableAt (by simp)), add_zero, hp0_eq, htr_fd, ContinuousLinearMap.comp_id]
    exact Qv.Q.S.whitney_bij_fderiv k p0
  have hFs_eq0 : F_start 0 = Ψ (euc2ProdToEuc4 (0, 0)) := by
    dsimp only [F_start, Ψ]; rw [add_zero, euc4ToEuc2Prod_euc2ProdToEuc4, hΦ0]
    have h1 := Wk.extMap_eq (swarmS1PuncPt Qv ⟨k, j⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h2 := Wl.extMap_eq (swarmS1PuncPt Qv ⟨l, j_p⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact h1.trans (hhit_p.trans h2.symm)
  have hFs_tr : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F_start (euc2ProdToEuc4 (u, 0)))
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) 0 0 := by
    have hf_eq : (fun u : Euc 2 => F_start (euc2ProdToEuc4 (u, 0))) =
        discCoreMap4D Wk ∘ (fun u : Euc 2 => Ck.u j + u) := by
      funext u; dsimp only [F_start, discCoreMap4D, Function.comp_apply]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    have hg_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) = discCoreMap4D Wl ∘ Φ := by
      funext s; dsimp only [Ψ, discCoreMap4D, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf_eq, hg_eq]
    have hne_pt : (k, swarmS1PuncPt Qv ⟨k, j⟩) ≠ (l, swarmS1PuncPt Qv ⟨l, j_p⟩) := by
      intro h; have hk : k = l := congrArg Prod.fst h; subst hk
      have hju : (swarmS1Choice Qv k).u j = (swarmS1Choice Qv k).u j_p :=
        congrArg Subtype.val (congrArg Prod.snd h)
      exact hne_p (by rw [swarmS1_u_injective Qv k hju])
    have htr0 : IsManifoldTransverseAt 4 (discCoreMap4D Wk) (discCoreMap4D Wl)
        (Ck.u j + 0) (Φ 0) := by
      rw [add_zero, hΦ0]; exact Qv.crossGeneric_v4.1 k l _ _ hne_pt
    have hw_cd : ∀ {b0 : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (W : CInfFramedDisc b0) (x : Euc 2),
        ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) x := fun W x =>
      (W.contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
    refine s1n_transverse_comp_diffeo htr0 (hw_cd Wk _) (hw_cd Wl _)
      (contDiffAt_const.add contDiffAt_id) hΦ_cd.contDiffAt ?_ (hΦ_bij 0).2
    have hfd_add : fderiv ℝ (fun u : Euc 2 => Ck.u j + u) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).const_add (Ck.u j)).fderiv
    rw [hfd_add]; exact Function.surjective_id
  obtain ⟨r_Hs, H_start, hrHs_pos, _, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_axis, hHs_lift0⟩ :=
    exists_local_pullback_germ_transverse hUi_open h0_Ui hΨ_cd (hΨ_bij _ h0_Ui)
      isOpen_univ (Set.mem_univ 0)
      (Wk.contMDiff_extMap.comp (contDiff_const.add contDiff_id).contMDiff).contMDiffOn
      hFs_bij hFs_eq0 hFs_tr
  -- Pullback germ `H_end` at `s₀ = !₂[1, 0]`
  let U_tc : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 2} ∩
    torusChordMap ⁻¹' (T_end false).torusOpenDom
  have h0_pair : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
  have htc0_eq : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap; rw [h0_pair]
    simp [chordS1, torusBaseE0]
  have h0_Utc : (0 : Euc4) ∈ U_tc := by
    refine ⟨by change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2; rw [h0_pair, norm_zero]; norm_num, ?_⟩
    change torusChordMap 0 ∈ (T_end false).torusOpenDom
    rw [htc0_eq]
    exact (T_end false).htor_dom_full ⟨torusBaseE0, torusBaseE0, 0,
      norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
  have h0_dom : torusChordMap 0 ∈ (T_end false).torusOpenDom := Set.mem_preimage.mp h0_Utc.2
  have hUtc_open : IsOpen U_tc :=
    contDiffOn_torusChordMap.continuousOn.isOpen_inter_preimage
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const) (T_end false).htor_open
  have hTe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((T_end false).torusMap ∘ torusChordMap) U_tc :=
    (T_end false).htor_cd.comp (contDiffOn_torusChordMap.mono Set.inter_subset_left).contMDiffOn
      (fun _ hw => hw.2)
  have hTe_bij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T_end false).torusMap (torusChordMap 0)) ∘
        ((T_end false).torusMap ∘ torusChordMap)) 0) := by
    have hTcd0 : ContDiffAt ℝ ∞ (chartAt Euc4 ((T_end false).torusMap (torusChordMap 0)) ∘ (T_end false).torusMap) (torusChordMap 0) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := (T_end false).torusMap (torusChordMap 0))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (torusChordMap 0)
          ((T_end false).htor_cd.contMDiffAt ((T_end false).htor_open.mem_nhds h0_dom)))
    have htc_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
      contDiffOn_torusChordMap.contDiffAt
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds h0_Utc.1)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 ((T_end false).torusMap (torusChordMap 0)) ∘
      (T_end false).torusMap) ∘ torusChordMap) 0)
    rw [fderiv_comp (0 : Euc4) (hTcd0.differentiableAt (by simp)) (htc_cd0.differentiableAt (by simp))]
    exact ((T_end false).htor_bij (torusChordMap 0) h0_dom).comp
      (swarmNeckGlue_torusChordMap_bijective_fderiv (w := 0) (by rw [h0_pair, norm_zero]; norm_num)
        (by rw [h0_pair, norm_zero]; norm_num))
  have hTe_eq0 : (T_end false).torusMap (torusChordMap 0) =
      Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![(1 : ℝ), 0])) := by
    dsimp only [Ψ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hΦ1]
    exact hhit_end.symm.trans (Wl.extMap_eq (z_end, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hTe_tr : IsManifoldTransverseAt 4
      (fun q : Euc 2 => (T_end false).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0))))
      (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) 0 (WithLp.toLp 2 ![(1 : ℝ), 0]) := by
    have hg_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) = discCoreMap4D Wl ∘ Φ := by
      funext s; dsimp only [Ψ, discCoreMap4D, Function.comp_apply]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hg_eq]
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hmem_of_eq : ∀ (S : Set Euc4) (x : Euc4), x = 0 → (0 : Euc4) ∈ S → x ∈ S := fun S x hx h0 => by rw [hx]; exact h0
    have h00U : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ U_tc := hmem_of_eq U_tc _ h00 h0_Utc
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((T_end false).torusMap ∘ torusChordMap)
        (euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2))) := hTe_cd.contMDiffAt (hUtc_open.mem_nhds h00U)
    have hι_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun q : Euc 2 => euc2ProdToEuc4 (q, (0 : Euc 2))) 0 :=
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    have hf_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun q : Euc 2 => (T_end false).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0)))) 0 := by
      have hcomp_eq : (fun q : Euc 2 => (T_end false).torusMap (torusChordMap (euc2ProdToEuc4 (q, 0)))) =
          ((T_end false).torusMap ∘ torusChordMap) ∘ fun q : Euc 2 => euc2ProdToEuc4 (q, (0 : Euc 2)) := rfl
      rw [hcomp_eq]
      exact ContMDiffAt.comp (g := (T_end false).torusMap ∘ torusChordMap)
        (f := fun q : Euc 2 => euc2ProdToEuc4 (q, (0 : Euc 2))) (0 : Euc 2) hT_cd hι_cd
    have hwl_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D Wl) (Φ (WithLp.toLp 2 ![1, 0])) :=
      (Wl.contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
    exact s1n_transverse_comp_diffeo (φ₁ := id) (φ₂ := Φ)
      (by rwa [id_eq, hΦ1]) hf_cd hwl_cd contDiffAt_id hΦ_cd.contDiffAt
      (by rw [fderiv_id]; exact Function.surjective_id) (hΦ_bij _).2
  obtain ⟨r_He, H_end, hrHe_pos, _, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_axis, hHe_lift0⟩ :=
    exists_local_pullback_germ_transverse hUi_open h1_Ui hΨ_cd (hΨ_bij _ h1_Ui)
      hUtc_open h0_Utc hTe_cd hTe_bij hTe_eq0 hTe_tr
  -- Fix `r_H`, then form the single open set `O_all` around `γ` avoiding every closed obstacle!
  let r_H : ℝ := min (min r_Hs r_He) (min (3 / 4) (Ck.radiusMax j))
  have hrH_pos : 0 < r_H := lt_min (lt_min hrHs_pos hrHe_pos) (lt_min (by norm_num) (Ck.radiusMax_pos j))
  have hrH_le_s : r_H ≤ r_Hs := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_le_e : r_H ≤ r_He := (min_le_left _ _).trans (min_le_right _ _)
  have hrH_le_34 : r_H ≤ 3 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrH_le_rad : r_H ≤ Ck.radiusMax j := (min_le_right _ _).trans (min_le_right _ _)
  -- Open neighborhood of `γ` within symmetric `stage4PieceRadius_A3 η`
  let segM (t : ℝ) : M := Wl.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0))
  let O_near : Set M := ⋃ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
    {x : M | dist (r x) (r (segM t)) < stage4PieceRadius_A3 η (r x) ∧
      dist (r (segM t)) (r x) < stage4PieceRadius_A3 η (r (segM t))}
  have hOnear_open : IsOpen O_near := isOpen_biUnion fun t _ =>
    (isOpen_lt (P.continuous_r.dist continuous_const)
      ((stage4PieceRadius_A3 η).continuous_toFun.comp P.continuous_r)).inter
    (isOpen_lt (continuous_const.dist P.continuous_r) continuous_const)
  -- Closed obstacles disjoint from `γ`
  let Z_ftor : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), Qv.swarmClosedTorusCarrier m
  have hZftor_cl : IsClosed Z_ftor := s1n_isClosed_torusCarriers_sub Qv hLift (fun m => m ≠ l)
  let Z_ownT : Set M := (T_end false).torusMap '' s1nParPuncSet (r_H / 2) ∪
    (T_end true).torusMap '' s1nParPuncSet (r_H / 2)
  have hZownT_cl : IsClosed Z_ownT :=
    ((s1n_isCompact_parPuncSet _).image_of_continuousOn
      ((T_end false).htor_cd.continuousOn.mono
        (Set.inter_subset_left.trans (T_end false).htor_dom_full))).isClosed.union
    ((s1n_isCompact_parPuncSet _).image_of_continuousOn
      ((T_end true).htor_cd.continuousOn.mono
        (Set.inter_subset_left.trans (T_end true).htor_dom_full))).isClosed
  let Z_coreChordDom : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ (euc4ToEuc2Prod w).2 = 0}
  have hZcc_cpt : IsCompact Z_coreChordDom := by
    have hcl : IsClosed Z_coreChordDom :=
      (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const)
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc4) 1) hcl fun w ⟨hq, hv⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hv, norm_zero] at hsq
    nlinarith [norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1]
  have hZcc_img_cpt : IsCompact (torusChordMap '' Z_coreChordDom) :=
    hZcc_cpt.image_of_continuousOn
      (contDiffOn_torusChordMap.continuousOn.mono fun w ⟨hq, _⟩ => by
        change ‖(euc4ToEuc2Prod w).1‖ < 2; linarith)
  have hZcc_sub_full : torusChordMap '' Z_coreChordDom ⊆ swarmFullThickTorus4D := by
    rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
    exact ⟨chordS1 ((euc4ToEuc2Prod w).1 0), chordS1 ((euc4ToEuc2Prod w).1 1),
      (euc4ToEuc2Prod w).2,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 0).trans hq).trans (by norm_num)),
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 1).trans hq).trans (by norm_num)),
      by rw [hv, norm_zero]; exact zero_le_one, rfl⟩
  let Z_otherT : Set M := ⋃ e ∈ otherT,
    (e.2.2.2.2.2.1.torusMap '' s1nParPuncSet (3 / 8) ∪
     e.2.2.2.2.2.2.torusMap '' s1nParPuncSet (3 / 8) ∪
     e.2.2.2.2.2.1.torusMap '' (torusChordMap '' Z_coreChordDom))
  have hZotherT_cl : IsClosed Z_otherT := by
    refine (Set.Finite.isClosed_biUnion (List.finite_toSet otherT)) fun e _ => ?_
    exact (((s1n_isCompact_parPuncSet _).image_of_continuousOn
        (e.2.2.2.2.2.1.htor_cd.continuousOn.mono
          (Set.inter_subset_left.trans e.2.2.2.2.2.1.htor_dom_full))).isClosed.union
      ((s1n_isCompact_parPuncSet _).image_of_continuousOn
        (e.2.2.2.2.2.2.htor_cd.continuousOn.mono
          (Set.inter_subset_left.trans e.2.2.2.2.2.2.htor_dom_full))).isClosed).union
      (hZcc_img_cpt.image_of_continuousOn
        (e.2.2.2.2.2.1.htor_cd.continuousOn.mono
          (hZcc_sub_full.trans e.2.2.2.2.2.1.htor_dom_full))).isClosed
  let Z_Wother : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ k ∧ m ≠ l), Set.range (Qv.Q.S.whitney m).core
  have hZWother_cl : IsClosed Z_Wother := s1n_isClosed_whitneyCores_sub Qv (fun m => m ≠ k ∧ m ≠ l)
  let openStrip : Set (Euc 2) := {s : Euc 2 |
    s 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧ |s 1| < 2 * ε_i}
  have hOS_open : IsOpen openStrip :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  have hΦOS_open : IsOpen (Φ '' openStrip) := Φ.isOpenMap _ hOS_open
  let Z_Wl_out : Set M := Wl.core '' {x : ClosedD2 | x.1 ∉ Φ '' openStrip ∧
    (k = l → r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖)}
  have hZWl_cl : IsClosed Z_Wl_out := by
    have hcl : IsClosed {x : ClosedD2 | x.1 ∉ Φ '' openStrip ∧
        (k = l → r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖)} := by
      refine IsClosed.inter (s₁ := {x : ClosedD2 | x.1 ∉ Φ '' openStrip})
        (s₂ := {x : ClosedD2 | k = l → r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖})
        (hΦOS_open.isClosed_compl.preimage continuous_subtype_val) ?_
      by_cases hkl : k = l
      · simp only [hkl, forall_const]
        exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      · simp only [hkl, false_implies]; exact isClosed_univ
    exact (hcl.isCompact.image Wl.core.continuous).isClosed
  let Z_Wk_far : Set M :=
    if k = l then ∅
    else Wk.core '' {x : ClosedD2 | r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖}
  have hZWk_cl : IsClosed Z_Wk_far := by
    dsimp only [Z_Wk_far]; split_ifs
    · exact isClosed_empty
    · exact ((isClosed_le continuous_const
        (continuous_subtype_val.sub continuous_const).norm).isCompact.image
        Wk.core.continuous).isClosed
  let Z_all : Set M := Z_ftor ∪ Z_ownT ∪ Z_otherT ∪ Z_Wother ∪ Z_Wl_out ∪ Z_Wk_far
  have hZall_cl : IsClosed Z_all :=
    ((((hZftor_cl.union hZownT_cl).union hZotherT_cl).union hZWother_cl).union hZWl_cl).union hZWk_cl
  -- Helper: any double point on `γ` with `(m, y) ≠ (l, x_t)` MUST be `(k, u_{k, j})`!
  have hγ_dp : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : Qv.Q.S.κ} {y : ClosedD2},
      (m, y) ≠ (l, ⟨Φ (WithLp.toLp 2 ![t, 0]),
        Metric.ball_subset_closedBall (hStrip_in _ (by simp; constructor <;> linarith [ht.1, ht.2])
          (by simp; linarith))⟩) →
      (Qv.Q.S.whitney m).core y = segM t →
      (m, y) = (k, swarmS1PuncPt Qv ⟨k, j⟩) := by
    intro t ht m y hne hy
    obtain ⟨xt, hxt, he⟩ := hseg_pt t ht
    have hxt_eq : xt = ⟨Φ (WithLp.toLp 2 ![t, 0]),
        Metric.ball_subset_closedBall (hStrip_in _ (by simp; constructor <;> linarith [ht.1, ht.2])
          (by simp; linarith))⟩ := Subtype.ext hxt
    rw [← hxt_eq] at hne
    have hEq_core : Wl.core xt = (Qv.Q.S.whitney m).core y := he.symm.trans hy.symm
    obtain ⟨j', hj'⟩ := Cl.hits xt ⟨m, y, Ne.symm hne, hEq_core⟩
    have hj'_eq : j' = j_p := by
      by_contra hjn
      exact hStrip_no_other_u _ (by simp; constructor <;> linarith [ht.1, ht.2])
        (by simp; linarith) j' hjn (hxt.symm.trans hj'.symm)
    have hxt_jp : xt = swarmS1PuncPt Qv ⟨l, j_p⟩ :=
      Subtype.ext (hj'.symm.trans (by rw [hj'_eq]; rfl))
    rw [hxt_jp] at hEq_core hne
    by_contra hmk
    have hne_kl : (l, swarmS1PuncPt Qv ⟨l, j_p⟩) ≠ (k, swarmS1PuncPt Qv ⟨k, j⟩) := by
      intro h; have hk : l = k := congrArg Prod.fst h; subst hk
      have hj_eq : j = j_p :=
        swarmS1_u_injective Qv l (congrArg Subtype.val (congrArg Prod.snd h)).symm
      exact hne_p (by rw [hj_eq])
    exact Qv.crossGeneric_v4.2 l k m _ _ _ hne_kl (Ne.symm hne) (Ne.symm hmk) hhit_p.symm hEq_core
  let O_all : Set M := interior V_arc ∩ O_near ∩ Z_allᶜ
  have hOall_open : IsOpen O_all := (isOpen_interior.inter hOnear_open).inter hZall_cl.isOpen_compl
  have hseg_O : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∈ O_all := by
    intro t ht
    have hpt : Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) = segM t := by
      dsimp only [Ψ, segM]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hpt]
    obtain ⟨xt, hxt, he⟩ := hseg_pt t ht
    refine ⟨⟨hγ_in_V t ht, Set.mem_iUnion₂.mpr ⟨t, ht, by
      simp [(stage4PieceRadius_A3 η).pos]⟩⟩, ?_⟩
    rintro (((((h1 | h2) | h3) | h4) | h5) | h6)
    · rcases Set.mem_iUnion₂.mp h1 with ⟨m, hml, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
        hm ⟨xt, he.symm⟩
    · rcases h2 with h2 | h2
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv (T_end false) (half_pos hrH_pos) l)
          h2 ⟨xt, he.symm⟩
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv (T_end true) (half_pos hrH_pos) l)
          h2 ⟨xt, he.symm⟩
    · rcases Set.mem_iUnion₂.mp h3 with ⟨e, heL, (he1 | he2) | he3⟩
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv e.2.2.2.2.2.1 (by norm_num) l)
          he1 ⟨xt, he.symm⟩
      · exact Set.disjoint_left.mp (s1n_parTorus_punctured_disj_whitney Qv e.2.2.2.2.2.2 (by norm_num) l)
          he2 ⟨xt, he.symm⟩
      · exact hγ_no_other_center e heL t ht
          (s1n_parTorus_coreChord_inter_whitney Qv e.2.2.2.2.2.1 he3 ⟨xt, he.symm⟩)
    · rcases Set.mem_iUnion₂.mp h4 with ⟨m, ⟨hmk, hml⟩, y, hy⟩
      have hdp := hγ_dp ht (m := m) (y := y) (fun h => hml (congrArg Prod.fst h)) hy
      exact hmk (congrArg Prod.fst hdp)
    · rcases h5 with ⟨y, ⟨hy_out, hy_far⟩, hy⟩
      have hne_y : y.1 ≠ Φ (WithLp.toLp 2 ![t, 0]) := fun h => hy_out
        ⟨WithLp.toLp 2 ![t, 0], ⟨by simp; constructor <;> linarith [ht.1, ht.2], by simp; linarith⟩,
          h.symm⟩
      have hdp := hγ_dp ht (m := l) (y := y) (fun h => hne_y (congrArg Subtype.val (congrArg Prod.snd h))) hy
      have hkl : k = l := (congrArg Prod.fst hdp).symm
      subst hkl
      have hyu : y.1 = Ck.u j := congrArg Subtype.val (congrArg Prod.snd hdp)
      have := hy_far rfl; rw [hyu, sub_self, norm_zero] at this; linarith
    · dsimp only [Z_Wk_far] at h6
      split_ifs at h6 with hkl
      · exact h6
      · rcases h6 with ⟨y, hy_far, hy⟩
        have hdp := hγ_dp ht (m := k) (y := y) (fun h => hkl (congrArg Prod.fst h)) hy
        have hyu : y.1 = Ck.u j := congrArg Subtype.val (congrArg Prod.snd hdp)
        change r_H / 2 ≤ ‖y.1 - Ck.u j‖ at hy_far
        rw [hyu, sub_self, norm_zero] at hy_far; linarith
  obtain ⟨R_cap0, ε_cap0, hRcap0, _, hεcap0, _, hbox_sub0, hbox_O0⟩ :=
    s1n_box_in_open_around_seg hRi hεi (fun _ hp => hp) hUi_open hΨ_cd.continuousOn hOall_open hseg_O
  obtain ⟨R_cap1, ε_cap1, hRcap1, _, hεcap1, _, hbox_1⟩ :=
    s1n_box_in_open_around_subseg hRi hεi (le_rfl : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (by norm_num : (3 / 5 : ℝ) ≤ 1) (fun _ hp => hp) hUi_open hΨ_cd.continuousOn
      (sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hLF_corner).isOpen_compl
      (fun t ht => by
        dsimp only
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hStrip_first_avoid (WithLp.toLp 2 ![t, 0])
          ⟨by simp; linarith [ht.1, hεs], by simp; exact ht.2⟩ (by simp; exact hεs.le))
  obtain ⟨R_cap2, ε_cap2, hRcap2, _, hεcap2, _, hbox_2⟩ :=
    s1n_box_in_open_around_subseg hRi hεi (by norm_num : (0 : ℝ) ≤ 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1)
      (le_rfl : (1 : ℝ) ≤ 1) (fun _ hp => hp) hUi_open hΨ_cd.continuousOn
      (isOpen_interior (s := sub24NarrowClosedShellUnionC Qv (1 / 256)))
      (fun t ht => by
        dsimp only
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hStrip_second_in (WithLp.toLp 2 ![t, 0])
          ⟨by simp; exact ht.1, by simp; linarith [ht.2, hεs]⟩ (by simp; exact hεs.le))
  let R_cap : ℝ := min R_cap0 (min R_cap1 R_cap2)
  let ε_cap : ℝ := min ε_cap0 (min (min ε_cap1 ε_cap2) (1 / 10))
  have hRcap : 0 < R_cap := lt_min hRcap0 (lt_min hRcap1 hRcap2)
  have hεcap : 0 < ε_cap := lt_min hεcap0 (lt_min (lt_min hεcap1 hεcap2) (by norm_num))
  have hR_le0 : R_cap ≤ R_cap0 := min_le_left _ _
  have hR_le1 : R_cap ≤ R_cap1 := (min_le_right _ _).trans (min_le_left _ _)
  have hR_le2 : R_cap ≤ R_cap2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε_le0 : ε_cap ≤ ε_cap0 := min_le_left _ _
  have hε_le1 : ε_cap ≤ ε_cap1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε_le2 : ε_cap ≤ ε_cap2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε_le10 : ε_cap ≤ 1 / 10 := (min_le_right _ _).trans (min_le_right _ _)
  have hbox_sub : {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ U_i := fun p hp =>
    hbox_sub0 ⟨hp.1.trans hR_le0, ⟨by linarith [hp.2.1.1, hε_le0], by linarith [hp.2.1.2, hε_le0]⟩, hp.2.2.trans hε_le0⟩
  have hbox_O : Ψ '' {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap ∧
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (1 + ε_cap) ∧
      |(euc4ToEuc2Prod p).2 1| ≤ ε_cap} ⊆ O_all := by
    rintro _ ⟨p, hp, rfl⟩
    exact hbox_O0 ⟨p, ⟨hp.1.trans hR_le0, ⟨by linarith [hp.2.1.1, hε_le0], by linarith [hp.2.1.2, hε_le0]⟩, hp.2.2.trans hε_le0⟩, rfl⟩
  have hHs_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H, H_start w ∈ U_i ∧ Ψ (H_start w) = F_start w := by
    intro w hw
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have h := hHs_lift0 w (Metric.ball_subset_ball hrH_le_s hw)
    rwa [h00, zero_add] at h
  obtain ⟨Gext, hGr_le, _⟩ := sub24Prot_exists_glued_neck_torus_chart_4d_halfway (L := 1)
    zero_lt_one hRcap hεcap hrH_pos hrH_le_34 (lt_min (half_pos (Ck.radiusMax_pos j)) hr_cap_par) zero_lt_one
    hUi_open hΨ_cd hΨ_bij hΨ_inj hbox_sub
    (hHs_cd.mono (Metric.ball_subset_ball hrH_le_s)) hHs0 hHs_bij hAs_bij
    (fun u hu1 hu2 => hHs_axis u hu1 (hu2.trans_le hrH_le_s)) hHs_lift
    (fun s => (T_end s).htor_open) (fun s => (T_end s).htor_dom_full)
    (fun s => (T_end s).htor_cd) (fun s => (T_end s).htor_bij) (fun s => (T_end s).htor_inj_full)
    (fun s _ _ _ hθ hφ hw => swarmLiftParTorus_flip_eq Qv hLift l s hα hρ0 hρ hθ hφ hw)
    (hHe_cd.mono (Metric.ball_subset_ball hrH_le_e)) hHe0 hHe_bij hAe_bij
    (fun u hu1 hu2 => hHe_axis u hu1 (hu2.trans_le hrH_le_e))
    (fun w hw => hHe_lift0 w (Metric.ball_subset_ball hrH_le_e hw))
    (fun s => Set.disjoint_left.mpr fun y hy hT => by
      have hnot := (hbox_O hy).2
      apply hnot; left; left; left; left; right
      cases s
      · exact Or.inl hT
      · exact Or.inr hT)
  let G := Gext.toBase
  have hK_O : G.K_neck ⊆ O_all :=
    G.hK_sub_box.trans ((Set.image_mono (by exact fun _ hp => hp.2)).trans hbox_O)
  have hK_disj_Wl_strip : ∀ x : ClosedD2, x.1 ∈ Φ '' openStrip → Wl.core x ∉ G.K_neck := by
    rintro x ⟨s, hs, hsx⟩ hmem
    rcases G.hK_sub_box hmem with ⟨p, ⟨hyp, hpR, hps0, hps1⟩, hpEq⟩
    have hp_Ui : p ∈ U_i := hbox_sub ⟨hpR, hps0, hps1⟩
    have h0s_Ui : euc2ProdToEuc4 ((0 : Euc 2), s) ∈ U_i := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_zero]; linarith
      · exact hs.1
      · exact hs.2
    have h0s_eq : Ψ (euc2ProdToEuc4 (0, s)) = Wl.core x := by
      dsimp only [Ψ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hsx]
      exact Wl.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpeq := hΨ_inj hp_Ui h0s_Ui (hpEq.trans h0s_eq.symm)
    have hp1 : (euc4ToEuc2Prod p).1 = 0 := by
      rw [hpeq, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hp1, norm_zero] at hyp; linarith [G.hy_pos]
  exact ⟨⟨{
    r_H := r_H
    R_cap := R_cap
    ε_cap := ε_cap
    hrH_pos := hrH_pos
    hrH_le_rad := hrH_le_rad
    G := G
    htor_ext_open_and_eq := by
      -- Rewrite both abbreviations first, so that the two statements agree literally.
      have h (ρ' : ℝ) (h0 : 0 < ρ') (h1 : ρ' ≤ Gext.toBase.ρ_max) := Gext.htor_ext_open_and_eq h0 h1
      have hT : T_end Gext.toBase.sgnV1 = swarmLiftParTorus Qv hLift l Gext.toBase.sgnV1 hα hρ0 hρ := rfl
      have hG : Gext.toBase = G := rfl
      rw [hT, hG] at h
      -- The two sides still differ in the names of local abbreviations. Compare the sets and the maps themselves:
      -- comparing memberships would unfold all the formulas.
      intro ρ' h0 h1 z hz h7
      have r := h ρ' h0 h1 z ⟨hz.1, Set.mem_of_mem_of_subset hz.2 (Eq.subset rfl)⟩ h7
      exact ⟨Set.mem_of_mem_of_subset r.1 (Eq.subset rfl), r.2.trans (congrFun rfl z)⟩
    himg_split_516 := Gext.himg_split_516
    hr_le_half_rad := hGr_le.trans (min_le_left _ _)
    hK_sub_V := fun _ hx => (hK_O hx).1.1
    hK_near_γ := fun x hx => by
      rcases Set.mem_iUnion₂.mp (hK_O hx).1.2 with ⟨t, ht, h1, h2⟩
      exact ⟨t, ht, h1, h2⟩
    hK_disj_foreign_tor := fun m hml => Set.disjoint_left.mpr fun y hy hm =>
      (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨m, hml, hm⟩))))))
    hK_disj_other_far := fun e he =>
      ⟨Set.disjoint_left.mpr fun y hy hm =>
        (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inl (Or.inl hm)⟩))))),
       Set.disjoint_left.mpr fun y hy hm =>
        (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inl (Or.inr hm)⟩)))))⟩
    hK_disj_other_coreChord := fun e he => Set.disjoint_left.mpr fun y hy hm =>
      (hK_O hy).2 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inr hm⟩)))))
    hK_disj_other_W := fun m hmk => by
      by_cases hml : m = l
      · subst hml
        refine Set.disjoint_left.mpr ?_
        rintro y hy ⟨x, rfl⟩
        by_cases hs : x.1 ∈ Φ '' openStrip
        · exact hK_disj_Wl_strip x hs hy
        · exact (hK_O hy).2 (Or.inl (Or.inr ⟨x, ⟨hs, fun h => (hmk h.symm).elim⟩, rfl⟩))
      · exact Set.disjoint_left.mpr fun y hy hm =>
          (hK_O hy).2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, ⟨hmk, hml⟩, hm⟩))))
    hK_disj_own_W_far := by
      refine Set.disjoint_left.mpr ?_
      rintro y hy ⟨x, hxfar, rfl⟩
      by_cases hkl : k = l
      · subst hkl
        by_cases hs : x.1 ∈ Φ '' openStrip
        · exact hK_disj_Wl_strip x hs hy
        · exact (hK_O hy).2 (Or.inl (Or.inr ⟨x, ⟨hs, fun _ => hxfar⟩, rfl⟩))
      · exact (hK_O hy).2 (Or.inr (by dsimp only [Z_Wk_far]; rw [ite_eq_right hkl]; exact ⟨x, hxfar, rfl⟩))
    hNeck_firstHalf_avoid_512 := fun hρ'0 hρ'le z hz hcd hq_le => by
      rcases Gext.hNeck_firstHalf_sub hρ'0 hρ'le z hz hcd hq_le with ⟨p, ⟨hpR, hps0, hps1⟩, hpEq⟩
      rw [← hpEq]
      exact hbox_1 ⟨p, ⟨hpR.trans hR_le1,
        ⟨by linarith [hps0.1, hε_le1], by linarith [hps0.2, hε_le10, hεcap1]⟩,
        hps1.trans hε_le1⟩, rfl⟩
    hNeck_secondHalf_in_256 := fun hρ'0 hρ'le z hz hcd hq_ge hq_lt => by
      rcases Gext.hNeck_secondHalf_sub hρ'0 hρ'le z hz hcd hq_ge hq_lt with ⟨p, ⟨hpR, hps0, hps1⟩, hpEq⟩
      rw [← hpEq]
      exact hbox_2 ⟨p, ⟨hpR.trans hR_le2,
        ⟨by linarith [hps0.1, hε_le10, hεcap2], by linarith [hps0.2, hε_le2]⟩,
        hps1.trans hε_le2⟩, rfl⟩
    hNeck_outer_eq := Gext.hNeck_outer_eq
  }, hGr_le.trans (min_le_right _ _)⟩⟩

end SingleGluedNeck


section MainStage1Necks

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private lemma s1n_cast_heq {α : Type*} {β : α → Type*} {a b : α} (h : a = b) (x : β a) :
    HEq x (h ▸ x) := by subst h; rfl

private lemma s1n_eq_rec_apply {α : Type*} {β : α → Type*} {γ : Type*}
    (f : ∀ a, β a → γ) {a b : α} (h : a = b) (x : β a) :
    f b (h ▸ x) = f a x := by subst h; rfl

/-- Auxiliary `tgReflY2D` value at `0`. -/
private lemma s1n_tgReflY2D_zero (b : Bool) : tgReflY2D b 0 = 0 := by
  ext i; fin_cases i <;> simp [tgReflY2D]

omit [SecondCountableTopology M] in
/-- Auxiliary `torusMap` evaluation of a tubed puncture vs `preparedThinMap`. -/
private lemma s1n_thin_lt_band
    {K₀ : Set M} {b : FramedDiskBoundary M K₀} {W : CInfFramedDisc b} {ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : a < 1 / 2)
    (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ < a) :
    (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) =
      W.framing (p.1, ⟨ρ • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [norm_nonneg (p.2 : Euc 2), mem_closedBall_zero_iff.mp p.2.2]⟩) := by
  change W.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
  rw [preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)]
  exact W.extMap_eq (p.1, ⟨ρ • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith [norm_nonneg (p.2 : Euc 2), mem_closedBall_zero_iff.mp p.2.2]⟩)

omit [SecondCountableTopology M] in
private lemma s1n_thin_ge_band
    {K₀ : Set M} {b : FramedDiskBoundary M K₀} {W : CInfFramedDisc b} {ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (p : StandardHandle) (hp : a ≤ ‖(p.1 : Euc 2)‖) :
    (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∈
      W.framing '' {q : StandardHandle | a ≤ ‖(q.1 : Euc 2)‖} := by
  have hbd := thinNormalScale_bounds (r₀ := 2 * a) hρ1 (2 * ‖(p.1 : Euc 2)‖)
  let q : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hbd.1)]
      nlinarith [hbd.1, hbd.2, hρ0, norm_nonneg (p.2 : Euc 2), mem_closedBall_zero_iff.mp p.2.2]⟩)
  refine ⟨q, hp, ?_⟩
  change W.framing q = W.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1.1, p.2.1)))
  rw [preparedThinMap_product_eq_v3]
  exact (W.extMap_eq q).symm

set_option maxHeartbeats 4000000 in
/-- **Unconditional Stage-1 Ambient Neck Insertion (`exists_swarmTorusStage1NeckHandoff`)**:
Constructs a complete `SwarmTorusStage1NeckHandoff Qv hLift` with:
- arbitrary positive parallel-torus offset caps `α_cap l` (and `0 < α ≤ 1 / 200`),
- arbitrary positive parallel-torus normal width caps `ρ_cap l` (and `ρ_par ≤ α / 8`),
- arbitrary outer-band lower floors `a_min k < 1 / 2` (`a_min k ≤ S1.B.a k`),
- arbitrary base-thinning caps `ρ_min_cap k` (`(S1.ρ k).1 ≤ ρ_min_cap k`),
- avoidance of an arbitrary closed set `Z_neck` disjoint from
  `⋃ l, (Qv.Q.S.whitney l).core '' {x | ‖x.1‖ < 1 / 2 ∧ (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l}`
  by all routed neck compacta and all kept local-fill closed balls,
- and full avoidance of all original transverse caps `Qv.capSmooth` by every retained base, every
  kept local-fill closed ball, and every routed neck compactum! -/
private theorem sub24Prot_exists_monotone_stage1_raw_inner
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {η_sph : ControlRadius} {starSet : Qv.Q.S.κ → Set M}
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m)
    (hSph_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sph₀ m).sphere.core)
    (α_cap ρ_cap : Qv.Q.S.κ → ℝ)
    (hα_cap : ∀ l, 0 < α_cap l) (hρ_cap : ∀ l, 0 < ρ_cap l)
    (a_min : Qv.Q.S.κ → ℝ) (ha_min : ∀ k, a_min k < 1 / 2)
    (ρ_min_cap : Qv.Q.S.κ → ℝ) (hρ_min_cap : ∀ k, 0 < ρ_min_cap k)
    (δ_cap : ∀ k : Qv.Q.S.κ, Fin (swarmS1Choice Qv k).g → ℝ)
    (hδ_cap : ∀ k j, 0 < δ_cap k j)
    {Z_neck : Set M} (hZ_closed : IsClosed Z_neck)
    (hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_neck) :
    ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k, a_min k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_min_cap k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_cap k j) ∧
      (∀ k j, match S1.kind k j with
        | .localFill .. =>
            Disjoint
              ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))
              (Z_neck ∪ (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) ∪
                ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
                Set.range (Qv.capSmooth m c).disc.framing)
        | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
            0 < α ∧ α ≤ α_cap l ∧ α ≤ 1 / 200 ∧
            ρ_par ≤ ρ_cap l ∧ ρ_par ≤ α / 8 ∧
            (∃ K_n : Set M, IsCompact K_n ∧
              (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
                K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
              Disjoint K_n (Z_neck ∪ (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) ∪
                ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
                Set.range (Qv.capSmooth m c).disc.framing) ∧
              ∀ z ∈ modelPuncturedTorus4D,
                (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
                  (S1.t k).torusMap j z ∈ K_n) ∧
                (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
                  (S1.t k).torusMap j z ∈
                    (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
            (∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
              (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
              z ∈ (S1.t k).torusOpenDom j ∧
              (S1.t k).torusMap j z = (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z)) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Partition all punctures into kept (`.localFill`) and tubed (`.parallelTorus`), and
  -- enumerate the finite incoming tubed fiber on each target guide label `l`.
  obtain ⟨plan⟩ := exists_swarmS1PuncturePlan Qv
  let TIdx := SwarmS1TubedIdx plan
  let lOf (t : TIdx) : Qv.Q.S.κ := plan.targetLabel t
  have hfib_fin : ∀ l : Qv.Q.S.κ, ∃ (n : ℕ), Nonempty (Fin n ≃ {t : TIdx // lOf t = l}) := fun l => by
    have : Finite {t : TIdx // lOf t = l} := (plan.tubed_fiber_finite l).to_subtype
    exact ⟨Nat.card {t : TIdx // lOf t = l}, ⟨(Finite.equivFin _).symm⟩⟩
  choose nFib heFib_ne using hfib_fin
  let eFib (l : Qv.Q.S.κ) : Fin (nFib l) ≃ {t : TIdx // lOf t = l} := Classical.choice (heFib_ne l)
  let rOf (t : TIdx) : Fin (nFib (lOf t)) := (eFib (lOf t)).symm ⟨t, rfl⟩
  have heFib_rOf : ∀ t : TIdx, (eFib (lOf t) (rOf t)).1 = t := fun t =>
    congrArg Subtype.val ((eFib (lOf t)).apply_symm_apply ⟨t, rfl⟩)
  -- Step 2: Transverse parallel-torus hit curve `z_of l` on each `W_l.core`.
  have hhit_all := fun l => swarmS1_whitney_hits_parTorus_transverse Qv hLift l
  choose xHit αMax zOf hαMax_pos hαMax_le hxHit_eq hxHit_pos hxHit_band hxHit_uniq hzOf0 hzOf_prop
    using hhit_all
  -- Step 3: Simultaneous pairwise-disjoint parallel torus bands per label `l`.
  have ha_pos : ∀ l : Qv.Q.S.κ, 0 < min (α_cap l) (αMax l) :=
    fun l => lt_min (hα_cap l) (hαMax_pos l)
  obtain ⟨αBand, wBand, hwBand_pos, hαBand, hParSep⟩ :=
    swarm_exists_simultaneous_parallel_tori Qv hLift nFib (fun l => min (α_cap l) (αMax l)) ha_pos
  let ρPar (l : Qv.Q.S.κ) : ℝ := min (wBand l) (min (ρ_cap l) (1 / 32))
  have hρPar_pos : ∀ l, 0 < ρPar l := fun l => lt_min (hwBand_pos l) (lt_min (hρ_cap l) (by norm_num))
  have hρPar_le_w : ∀ l, ρPar l ≤ wBand l := fun l => min_le_left _ _
  have hρPar_le_cap : ∀ l, ρPar l ≤ ρ_cap l := fun l => (min_le_right _ _).trans (min_le_left _ _)
  have hρPar_le_32 : ∀ l, ρPar l ≤ 1 / 32 := fun l => (min_le_right _ _).trans (min_le_right _ _)
  have hαBand_16 : ∀ l (r : Fin (nFib l)), |αBand l r| ≤ 1 / 16 := fun l r => by
    rw [abs_of_pos (hαBand l r).1]; linarith [(hαBand l r).2.2.1]
  have hαBand_Ioc : ∀ l (r : Fin (nFib l)), αBand l r ∈ Set.Ioc 0 (αMax l) := fun l r =>
    ⟨(hαBand l r).1, (hαBand l r).2.1.trans (min_le_right _ _)⟩
  have hPar_pw : ∀ (s : ∀ l, Fin (nFib l) → Bool),
      Pairwise fun a b : Σ l, Fin (nFib l) =>
        Disjoint
          ((swarmLiftParTorus Qv hLift a.1 (s a.1 a.2) (hαBand_16 a.1 a.2)
              (hρPar_pos a.1) (hρPar_le_32 a.1)).torusMap '' swarmFullThickTorus4D)
          ((swarmLiftParTorus Qv hLift b.1 (s b.1 b.2) (hαBand_16 b.1 b.2)
              (hρPar_pos b.1) (hρPar_le_32 b.1)).torusMap '' swarmFullThickTorus4D) := fun s => by
    obtain ⟨hα', hρ', t', hpw⟩ := hParSep s (fun l _ => ρPar l) (fun l _ => hρPar_pos l)
      (fun l _ => hρPar_le_w l)
    intro a b hab
    have heqT : ∀ (c : Σ l, Fin (nFib l)),
        (t' c.1 c.2).torusMap = (swarmLiftParTorus Qv hLift c.1 (s c.1 c.2)
          (hαBand_16 c.1 c.2) (hρPar_pos c.1) (hρPar_le_32 c.1)).torusMap := fun c =>
      funext fun z => ((t' c.1 c.2).torusMap_eq z).trans
        ((swarmLiftParTorus Qv hLift c.1 (s c.1 c.2) _ _ _).torusMap_eq z).symm
    have h := hpw hab
    dsimp only at h
    rwa [heqT a, heqT b] at h
  -- Step 4: Guide radius `R_guide l < 1 / 2` dominating `bandStart l` and all `‖u j‖ + radiusMax j`.
  have hRg_ex (l : Qv.Q.S.κ) : ∃ R : ℝ, 0 < R ∧ Qv.Q.bandStart l < R ∧ R < 1 / 2 ∧
      ∀ j : Fin (swarmS1Choice Qv l).g, ‖(swarmS1Choice Qv l).u j‖ + (swarmS1Choice Qv l).radiusMax j < R := by
    let Cl := swarmS1Choice Qv l
    have hne : (Finset.univ : Finset (Fin Cl.g)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Cl.hg⟩, Finset.mem_univ _⟩
    let M0 : ℝ := max (Qv.Q.bandStart l) (Finset.univ.sup' hne fun j => ‖Cl.u j‖ + Cl.radiusMax j)
    have hM0_lt : M0 < 1 / 2 := max_lt (Qv.Q.bandStart_lt_half l)
      ((Finset.sup'_lt_iff hne).mpr fun j _ => Cl.half j)
    have hM0_ge : Qv.Q.bandStart l ≤ M0 := le_max_left _ _
    refine ⟨(M0 + 1 / 2) / 2, by linarith [Qv.Q.bandStart_pos l], by linarith, by linarith, fun j => ?_⟩
    have hj : ‖Cl.u j‖ + Cl.radiusMax j ≤ M0 :=
      (Finset.le_sup' (fun j => ‖Cl.u j‖ + Cl.radiusMax j) (Finset.mem_univ j)).trans (le_max_right _ _)
    linarith
  choose R_guide hRg_pos hRg_band hRg_half hRg_u using hRg_ex
  -- Step 5: Full-width outer bands `a_band k ∈ (max (R_guide k) (a_min k), 1 / 2)`.
  obtain ⟨a_band, hab_room, hab_pw, hab_tor, hab_caps, hab_foreign⟩ :=
    s1n_exists_outer_bands Qv hLift (fun k => max (R_guide k) (a_min k))
      (fun k => max_lt (hRg_half k) (ha_min k))
  have hab_gt_Rg : ∀ k, R_guide k < a_band k := fun k => (le_max_left _ _).trans_lt (hab_room k).1
  have hab_gt_amin : ∀ k, a_min k < a_band k := fun k => (le_max_right _ _).trans_lt (hab_room k).1
  have hab_gt_bs : ∀ k, Qv.Q.bandStart k < a_band k := fun k => (hRg_band k).trans (hab_gt_Rg k)
  have hab_lt_half : ∀ k, a_band k < 1 / 2 := fun k => (hab_room k).2
  -- Step 6: Disjoint smooth 2D guide strips `Φ_l r` inside `ball 0 (R_guide l)` on every label `l`.
  let jpOf (l : Qv.Q.S.κ) (r : Fin (nFib l)) : Fin (swarmS1Choice Qv l).g :=
    (eFib l r).2 ▸ (plan.partner (eFib l r).1.1 (eFib l r).1.2).2
  have hjp_eq : ∀ (l : Qv.Q.S.κ) (r : Fin (nFib l)),
      plan.partner (eFib l r).1.1 (eFib l r).1.2 = ⟨l, jpOf l r⟩ := fun l r => by
    have hl : (plan.partner (eFib l r).1.1 (eFib l r).1.2).1 = l := (eFib l r).2
    refine Sigma.ext hl ?_
    exact s1n_cast_heq (β := fun k => Fin (swarmS1Choice Qv k).g) (eFib l r).2
      (plan.partner (eFib l r).1.1 (eFib l r).1.2).2
  have hjp_inj : ∀ l, Function.Injective (jpOf l) := fun l r₁ r₂ hEq => by
    have hp : plan.partner (eFib l r₁).1.1 (eFib l r₁).1.2 =
        plan.partner (eFib l r₂).1.1 (eFib l r₂).1.2 := by
      rw [hjp_eq l r₁, hjp_eq l r₂, hEq]
    exact (eFib l).injective (Subtype.ext (Subtype.ext (plan.partner_inj _ _ _ _ hp)))
  have htc0_eq : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    have hc0 : chordS1 0 = torusBaseE0 := by
      ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    unfold torusChordMap; rw [h0p]; simp [hc0]
  have htc0_full : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [htc0_eq]
    exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
  have hstrips (l : Qv.Q.S.κ) :
      ∃ (Φ : Fin (nFib l) → (Euc 2 ≃ₜ Euc 2)) (ε : ℝ),
        0 < ε ∧
        (∀ r, ContDiff ℝ ∞ (Φ r) ∧ ContDiff ℝ ∞ (Φ r).symm) ∧
        (∀ r s, Function.Bijective (fderiv ℝ (Φ r) s)) ∧
        (∀ r, Φ r 0 = (swarmS1Choice Qv l).u (jpOf l r) ∧
          Φ r (WithLp.toLp 2 ![(1 : ℝ), 0]) = (zOf l (αBand l r)).1) ∧
        (∀ r (s : Euc 2), s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε →
          Φ r s ∈ Metric.ball (0 : Euc 2) (R_guide l) ∧
          Φ r s ≠ (xHit l).1 ∧
          Φ r s ≠ (sph₀ l).x_hit.1 ∧
          ∀ j' : Fin (swarmS1Choice Qv l).g, j' ≠ jpOf l r → Φ r s ≠ (swarmS1Choice Qv l).u j') ∧
        (Pairwise fun r₁ r₂ => Disjoint
          (Φ r₁ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})
          (Φ r₂ '' {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε})) ∧
        (∀ r (s : Euc 2), s 0 ∈ Set.Icc (-ε) (3 / 5) → |s 1| ≤ ε →
          discCoreMap4D (Qv.Q.S.whitney l) (Φ r s) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
        (∀ r (s : Euc 2), s 0 ∈ Set.Icc (2 / 5) (1 + ε) → |s 1| ≤ ε →
          discCoreMap4D (Qv.Q.S.whitney l) (Φ r s) ∈
            interior (sub24NarrowClosedShellUnionC Qv (1 / 256))) := by
    let Cl := swarmS1Choice Qv l
    let aPt : Fin (nFib l) → Euc 2 := fun r => Cl.u (jpOf l r)
    let bPt : Fin (nFib l) → Euc 2 := fun r => (zOf l (αBand l r)).1
    let Zl : Set (Euc 2) := {(xHit l).1, (sph₀ l).x_hit.1} ∪
      (Cl.u '' {j : Fin Cl.g | j ∉ Set.range (jpOf l)})
    have hZl_fin : Zl.Finite :=
      ((Set.finite_singleton _).union (Set.finite_singleton _)).union ((Set.toFinite _).image Cl.u)
    have hRg_lo : 7 / 16 ≤ R_guide l := by
      have h1 := hRg_band l; rw [hEx.bandStart_eq l] at h1; linarith
    have ha_not_car : ∀ r : Fin (nFib l),
        discCoreMap4D (Qv.Q.S.whitney l) (aPt r) ∉ Qv.swarmClosedTorusCarrier l := fun r => by
      have hp := hjp_eq l r
      have hnc := sub24Prot_partner_puncture_not_mem_torusCarrier hEx plan
        (eFib l r).1.1 (eFib l r).1.2 l
      rw [hp] at hnc
      have heq : discCoreMap4D (Qv.Q.S.whitney l) (aPt r) =
          (Qv.Q.S.whitney l).core (swarmS1PuncPt Qv ⟨l, jpOf l r⟩) :=
        (Qv.Q.S.whitney l).extMap_eq (swarmS1PuncPt Qv ⟨l, jpOf l r⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      rwa [heq]
    have hb_eq : ∀ r : Fin (nFib l),
        discCoreMap4D (Qv.Q.S.whitney l) (bPt r) =
          (Qv.Q.cornerChart l).chart.scaledEmbed
            (WithLp.toLp 2 ![1 + Real.sin (αBand l r) / 64, 0, 1 - Real.sin (αBand l r) / 64, 0]) := fun r => by
      have hc := ((hzOf_prop l _ (hαBand_Ioc l r)).2.2.2 (ρPar l) (hρPar_pos l)
        (hρPar_le_32 l) (hαBand_16 l r)).1
      have hcore : discCoreMap4D (Qv.Q.S.whitney l) (bPt r) =
          (Qv.Q.S.whitney l).core (zOf l (αBand l r)) :=
        (Qv.Q.S.whitney l).extMap_eq (zOf l (αBand l r), ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hcore, hc, (swarmLiftParTorus Qv hLift l false (hαBand_16 l r) (hρPar_pos l) (hρPar_le_32 l)).torusMap_eq,
        htc0_eq, swarmParTorusMap_puncture_center false (hαBand_16 l r) (hρPar_pos l) (hρPar_le_32 l)]
    have hα_inj : Function.Injective (αBand l) := fun r₁ r₂ hEq => by
      by_contra hne
      have hz : zOf l (αBand l r₁) = zOf l (αBand l r₂) := congrArg (zOf l) hEq
      have hc1 := ((hzOf_prop l _ (hαBand_Ioc l r₁)).2.2.2 (ρPar l) (hρPar_pos l)
        (hρPar_le_32 l) (hαBand_16 l r₁)).1
      have hc2 := ((hzOf_prop l _ (hαBand_Ioc l r₂)).2.2.2 (ρPar l) (hρPar_pos l)
        (hρPar_le_32 l) (hαBand_16 l r₂)).1
      exact Set.disjoint_left.mp
        (hPar_pw (fun _ _ => false) (show (⟨l, r₁⟩ : Σ l, Fin (nFib l)) ≠ ⟨l, r₂⟩ from
          fun he => hne (by cases he; rfl)))
        ⟨_, htc0_full, rfl⟩ ⟨_, htc0_full, hc2.symm.trans ((congrArg _ hz).symm.trans hc1)⟩
    obtain ⟨Φ, ε, hε, _, hcd, hbij, hend, hin, hpw, hfirst, hsecond⟩ :=
      sub24Prot_exists_twoShell_guideStrips Qv hLift hEx l hRg_lo (hRg_half l).le
        (nFib l) aPt bPt (αBand l) hZl_fin
        (fun r => mem_ball_zero_iff.mpr (by linarith [hRg_u l (jpOf l r), Cl.radiusMax_pos (jpOf l r)]))
        ha_not_car
        (fun r => by
          rintro ((hx | hs) | ⟨j, hj, hju⟩)
          · have hcl := Cl.private_hit_clear (xHit l) (hxHit_eq l) (jpOf l r)
            rw [← hx, sub_self, norm_zero] at hcl; linarith [Cl.radiusMax_pos (jpOf l r)]
          · have hcl := (sph₀ l).x_hit_radMax (jpOf l r)
            change Cl.radiusMax (jpOf l r) < ‖(sph₀ l).x_hit.1 - Cl.u (jpOf l r)‖ at hcl
            rw [← hs, sub_self, norm_zero] at hcl; linarith [Cl.radiusMax_pos (jpOf l r)]
          · exact hj ⟨r, (swarmS1_u_injective Qv l hju).symm⟩)
        (fun r₁ r₂ h => hjp_inj l (swarmS1_u_injective Qv l h))
        (fun r => (hαBand l r).1)
        (fun r => (hαBand l r).2.2.1)
        hα_inj
        (fun r => mem_closedBall_zero_iff.mp (zOf l (αBand l r)).2)
        hb_eq
        (fun r => by
          rintro ((hx | hs) | ⟨j, _, hju⟩)
          · exact (hzOf_prop l _ (hαBand_Ioc l r)).2.1 (Subtype.ext hx)
          · have hc := ((hzOf_prop l _ (hαBand_Ioc l r)).2.2.2 (ρPar l) (hρPar_pos l)
              (hρPar_le_32 l) (hαBand_16 l r)).1
            have hmem_sh : (Qv.Q.S.whitney l).core (zOf l (αBand l r)) ∈ s24cParTorusShellUnion Qv := by
              rw [hc]
              exact sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 256)
                (sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift (by norm_num) l false
                  (hαBand l r).1 (hαBand l r).2.2.1 (hρPar_pos l)
                  ((hρPar_le_w l).trans (hαBand l r).2.2.2) ⟨_, htc0_full, rfl⟩)
            have hzeq : zOf l (αBand l r) = (sph₀ l).x_hit := Subtype.ext hs
            exact (sph₀ l).x_hit_not_mem_shellUnion (hzeq ▸ hmem_sh)
          · exact (hzOf_prop l _ (hαBand_Ioc l r)).2.2.1 j hju.symm)
    refine ⟨Φ, ε, hε, hcd, hbij, hend, fun r s hs0 hs1 => ?_, hpw, hfirst, hsecond⟩
    obtain ⟨hball, hnotZ⟩ := hin r s hs0 hs1
    refine ⟨hball, fun hx => hnotZ (Or.inl (Or.inl hx)), fun hs => hnotZ (Or.inl (Or.inr hs)), fun j' hj' hEq => ?_⟩
    by_cases hmem : j' ∈ Set.range (jpOf l)
    · rcases hmem with ⟨r', hr'⟩
      have hne_rr' : r ≠ r' := fun h => hj' (by rw [← hr', h])
      have h0in : (0 : Euc 2) ∈ {s : Euc 2 | s 0 ∈ Set.Icc (-ε) (1 + ε) ∧ |s 1| ≤ ε} :=
        ⟨by simp; constructor <;> linarith, by simp; linarith⟩
      have h0eq : Φ r' 0 = Cl.u (jpOf l r') := (hend r').1
      exact Set.disjoint_left.mp (hpw hne_rr') ⟨s, ⟨hs0, hs1⟩, rfl⟩
        ⟨0, h0in, h0eq.trans (by rw [hr', ← hEq])⟩
    · exact hnotZ (Or.inr ⟨j', hmem, hEq.symm⟩)
  choose ΦStrip εStrip hεStrip_pos hΦStrip_cd hΦStrip_bij hΦStrip_end hΦStrip_in hΦStrip_pw
    hΦStrip_first hΦStrip_second using hstrips
  -- Step 7: Compact pairwise-disjoint locally-finite neighborhoods `V_arc t` of the guide arcs `γ t`.
  let segPt (t : TIdx) (u : ℝ) : Euc 2 := ΦStrip (lOf t) (rOf t) (WithLp.toLp 2 ![u, 0])
  let segM (t : TIdx) (u : ℝ) : M := (Qv.Q.S.whitney (lOf t)).extMap (euc2ProdToEuc4 (segPt t u, 0))
  let γArc (t : TIdx) : Set M := segM t '' Set.Icc (0 : ℝ) 1
  have hseg_core : ∀ (t : TIdx) {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 →
      ∃ x : ClosedD2, x.1 = segPt t u ∧ ‖(x : Euc 2)‖ < R_guide (lOf t) ∧
        segM t u = (Qv.Q.S.whitney (lOf t)).core x ∧
        x.1 ≠ (xHit (lOf t)).1 ∧
        x.1 ≠ (sph₀ (lOf t)).x_hit.1 ∧
        ∀ j', j' ≠ jpOf (lOf t) (rOf t) → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j' := fun t u hu => by
    have hin := hΦStrip_in (lOf t) (rOf t) (WithLp.toLp 2 ![u, 0])
      (by simp; constructor <;> linarith [hu.1, hu.2, hεStrip_pos (lOf t)])
      (by simp; linarith [hεStrip_pos (lOf t)])
    have hn : ‖segPt t u‖ < R_guide (lOf t) := mem_ball_zero_iff.mp hin.1
    let x : ClosedD2 := ⟨segPt t u, mem_closedBall_zero_iff.mpr (by linarith [hRg_half (lOf t)])⟩
    exact ⟨x, rfl, hn, (Qv.Q.S.whitney (lOf t)).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩),
      hin.2.1, hin.2.2.1, hin.2.2.2⟩
  let K_sph : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core
  have hKsph_cl : IsClosed K_sph :=
    hSph_lf.isClosed_iUnion fun m => (isCompact_range (sph₀ m).sphere.core.continuous).isClosed
  have hWhit_not_Ksph : ∀ (l : Qv.Q.S.κ) (x : ClosedD2), x.1 ≠ (sph₀ l).x_hit.1 →
      (Qv.Q.S.whitney l).core x ∉ K_sph := fun l x hne hmem => by
    rcases Set.mem_iUnion.mp hmem with ⟨m, y, hy⟩
    by_cases hml : m = l
    · subst hml
      have hyp : y = swarmContractionHitPole := (sph₀ m).hit_unique y ⟨x, hy.symm⟩
      have hcore : (Qv.Q.S.whitney m).core (sph₀ m).x_hit = (Qv.Q.S.whitney m).core x := by
        rw [← (sph₀ m).hit_eq, ← hyp, hy]
      have hbad : (sph₀ m).x_hit ∈ Qv.Q.whitneyBad m :=
        ⟨m, x, fun h => hne (congrArg Subtype.val (congrArg Prod.snd h)).symm, hcore⟩
      obtain ⟨j', hj'⟩ := (swarmS1Choice Qv m).hits (sph₀ m).x_hit hbad
      have hrm := (sph₀ m).x_hit_radMax j'
      rw [← hj', sub_self, norm_zero] at hrm
      linarith [(swarmS1Choice Qv m).radiusMax_pos j']
    · exact Set.disjoint_left.mp ((sph₀ m).clear_foreignWhit l hml) ⟨y, rfl⟩ ⟨x, hy.symm⟩
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  let Z_col : Set M := ⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap
  let Z_band : Set M := ⋃ m : Qv.Q.S.κ, (Qv.Q.S.whitney m).framing '' {p : StandardHandle | a_band m ≤ ‖(p.1 : Euc 2)‖}
  have hZband_cl : IsClosed Z_band :=
    (Qv.Q.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (Qv.Q.S.whitney m).framing.continuous).isClosed
  let K_arc : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_col ∪ Z_caps ∪ Z_band ∪ (Z_neck ∪ K_sph)
  have hKarc_cl : IsClosed K_arc :=
    (((Qv.Q.S.isClosed_obstacleW.union (s1n_isClosed_outerCollars_union Qv)).union
      (s1n_isClosed_caps_union Qv)).union hZband_cl).union (hZ_closed.union hKsph_cl)
  have hγ_sub_W : ∀ t : TIdx, γArc t ⊆ Set.range (Qv.Q.S.whitney (lOf t)).core := by
    rintro t _ ⟨u, hu, rfl⟩
    obtain ⟨x, _, _, hx, _, _, _⟩ := hseg_core t hu
    exact ⟨x, hx.symm⟩
  have hγ_cpt : ∀ t : TIdx, IsCompact (γArc t) := fun t => by
    refine isCompact_Icc.image ((Qv.Q.S.whitney (lOf t)).contMDiff_extMap.continuous.comp ?_)
    refine euc2ProdToEuc4CLM.continuous.comp (((ΦStrip (lOf t) (rOf t)).continuous.comp ?_).prodMk continuous_const)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact continuous_const)
  have hγ_disj_K : ∀ t : TIdx, Disjoint (γArc t) K_arc := fun t => by
    rw [Set.disjoint_left]
    rintro y ⟨u, hu, rfl⟩ hmem
    obtain ⟨x, _, hxn, hx_eq, hx_noq, hx_nos, hx_nou⟩ := hseg_core t hu
    rw [hx_eq] at hmem
    rcases hmem with (((h1 | h2) | h3) | h4) | h5
    · exact Set.disjoint_left.mp (Qv.Q.S.whitney (lOf t)).disjoint_K
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ h1
    · rcases Set.mem_iUnion.mp h2 with ⟨m, hm⟩
      by_cases hml : m = lOf t
      · rw [hml] at hm
        exact s1n_central_core_disj_own_collar Qv (lOf t) (hxn.trans (hRg_half (lOf t))) hm
      · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear (lOf t) m (Ne.symm hml)) ⟨x, rfl⟩ hm
    · rcases Set.mem_iUnion₂.mp h3 with ⟨m, c, hc⟩
      rw [Qv.capSmooth_eq m c] at hc
      exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear m c) hc
        (Set.mem_iUnion.mpr ⟨lOf t, ⟨x, rfl⟩⟩)
    · rcases Set.mem_iUnion.mp h4 with ⟨m, p, hpa, hp⟩
      by_cases hml : m = lOf t
      · rw [hml] at hpa hp
        change a_band (lOf t) ≤ ‖(p.1 : Euc 2)‖ at hpa
        have hne_xp : x ≠ p.1 := fun h => by rw [h] at hxn; linarith [hab_gt_Rg (lOf t)]
        by_cases hpv : (p.2 : Euc 2) = 0
        · have hpc : (Qv.Q.S.whitney (lOf t)).framing p = (Qv.Q.S.whitney (lOf t)).core p.1 :=
            congrArg _ (Prod.ext rfl (Subtype.ext hpv))
          obtain ⟨j', hj'⟩ := (swarmS1Choice Qv (lOf t)).hits p.1
            ⟨lOf t, x, fun h => hne_xp (congrArg Prod.snd h).symm, hpc.symm.trans hp⟩
          have hlt := hRg_u (lOf t) j'
          rw [hj'] at hlt
          linarith [(swarmS1Choice Qv (lOf t)).radiusMax_pos j', hab_gt_Rg (lOf t)]
        · exact hne_xp (congrArg Prod.fst (Qv.Q.band_regular_injective (lOf t)
            (x, ⟨0, mem_closedBall_self zero_le_one⟩) p (Or.inl rfl)
            (Or.inr ((hab_gt_bs (lOf t)).le.trans hpa)) (Or.inr hpv) hp.symm))
      · exact Set.disjoint_left.mp (hab_foreign m (lOf t) hml) ⟨p, hpa, hp⟩ ⟨x, rfl⟩
    · rcases h5 with h5z | h5s
      · exact hZ_clear (lOf t) x (hxn.trans (hRg_half (lOf t)))
          (fun hq => hx_noq (congrArg Subtype.val (congrArg Prod.snd (hxHit_uniq (lOf t) (lOf t) x hq)))) h5z
      · exact hWhit_not_Ksph (lOf t) x hx_nos h5s
  have hγ_pw : Pairwise (Disjoint on γArc) := fun t₁ t₂ hne => by
    change Disjoint (γArc t₁) (γArc t₂)
    rw [Set.disjoint_left]
    rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
    obtain ⟨x₁, hx₁, _, he₁, _, _, hnou₁⟩ := hseg_core t₁ hu₁
    obtain ⟨x₂, hx₂, _, he₂, _, _, hnou₂⟩ := hseg_core t₂ hu₂
    have hkept_x : ∀ (t : TIdx) (x : ClosedD2),
        (∀ j', j' ≠ jpOf (lOf t) (rOf t) → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j') →
        ∀ j', plan.isTubed ⟨lOf t, j'⟩ = true → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j' := by
      intro t x hnou j' htub
      refine hnou j' fun h => ?_
      have hp : plan.partner t.1 t.2 = ⟨lOf t, jpOf (lOf t) (rOf t)⟩ := by
        have := hjp_eq (lOf t) (rOf t)
        simpa only [heFib_rOf t] using this
      have hk : plan.isTubed ⟨lOf t, jpOf (lOf t) (rOf t)⟩ = false := hp ▸ plan.partner_kept t.1 t.2
      rw [h, hk] at htub; exact Bool.false_ne_true htub
    have hsame := plan.kept_core_inj (lOf t₁) (lOf t₂) x₁ x₂
      (hkept_x t₁ x₁ hnou₁) (hkept_x t₂ x₂ hnou₂) (he₁.symm.trans (hEq.symm.trans he₂))
    have hl : lOf t₁ = lOf t₂ := congrArg Prod.fst hsame
    have hx_val : segPt t₁ u₁ = segPt t₂ u₂ :=
      hx₁.symm.trans ((congrArg Subtype.val (congrArg Prod.snd hsame)).trans hx₂)
    have hr_ne : (hl ▸ rOf t₁ : Fin (nFib (lOf t₂))) ≠ rOf t₂ := by
      intro hr
      have h1 : (eFib (lOf t₂) (hl ▸ rOf t₁)).1 = t₁ :=
        (s1n_eq_rec_apply (fun l r => (eFib l r).1) hl (rOf t₁)).trans (heFib_rOf t₁)
      exact hne (h1.symm.trans (by rw [hr]; exact heFib_rOf t₂))
    have hcast_seg : segPt t₁ u₁ = ΦStrip (lOf t₂) (hl ▸ rOf t₁) (WithLp.toLp 2 ![u₁, 0]) :=
      (s1n_eq_rec_apply (fun l r => ΦStrip l r (WithLp.toLp 2 ![u₁, 0])) hl (rOf t₁)).symm
    exact Set.disjoint_left.mp (hΦStrip_pw (lOf t₂) hr_ne)
      ⟨WithLp.toLp 2 ![u₁, 0], ⟨by simp; constructor <;> linarith [hu₁.1, hu₁.2, hεStrip_pos (lOf t₂)],
        by simp; linarith [hεStrip_pos (lOf t₂)]⟩, hcast_seg.symm⟩
      ⟨WithLp.toLp 2 ![u₂, 0], ⟨by simp; constructor <;> linarith [hu₂.1, hu₂.2, hεStrip_pos (lOf t₂)],
        by simp; linarith [hεStrip_pos (lOf t₂)]⟩, hx_val.symm⟩
  have hγ_lf : LocallyFinite γArc :=
    (s1n_locallyFinite_reindex Qv.Q.S.whitney_lf plan.tubed_fiber_finite).subset fun t =>
      (hγ_sub_W t).trans (by rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
  obtain ⟨V_arc, hV_cpt, hγ_V, hV_K, hV_pw, hV_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r hKarc_cl
      hγ_cpt hγ_disj_K hγ_pw hγ_lf
      (fun t => hasControlDiameter_mono_radius
        (fun s => chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η)
          (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) s)
        ((Qv.Q.S.whitney_small (lOf t)).mono
          ((hγ_sub_W t).trans (by rintro _ ⟨x, rfl⟩; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))))
  -- Step 8: Build the single glued neck `BN t` for every tubed puncture `t : TIdx`.
  let mkOtherEntry (l : Qv.Q.S.κ) (r' : Fin (nFib l)) :
      Σ' (α' ρ' : ℝ) (hα' : |α'| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ 1 / 32),
        SwarmLiftedParallelTorus Qv l false α' ρ' hα' hρ'0 hρ' ×
        SwarmLiftedParallelTorus Qv l true α' ρ' hα' hρ'0 hρ' :=
    ⟨αBand l r', ρPar l, hαBand_16 l r', hρPar_pos l, hρPar_le_32 l,
      swarmLiftParTorus Qv hLift l false (hαBand_16 l r') (hρPar_pos l) (hρPar_le_32 l),
      swarmLiftParTorus Qv hLift l true (hαBand_16 l r') (hρPar_pos l) (hρPar_le_32 l)⟩
  let otherT (t : TIdx) :=
    ((List.finRange (nFib (lOf t))).filter (· ≠ rOf t)).map (mkOtherEntry (lOf t))
  have hBN_ex (t : TIdx) :
      Nonempty { bn : S1BuiltNeck Qv hLift t.1.2 (hαBand_16 (lOf t) (rOf t))
        (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (ΦStrip (lOf t) (rOf t)) (V_arc t) (otherT t) //
        bn.G.r ≤ δ_cap t.1.1 t.1.2 } := by
    have hpt_eq : plan.partner t.1 t.2 = ⟨lOf t, jpOf (lOf t) (rOf t)⟩ := by
      have := hjp_eq (lOf t) (rOf t)
      simpa only [heFib_rOf t] using this
    have hzp := (hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) (rOf t))).2.2.2
      (ρPar (lOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (hαBand_16 (lOf t) (rOf t))
    refine s1n_build_single_glued_neck Qv hLift t.1.2 (jpOf (lOf t) (rOf t))
      (fun h => plan.partner_ne t.1 t.2 (hpt_eq.trans h.symm))
      ((plan.partner_hit t.1 t.2).trans (by rw [hpt_eq]))
      (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
      hzp.1 hzp.2
      (hΦStrip_cd (lOf t) (rOf t)).1 (hΦStrip_bij (lOf t) (rOf t)) (hεStrip_pos (lOf t))
      (hΦStrip_end (lOf t) (rOf t)).1 (hΦStrip_end (lOf t) (rOf t)).2
      (fun s hs0 hs1 => Metric.ball_subset_ball (by linarith [hRg_half (lOf t)])
        (hΦStrip_in (lOf t) (rOf t) s hs0 hs1).1)
      (fun s hs0 hs1 => (hΦStrip_in (lOf t) (rOf t) s hs0 hs1).2.2.2)
      (fun u hu => hγ_V t ⟨u, hu, rfl⟩)
      (otherT t)
      (fun e he u hu hEq => by
        rw [List.mem_map] at he
        rcases he with ⟨r', hr', rfl⟩
        have hne_r : r' ≠ rOf t := of_decide_eq_true (List.mem_filter.mp hr').2
        obtain ⟨x, hx, _, he_x, _, _, hnou⟩ := hseg_core t hu
        have hce := ((hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) r')).2.2.2
          (ρPar (lOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) (hαBand_16 (lOf t) r')).1
        have hcore_eq : (Qv.Q.S.whitney (lOf t)).core x =
            (Qv.Q.S.whitney (lOf t)).core (zOf (lOf t) (αBand (lOf t) r')) :=
          he_x.symm.trans (hEq.trans hce.symm)
        have hkept1 : ∀ j', plan.isTubed ⟨lOf t, j'⟩ = true → x.1 ≠ (swarmS1Choice Qv (lOf t)).u j' := by
          intro j' htub; refine hnou j' fun h => ?_
          have hk : plan.isTubed ⟨lOf t, jpOf (lOf t) (rOf t)⟩ = false := hpt_eq ▸ plan.partner_kept t.1 t.2
          rw [h, hk] at htub; exact Bool.false_ne_true htub
        have hkept2 : ∀ j', plan.isTubed ⟨lOf t, j'⟩ = true →
            (zOf (lOf t) (αBand (lOf t) r')).1 ≠ (swarmS1Choice Qv (lOf t)).u j' := fun j' _ =>
          (hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) r')).2.2.1 j'
        have hx_z : x.1 = (zOf (lOf t) (αBand (lOf t) r')).1 :=
          congrArg Subtype.val (congrArg Prod.snd (plan.kept_core_inj _ _ _ _ hkept1 hkept2 hcore_eq))
        have h1in : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ {s : Euc 2 |
            s 0 ∈ Set.Icc (-εStrip (lOf t)) (1 + εStrip (lOf t)) ∧ |s 1| ≤ εStrip (lOf t)} :=
          ⟨by simp; constructor <;> linarith [hεStrip_pos (lOf t)], by simp; linarith [hεStrip_pos (lOf t)]⟩
        exact Set.disjoint_left.mp (hΦStrip_pw (lOf t) hne_r.symm)
          ⟨WithLp.toLp 2 ![u, 0], ⟨by simp; constructor <;> linarith [hu.1, hu.2, hεStrip_pos (lOf t)],
            by simp; linarith [hεStrip_pos (lOf t)]⟩, rfl⟩
          ⟨WithLp.toLp 2 ![1, 0], h1in, (hΦStrip_end (lOf t) r').2.trans (hx_z.symm.trans hx)⟩)
      hEx.toFull.cornerChart_lf
      (hΦStrip_first (lOf t) (rOf t))
      (hΦStrip_second (lOf t) (rOf t))
      (hδ_cap t.1.1 t.1.2)
  let BN (t : TIdx) := (Classical.choice (hBN_ex t)).1
  have hBN_r_le_cap (t : TIdx) : (BN t).G.r ≤ δ_cap t.1.1 t.1.2 := (Classical.choice (hBN_ex t)).2
  -- Step 9: Fix puncture sizes `δ k j` and build `B` with injectivity on ALL of `swarmS1KeptDom`!
  let δ (k : Qv.Q.S.κ) : (swarmS1Choice Qv k).Sizes :=
    ⟨fun j => if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.r
              else min ((swarmS1Choice Qv k).radiusMax j / 2) (δ_cap k j),
     fun j => by
       dsimp only
       split_ifs with h
       · exact ⟨(BN ⟨⟨k, j⟩, h⟩).G.hr_pos,
           (BN ⟨⟨k, j⟩, h⟩).hr_le_half_rad.trans (by linarith [(swarmS1Choice Qv k).radiusMax_pos j])⟩
       · exact ⟨lt_min (half_pos ((swarmS1Choice Qv k).radiusMax_pos j)) (hδ_cap k j),
           (min_le_left _ _).trans (by linarith [(swarmS1Choice Qv k).radiusMax_pos j])⟩⟩
  obtain ⟨B, hBa_ge, hBρ_le, hKept⟩ :=
    swarmS1_separatedBaseFamilies_with_kept Qv plan δ a_band hab_gt_bs hab_lt_half
      hab_foreign hab_pw ρ_min_cap hρ_min_cap
  -- Step 10: Simultaneous per-label normal thinning `ρ' k : (B.base k).Thinning`.
  let T_of (t : TIdx) (s : Bool) :
      SwarmLiftedParallelTorus Qv (lOf t) s (αBand (lOf t) (rOf t)) (ρPar (lOf t))
        (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) :=
    swarmLiftParTorus Qv hLift (lOf t) s
      (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
  have hK_lf : LocallyFinite (fun t : TIdx => (BN t).G.K_neck) :=
    hV_lf.subset fun t => (BN t).hK_sub_V.trans interior_subset
  have hT_lf : LocallyFinite (fun t : TIdx =>
      (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r) :=
    (s1n_locallyFinite_reindex (f := lOf) Qv.swarm_corner_balls_lf plan.tubed_fiber_finite).subset
      fun t => by
        rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
        rw [(T_of t _).torusMap_eq z]
        exact (Qv.Q.cornerChart (lOf t)).chart.scaledEmbed_subset_imgBall
          (Qv.Q.cornerChart (lOf t)).scale_four.le
          ⟨swarmParTorusMap (BN t).G.sgnV1 (αBand (lOf t) (rOf t)) (ρPar (lOf t)) z,
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmParTorusMap_mem_ball2 (BN t).G.sgnV1
                (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t)) hz)), rfl⟩
  let Z_T_all : Set M := ⋃ t : TIdx, (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r
  have hZT_cl : IsClosed Z_T_all := hT_lf.isClosed_iUnion fun t =>
    ((s1n_isCompact_parPuncSet _).image_of_continuousOn
      ((T_of t _).htor_cd.continuousOn.mono
        (Set.inter_subset_left.trans (T_of t _).htor_dom_full))).isClosed
  have hZK_sub_cl : ∀ (Q : TIdx → Prop),
      IsClosed (⋃ (t : TIdx) (_ : Q t), (BN t).G.K_neck) := fun Q =>
    (hK_lf.subset fun t _ hx => (Set.mem_iUnion.mp hx).2).isClosed_iUnion fun t => by
      by_cases ht : Q t
      · simp only [ht, Set.iUnion_true]; exact (BN t).G.hK_compact.isClosed
      · simp only [ht, Set.iUnion_false]; exact isClosed_empty
  have hρ_ex (k : Qv.Q.S.κ) : ∃ ρ : (B.base k).Thinning,
      (∀ (j : Fin (swarmS1Choice Qv k).g) (ht : plan.isTubed ⟨k, j⟩ = true),
        ρ.1 ≤ (BN ⟨⟨k, j⟩, ht⟩).G.ρ_max) ∧
      (∀ (p : StandardHandle), ‖(p.1 : Euc 2)‖ ≤ B.a k → ‖(p.2 : Euc 2)‖ ≤ ρ.1 →
        (Qv.Q.S.whitney k).framing p ∉
          (⋃ (t : TIdx) (_ : t.1.1 ≠ k), (BN t).G.K_neck) ∪ Z_T_all ∪ Z_caps) ∧
      (∀ (j : Fin (swarmS1Choice Qv k).g) (ht : plan.isTubed ⟨k, j⟩ = true) (p : StandardHandle),
        ‖(p.1 : Euc 2)‖ ≤ B.a k →
        (BN ⟨⟨k, j⟩, ht⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ →
        ‖(p.2 : Euc 2)‖ ≤ ρ.1 →
        (Qv.Q.S.whitney k).framing p ∉ (BN ⟨⟨k, j⟩, ht⟩).G.K_neck) ∧
      (∀ (j : Fin (swarmS1Choice Qv k).g) (ht : plan.isTubed ⟨k, j⟩ = true) (q v : Euc 2),
        ‖q‖ ≤ 3 / 8 → ‖v‖ ≤ ρ.1 →
        (T_of ⟨⟨k, j⟩, ht⟩ (BN ⟨⟨k, j⟩, ht⟩).G.sgnV1).torusMap
          (torusChordMap (euc2ProdToEuc4 (q, v))) ∉
          ⋃ (t' : TIdx) (_ : t' ≠ ⟨⟨k, j⟩, ht⟩), (BN t').G.K_neck) ∧
      (∀ (j : Fin (swarmS1Choice Qv k).g), plan.isTubed ⟨k, j⟩ = false →
        ∀ (p : StandardHandle), ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j →
        ‖(p.2 : Euc 2)‖ ≤ ρ.1 → (Qv.Q.S.whitney k).framing p ∉ Z_neck ∪ K_sph) := by
    let Ck := swarmS1Choice Qv k
    let Wk := Qv.Q.S.whitney k
    -- Global base bound avoiding `Z_K_other k ∪ Z_T_all ∪ Z_caps`
    let Z_glob : Set M := (⋃ (t : TIdx) (_ : t.1.1 ≠ k), (BN t).G.K_neck) ∪ Z_T_all ∪ Z_caps
    have hZg_cl : IsClosed Z_glob :=
      ((hZK_sub_cl (fun t => t.1.1 ≠ k)).union hZT_cl).union (s1n_isClosed_caps_union Qv)
    obtain ⟨ρ_g, hρg_pos, hρg_ok⟩ := swarm_guide_normal_thinning_avoids_closed
      (X := ClosedD2) Wk.framing hZg_cl fun x hx => by
        rcases hx with (hK | hT) | hC
        · rcases Set.mem_iUnion₂.mp hK with ⟨t, htk, htK⟩
          exact Set.disjoint_left.mp ((BN t).hK_disj_other_W k htk.symm) htK ⟨x, rfl⟩
        · rcases Set.mem_iUnion.mp hT with ⟨t, htT⟩
          exact Set.disjoint_left.mp
            (s1n_parTorus_punctured_disj_whitney Qv (T_of t _) (BN t).G.hr_pos k) htT ⟨x, rfl⟩
        · rcases Set.mem_iUnion₂.mp hC with ⟨m, c, hc⟩
          rw [Qv.capSmooth_eq m c] at hc
          exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear m c) hc
            (Set.mem_iUnion.mpr ⟨k, ⟨x, rfl⟩⟩)
    -- Per-puncture bound `ρ_j j > 0`
    have hper_j (j : Fin Ck.g) : ∃ rj : ℝ, 0 < rj ∧
        (∀ (ht : plan.isTubed ⟨k, j⟩ = true), rj ≤ (BN ⟨⟨k, j⟩, ht⟩).G.ρ_max) ∧
        (∀ (ht : plan.isTubed ⟨k, j⟩ = true) (p : StandardHandle),
          (BN ⟨⟨k, j⟩, ht⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - Ck.u j‖ → ‖(p.2 : Euc 2)‖ ≤ rj →
          Wk.framing p ∉ (BN ⟨⟨k, j⟩, ht⟩).G.K_neck) ∧
        (∀ (ht : plan.isTubed ⟨k, j⟩ = true) (q v : Euc 2),
          ‖q‖ ≤ 3 / 8 → ‖v‖ ≤ rj →
          (T_of ⟨⟨k, j⟩, ht⟩ (BN ⟨⟨k, j⟩, ht⟩).G.sgnV1).torusMap
            (torusChordMap (euc2ProdToEuc4 (q, v))) ∉
            ⋃ (t' : TIdx) (_ : t' ≠ ⟨⟨k, j⟩, ht⟩), (BN t').G.K_neck) ∧
        (plan.isTubed ⟨k, j⟩ = false → ∀ (p : StandardHandle),
          ‖(p.1 : Euc 2) - Ck.u j‖ ≤ (δ k).1 j → ‖(p.2 : Euc 2)‖ ≤ rj →
          Wk.framing p ∉ Z_neck ∪ K_sph) := by
      by_cases ht : plan.isTubed ⟨k, j⟩ = true
      · let t : TIdx := ⟨⟨k, j⟩, ht⟩
        -- (d) own `W_k` far from `u j` avoids `K_neck t`
        let Xd : Set ClosedD2 := {x : ClosedD2 | (BN t).r_H / 2 ≤ ‖(x : Euc 2) - Ck.u j‖}
        have : CompactSpace Xd := isCompact_iff_compactSpace.mp
          (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
        let Fd : C(Xd × ClosedD2, M) :=
          ⟨fun p => Wk.framing (p.1.1, p.2),
            Wk.framing.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
        obtain ⟨ρd, hρd_pos, hρd_ok⟩ := swarm_guide_normal_thinning_avoids_closed Fd
          (BN t).G.hK_compact.isClosed fun x hx =>
            Set.disjoint_left.mp (BN t).hK_disj_own_W_far hx ⟨x.1, x.2, rfl⟩
        -- (f) `T_of t` mid-collar avoids `K_neck t'` (`t' ≠ t`)
        let Xf : Set (Euc 2) := Metric.closedBall 0 (3 / 8)
        have : CompactSpace Xf := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        let Ff : C(Xf × ClosedD2, M) :=
          ⟨fun p => (T_of t (BN t).G.sgnV1).torusMap (torusChordMap (euc2ProdToEuc4 (p.1.1, p.2.1))), by
            refine (T_of t _).htor_cd.continuousOn.comp_continuous ?_ fun p => ?_
            · refine contDiffOn_torusChordMap.continuousOn.comp_continuous ?_ fun p => ?_
              · exact euc2ProdToEuc4CLM.continuous.comp
                  ((continuous_subtype_val.comp continuous_fst).prodMk
                    (continuous_subtype_val.comp continuous_snd))
              · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1‖ < 2
                rw [euc4ToEuc2Prod_euc2ProdToEuc4]
                linarith [mem_closedBall_zero_iff.mp p.1.2]
            · apply (T_of t _).htor_dom_full
              have hq : ‖p.1.1‖ ≤ 3 / 8 := mem_closedBall_zero_iff.mp p.1.2
              exact ⟨chordS1 (p.1.1 0), chordS1 (p.1.1 1), p.2.1,
                norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans hq).trans (by norm_num)),
                norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans hq).trans (by norm_num)),
                mem_closedBall_zero_iff.mp p.2.2, by unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩⟩
        obtain ⟨ρf, hρf_pos, hρf_ok⟩ := swarm_guide_normal_thinning_avoids_closed Ff
          (hZK_sub_cl (fun t' => t' ≠ t)) fun q hqK => by
            rcases Set.mem_iUnion₂.mp hqK with ⟨t', ht'ne, ht'K⟩
            have hqn : ‖q.1‖ ≤ 3 / 8 := mem_closedBall_zero_iff.mp q.2
            have hθ : ‖chordS1 (q.1 0)‖ = 1 :=
              norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 0).trans hqn).trans (by norm_num))
            have hφ : ‖chordS1 (q.1 1)‖ = 1 :=
              norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1 1).trans hqn).trans (by norm_num))
            have hflip0 : Ff (q, ⟨0, mem_closedBall_self zero_le_one⟩) =
                (T_of t false).torusMap (torusChordMap (euc2ProdToEuc4 (q.1, 0))) := by
              change (T_of t (BN t).G.sgnV1).torusMap (torusThickMap _ _ 0) =
                (T_of t false).torusMap (torusThickMap _ _ 0)
              have hfl := swarmLiftParTorus_flip_eq Qv hLift (lOf t) (BN t).G.sgnV1
                (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
                hθ hφ (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
              rw [s1n_tgReflY2D_zero] at hfl
              exact hfl.symm
            rw [hflip0] at ht'K
            by_cases hl : lOf t = lOf t'
            · have hr_ne : (hl ▸ rOf t : Fin (nFib (lOf t'))) ≠ rOf t' := fun hr =>
                ht'ne (((s1n_eq_rec_apply (fun l r => (eFib l r).1) hl (rOf t)).trans
                  (heFib_rOf t)).symm.trans (by rw [hr]; exact heFib_rOf t')).symm
              have hmemL : mkOtherEntry (lOf t') (hl ▸ rOf t) ∈ otherT t' :=
                List.mem_map.mpr ⟨hl ▸ rOf t, List.mem_filter.mpr
                  ⟨List.mem_finRange _, decide_eq_true hr_ne⟩, rfl⟩
              have hcast_pt : (T_of t false).torusMap (torusChordMap (euc2ProdToEuc4 (q.1, 0))) =
                  (mkOtherEntry (lOf t') (hl ▸ rOf t)).2.2.2.2.2.1.torusMap
                    (torusChordMap (euc2ProdToEuc4 (q.1, 0))) :=
                (s1n_eq_rec_apply (fun l r => (mkOtherEntry l r).2.2.2.2.2.1.torusMap
                  (torusChordMap (euc2ProdToEuc4 (q.1, 0)))) hl (rOf t)).symm
              rw [hcast_pt] at ht'K
              exact Set.disjoint_left.mp ((BN t').hK_disj_other_coreChord _ hmemL) ht'K
                ⟨_, ⟨euc2ProdToEuc4 (q.1, 0),
                  ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hqn,
                   by rw [euc4ToEuc2Prod_euc2ProdToEuc4]⟩, rfl⟩, rfl⟩
            · exact Set.disjoint_left.mp ((BN t').hK_disj_foreign_tor (lOf t) hl) ht'K
                ((T_of t false).subset_body_union_puncture
                  ⟨_, ⟨chordS1 (q.1 0), chordS1 (q.1 1), 0, hθ, hφ, by simp, rfl⟩, rfl⟩)
        let rj : ℝ := min (min (BN t).G.ρ_max (ρd / 2)) (min (ρf / 2) 1)
        have hrj : 0 < rj := lt_min (lt_min (BN t).G.hρ_pos (half_pos hρd_pos))
          (lt_min (half_pos hρf_pos) zero_lt_one)
        refine ⟨rj, hrj, fun _ => (min_le_left _ _).trans (min_le_left _ _),
          fun _ p hp hv => hρd_ok ⟨p.1, hp⟩ p.2 (hv.trans_lt
            (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith))),
          fun _ q v hq hv => hρf_ok ⟨q, mem_closedBall_zero_iff.mpr hq⟩
            ⟨v, mem_closedBall_zero_iff.mpr (hv.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
            (hv.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith))),
          fun hf => (Bool.false_ne_true (hf.symm.trans ht)).elim⟩
      · have hf : plan.isTubed ⟨k, j⟩ = false := Bool.eq_false_iff.mpr ht
        let Xh : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2) - Ck.u j‖ ≤ (δ k).1 j}
        have : CompactSpace Xh := isCompact_iff_compactSpace.mp
          (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
        let Fh : C(Xh × ClosedD2, M) :=
          ⟨fun p => Wk.framing (p.1.1, p.2),
            Wk.framing.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
        obtain ⟨ρh, hρh_pos, hρh_ok⟩ := swarm_guide_normal_thinning_avoids_closed Fh (hZ_closed.union hKsph_cl)
          fun x hmem => by
            have hx2 : ‖(x.1 : Euc 2) - Ck.u j‖ ≤ (δ k).1 j := x.2
            rcases hmem with hz | hs
            · have hxn : ‖(x.1 : Euc 2)‖ < 1 / 2 := by
                have htri : ‖(x.1 : Euc 2)‖ ≤ ‖Ck.u j‖ + ‖(x.1 : Euc 2) - Ck.u j‖ := by
                  calc ‖(x.1 : Euc 2)‖ = ‖Ck.u j + ((x.1 : Euc 2) - Ck.u j)‖ := by abel_nf
                    _ ≤ ‖Ck.u j‖ + ‖(x.1 : Euc 2) - Ck.u j‖ := norm_add_le _ _
                linarith [hx2, Ck.size_half (δ k) j]
              have hnoq : Wk.core x.1 ≠ Qv.Q.q k := fun hq => by
                linarith [Ck.private_hit_clear x.1 hq j, hx2, ((δ k).2 j).2]
              exact hZ_clear k x.1 hxn hnoq hz
            · have hne_s : x.1.1 ≠ (sph₀ k).x_hit.1 := fun hEq => by
                have hrm := (sph₀ k).x_hit_radMax j
                change Ck.radiusMax j < ‖(sph₀ k).x_hit.1 - Ck.u j‖ at hrm
                rw [← hEq] at hrm
                linarith [hx2, ((δ k).2 j).2, hrm]
              exact hWhit_not_Ksph k x.1 hne_s hs
        refine ⟨ρh / 2, half_pos hρh_pos, fun h => (ht h).elim, fun h => (ht h).elim,
          fun h => (ht h).elim, fun _ p hp hv => hρh_ok ⟨p.1, hp⟩ p.2 (by linarith)⟩
    choose rj hrj_pos hrj_rmax hrj_d hrj_f hrj_h using hper_j
    have hne : (Finset.univ : Finset (Fin Ck.g)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Ck.hg⟩, Finset.mem_univ _⟩
    let rMin : ℝ := Finset.univ.inf' hne rj
    have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff hne).mpr fun j _ => hrj_pos j
    let ρVal : ℝ := min (min (B.base k).ρmax (ρ_g / 2)) rMin
    have hρVal_pos : 0 < ρVal := lt_min (lt_min (B.base k).ρmax_pos (half_pos hρg_pos)) hrMin_pos
    have hρVal_le_max : ρVal ≤ (B.base k).ρmax := (min_le_left _ _).trans (min_le_left _ _)
    have hρVal_lt_g : ρVal < ρ_g :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have hρVal_le_j : ∀ j, ρVal ≤ rj j := fun j =>
      (min_le_right _ _).trans (Finset.inf'_le rj (Finset.mem_univ j))
    exact ⟨⟨ρVal, hρVal_pos, hρVal_le_max⟩,
      fun j ht => (hρVal_le_j j).trans (hrj_rmax j ht),
      fun p _ hv => hρg_ok p.1 p.2 (hv.trans_lt hρVal_lt_g),
      fun j ht p _ hp hv => hrj_d j ht p hp (hv.trans (hρVal_le_j j)),
      fun j ht q v hq hv => hrj_f j ht q v hq (hv.trans (hρVal_le_j j)),
      fun j hf p hp hv => hrj_h j hf p hp (hv.trans (hρVal_le_j j))⟩
  choose ρ' hρ'_rmax hρ'_glob hρ'_ownFar hρ'_mid hρ'_keptZ using hρ_ex
  have hρ'_le1 : ∀ k, (ρ' k).1 ≤ 1 := fun k => (ρ' k).2.2.trans (B.base k).ρmax_le
  -- Helper: kept puncture local fills via `exists_swarm_local_puncture_fill`!
  let VkOf (k : Qv.Q.S.κ) : Set Euc4 := Classical.choose (hKept k (ρ' k)).2.2
  have hVk_spec (k : Qv.Q.S.κ) := Classical.choose_spec (hKept k (ρ' k)).2.2
  let Vkj (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) : Set Euc4 :=
    VkOf k ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
      ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
        (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖}
  have hVkj_open (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) : IsOpen (Vkj k j) := by
    refine (hVk_spec k).1.inter (IsOpen.inter (s := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1})
      (t := {z : Euc4 | ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
        (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖})
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const) ?_)
    have hEq : {z : Euc4 | ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
        (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖} =
        ⋂ l : {l : Fin (swarmS1Choice Qv k).g // l ≠ j},
          {z : Euc4 | (δ k).1 l.1 < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l.1‖} := by
      ext z; simp
    change IsOpen {z : Euc4 | ∀ l : Fin (swarmS1Choice Qv k).g, l ≠ j →
        (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (swarmS1Choice Qv k).u l‖}
    rw [hEq]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
  have hball_sub_kept : ∀ (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g),
      plan.isTubed ⟨k, j⟩ = false →
      {p : StandardHandle | ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j} ⊆
        swarmS1KeptDom Qv plan δ k := by
    intro k j hf p hp j' hj'
    change ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j at hp
    have hne : j' ≠ j := fun h => by rw [h, hf] at hj'; exact Bool.false_ne_true hj'
    have hgap : (δ k).1 j + (δ k).1 j' < ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u j'‖ :=
      (swarmS1Choice Qv k).size_gap (δ k) hne.symm
    have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u j'‖ ≤
        ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j'‖ := by
      calc ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u j'‖
          = ‖((swarmS1Choice Qv k).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u j')‖ := by abel_nf
        _ ≤ ‖(swarmS1Choice Qv k).u j - p.1.1‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j'‖ := norm_add_le _ _
        _ = ‖p.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j'‖ := by rw [norm_sub_rev]
    linarith
  have hfill_ex (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (hf : plan.isTubed ⟨k, j⟩ = false) :
      Nonempty (SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F')
        ((B.base k).F (ρ' k)) (Vkj k j) ((swarmS1Choice Qv k).u j) ((δ k).1 j)
        ((swarmS1Choice Qv k).size_pos (δ k) j) ((swarmS1Choice Qv k).size_in (δ k) j)) := by
    refine exists_swarm_local_puncture_fill (hVkj_open k j)
      ((hVk_spec k).2.1.mono Set.inter_subset_left)
      (fun z hz => (hVk_spec k).2.2.1 z hz.1)
      ((hVk_spec k).2.2.2.1.mono Set.inter_subset_left)
      ((swarmS1Choice Qv k).size_pos (δ k) j) ((swarmS1Choice Qv k).size_in (δ k) j)
      ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
      refine ⟨(hVk_spec k).2.2.2.2 ⟨p, hball_sub_kept k j hf hp, rfl⟩, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]
        have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ := by
          calc ‖(p.1 : Euc 2)‖ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
            _ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := norm_add_le _ _
        linarith [hp', (swarmS1Choice Qv k).size_in (δ k) j]
      · intro l hlj
        rw [euc4ToEuc2Prod_handleToEuc4]
        have hgap : (δ k).1 j + (δ k).1 l < ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
          (swarmS1Choice Qv k).size_gap (δ k) hlj.symm
        have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
            ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ := by
          calc ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖
              = ‖((swarmS1Choice Qv k).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
            _ ≤ ‖(swarmS1Choice Qv k).u j - p.1.1‖ + ‖p.1.1 - (swarmS1Choice Qv k).u l‖ := norm_add_le _ _
            _ = ‖p.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u l‖ := by rw [norm_sub_rev]
        linarith [hp', hgap, htri]
    · exact (B.N_clear k).mono_left
        ((Set.image_mono (Set.image_mono (hball_sub_kept k j hf))).trans
          ((hKept k (ρ' k)).2.1.trans interior_subset))
  let fillOf (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (hf : plan.isTubed ⟨k, j⟩ = false) :=
    Classical.choice (hfill_ex k j hf)
  -- Helper: sharp subset of a tubed `torusMap` into `K_neck ∪ T_of '' s1nParPuncSet r`
  have htub_sub : ∀ (t : TIdx),
      (BN t).G.torusMap (ρ' t.1.1).1 '' modelPuncturedTorus4D ⊆
        (BN t).G.K_neck ∪ (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r := fun t => by
    have hsh := (BN t).G.himg_sub_sharp (ρ' t.1.1).2.1 (hρ'_rmax t.1.1 t.1.2 t.2)
    refine hsh.trans ?_
    rintro y ((hK | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
    · exact Or.inl hK
    · exact Or.inr ⟨w, s1n_parPuncSet_mono (BN t).G.hr_pos.le
        ((BN t).G.hr_le_16.trans (by norm_num)) hw, rfl⟩
    · exact Or.inr ⟨w, s1n_parTorus_mid_sub_parPuncSet (BN t).G.hr_pos.le (hρ'_le1 t.1.1) hw, rfl⟩
  -- Helper: pairwise disjointness of ANY two distinct tubed torus images (same OR different `k`!)
  have htub_pw : ∀ (t₁ t₂ : TIdx), t₁ ≠ t₂ →
      Disjoint ((BN t₁).G.torusMap (ρ' t₁.1.1).1 '' modelPuncturedTorus4D)
        ((BN t₂).G.torusMap (ρ' t₂.1.1).1 '' modelPuncturedTorus4D) := fun t₁ t₂ hne => by
    have hK_vs_T : ∀ (a b : TIdx), a ≠ b →
        Disjoint (BN a).G.K_neck
          ((T_of b (BN b).G.sgnV1).torusMap '' s1nParPuncSet (3 / 8) ∪
           (T_of b (BN b).G.sgnV1).torusMap '' (torusChordMap '' {w : Euc4 |
             (BN b).G.r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
             ‖(euc4ToEuc2Prod w).2‖ ≤ (ρ' b.1.1).1})) := fun a b hab => by
      refine Disjoint.union_right ?_ ?_
      · by_cases hl : lOf b = lOf a
        · have hr_ne : (hl ▸ rOf b : Fin (nFib (lOf a))) ≠ rOf a := fun hr =>
            hab (((s1n_eq_rec_apply (fun l r => (eFib l r).1) hl (rOf b)).trans
              (heFib_rOf b)).symm.trans (by rw [hr]; exact heFib_rOf a)).symm
          have hmemL : mkOtherEntry (lOf a) (hl ▸ rOf b) ∈ otherT a :=
            List.mem_map.mpr ⟨hl ▸ rOf b, List.mem_filter.mpr
              ⟨List.mem_finRange _, decide_eq_true hr_ne⟩, rfl⟩
          have hd := (BN a).hK_disj_other_far _ hmemL
          cases hs : (BN b).G.sgnV1
          · have heq : (T_of b false).torusMap =
                (mkOtherEntry (lOf a) (hl ▸ rOf b)).2.2.2.2.2.1.torusMap :=
              (s1n_eq_rec_apply (fun l r => (mkOtherEntry l r).2.2.2.2.2.1.torusMap) hl (rOf b)).symm
            rw [heq]; exact hd.1
          · have heq : (T_of b true).torusMap =
                (mkOtherEntry (lOf a) (hl ▸ rOf b)).2.2.2.2.2.2.torusMap :=
              (s1n_eq_rec_apply (fun l r => (mkOtherEntry l r).2.2.2.2.2.2.torusMap) hl (rOf b)).symm
            rw [heq]; exact hd.2
        · exact ((BN a).hK_disj_foreign_tor (lOf b) hl).mono_right
            ((Set.image_mono Set.inter_subset_left).trans (T_of b _).subset_body_union_puncture)
      · rw [Set.disjoint_left]
        rintro y hyK ⟨_, ⟨w, ⟨_, hqhi, hvle⟩, rfl⟩, rfl⟩
        have hw_eq : w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) :=
          (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
        rw [hw_eq] at hyK
        exact hρ'_mid b.1.1 b.1.2 b.2 _ _ hqhi hvle (Set.mem_iUnion₂.mpr ⟨a, hab, hyK⟩)
    have hT_vs_T : Disjoint ((T_of t₁ (BN t₁).G.sgnV1).torusMap '' swarmFullThickTorus4D)
        ((T_of t₂ (BN t₂).G.sgnV1).torusMap '' swarmFullThickTorus4D) := by
      let sFn : ∀ l, Fin (nFib l) → Bool := fun l r => (BN (eFib l r).1).G.sgnV1
      have hne_sig : (⟨lOf t₁, rOf t₁⟩ : Σ l, Fin (nFib l)) ≠ ⟨lOf t₂, rOf t₂⟩ := fun h =>
        hne ((heFib_rOf t₁).symm.trans
          ((congrArg (fun p : Σ l, Fin (nFib l) => (eFib p.1 p.2).1) h).trans (heFib_rOf t₂)))
      have hd := hPar_pw sFn hne_sig
      dsimp only at hd
      have hs1 : sFn (lOf t₁) (rOf t₁) = (BN t₁).G.sgnV1 := by
        dsimp only [sFn]; rw [heFib_rOf t₁]
      have hs2 : sFn (lOf t₂) (rOf t₂) = (BN t₂).G.sgnV1 := by
        dsimp only [sFn]; rw [heFib_rOf t₂]
      rw [hs1, hs2] at hd
      exact hd
    have hsh1 := (BN t₁).G.himg_sub_sharp (ρ' t₁.1.1).2.1 (hρ'_rmax t₁.1.1 t₁.1.2 t₁.2)
    have hsh2 := (BN t₂).G.himg_sub_sharp (ρ' t₂.1.1).2.1 (hρ'_rmax t₂.1.1 t₂.1.2 t₂.2)
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases hsh1 hy1 with (h1K | h1T) | h1M <;> rcases hsh2 hy2 with (h2K | h2T) | h2M
    · exact Set.disjoint_left.mp (hV_pw hne)
        (interior_subset ((BN t₁).hK_sub_V h1K)) (interior_subset ((BN t₂).hK_sub_V h2K))
    · exact Set.disjoint_left.mp (hK_vs_T t₁ t₂ hne) h1K (Or.inl h2T)
    · exact Set.disjoint_left.mp (hK_vs_T t₁ t₂ hne) h1K (Or.inr h2M)
    · exact Set.disjoint_left.mp (hK_vs_T t₂ t₁ hne.symm) h2K (Or.inl h1T)
    · exact Set.disjoint_left.mp hT_vs_T
        (Set.image_mono Set.inter_subset_left h1T) (Set.image_mono Set.inter_subset_left h2T)
    · exact Set.disjoint_left.mp hT_vs_T (Set.image_mono Set.inter_subset_left h1T)
        ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₂).G.hr_pos.le (hρ'_le1 t₂.1.1)).trans
          Set.inter_subset_left)) h2M)
    · exact Set.disjoint_left.mp (hK_vs_T t₂ t₁ hne.symm) h2K (Or.inr h1M)
    · exact Set.disjoint_left.mp hT_vs_T
        ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₁).G.hr_pos.le (hρ'_le1 t₁.1.1)).trans
          Set.inter_subset_left)) h1M)
        (Set.image_mono Set.inter_subset_left h2T)
    · exact Set.disjoint_left.mp hT_vs_T
        ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₁).G.hr_pos.le (hρ'_le1 t₁.1.1)).trans
          Set.inter_subset_left)) h1M)
        ((Set.image_mono ((s1n_parTorus_mid_sub_parPuncSet (BN t₂).G.hr_pos.le (hρ'_le1 t₂.1.1)).trans
          Set.inter_subset_left)) h2M)
  -- Helper: any `p : StandardHandle` on label `m` avoids `tubed t` when `m ≠ t.1.1`
  have hbase_disj_foreign_tub : ∀ (m : Qv.Q.S.κ) (t : TIdx), m ≠ t.1.1 →
      ∀ (p : StandardHandle),
        (B.base m).F (ρ' m) (handleToEuc4 p) ∉
          (BN t).G.torusMap (ρ' t.1.1).1 '' modelPuncturedTorus4D := fun m t hmt p hmem => by
    rcases htub_sub t hmem with hK | hT
    · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a m
      · rw [show (B.base m).F (ρ' m) = (Qv.Q.S.whitney m).extMap ∘ preparedThinMap (ρ' m).1 (B.a m) from rfl,
          s1n_thin_lt_band (ρ' m).2.1 (hρ'_le1 m) (B.a_room m).2 p hlt] at hK
        have hvn : ‖(ρ' m).1 • (p.2 : Euc 2)‖ ≤ (ρ' m).1 := by
          rw [norm_smul, Real.norm_of_nonneg (ρ' m).2.1.le]
          exact mul_le_of_le_one_right (ρ' m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
        exact hρ'_glob m (p.1, ⟨(ρ' m).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 m))⟩)
          hlt.le hvn (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨t, hmt.symm, hK⟩)))
      · have hband_m := s1n_thin_ge_band (W := Qv.Q.S.whitney m) (ρ' m).2.1 (hρ'_le1 m) p (le_of_not_gt hlt)
        rcases hband_m with ⟨q, hq, hqEq⟩
        exact Set.disjoint_left.mp (hV_K t) (interior_subset ((BN t).hK_sub_V hK))
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, q, (hBa_ge m).trans hq, hqEq⟩)))
    · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a m
      · rw [show (B.base m).F (ρ' m) = (Qv.Q.S.whitney m).extMap ∘ preparedThinMap (ρ' m).1 (B.a m) from rfl,
          s1n_thin_lt_band (ρ' m).2.1 (hρ'_le1 m) (B.a_room m).2 p hlt] at hT
        have hvn : ‖(ρ' m).1 • (p.2 : Euc 2)‖ ≤ (ρ' m).1 := by
          rw [norm_smul, Real.norm_of_nonneg (ρ' m).2.1.le]
          exact mul_le_of_le_one_right (ρ' m).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
        exact hρ'_glob m (p.1, ⟨(ρ' m).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 m))⟩)
          hlt.le hvn (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hT⟩)))
      · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney m) (ρ' m).2.1 (hρ'_le1 m) p (le_of_not_gt hlt)
          with ⟨q, hq, hqEq⟩
        exact Set.disjoint_left.mp (hab_tor m (lOf t)) ⟨q, (hBa_ge m).trans hq, hqEq⟩
          ((T_of t _).subset_body_union_puncture (Set.image_mono Set.inter_subset_left hT))
  -- Helper: any `p` on label `k` with `r_H / 2 ≤ ‖p.1 - u j‖` avoids own tubed `t = ⟨⟨k, j⟩, ht⟩`
  have hbase_far_disj_own_tub : ∀ (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g)
      (ht : plan.isTubed ⟨k, j⟩ = true) (p : StandardHandle),
      (BN ⟨⟨k, j⟩, ht⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ →
      (B.base k).F (ρ' k) (handleToEuc4 p) ∉
        (BN ⟨⟨k, j⟩, ht⟩).G.torusMap (ρ' k).1 '' modelPuncturedTorus4D := fun k j ht p hfar hmem => by
    let t : TIdx := ⟨⟨k, j⟩, ht⟩
    rcases htub_sub t hmem with hK | hT
    · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a k
      · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
          s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt] at hK
        have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
          rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
          exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
        exact hρ'_ownFar k j ht
          (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
          hlt.le hfar hvn hK
      · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k) p (le_of_not_gt hlt)
          with ⟨q, hq, hqEq⟩
        exact Set.disjoint_left.mp (hV_K t) (interior_subset ((BN t).hK_sub_V hK))
          (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, q, (hBa_ge k).trans hq, hqEq⟩)))
    · by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a k
      · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
          s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt] at hT
        have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
          rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
          exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
        exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
          hlt.le hvn (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hT⟩)))
      · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k) p (le_of_not_gt hlt)
          with ⟨q, hq, hqEq⟩
        exact Set.disjoint_left.mp (hab_tor k (lOf t)) ⟨q, (hBa_ge k).trans hq, hqEq⟩
          ((T_of t _).subset_body_union_puncture (Set.image_mono Set.inter_subset_left hT))
  -- Step 11: Assemble `tPieces k : P1ATorusChartPieces_piece_v5` and `S1 : SwarmTorusStage1NeckHandoff`!
  let tPieces (k : Qv.Q.S.κ) : P1ATorusChartPieces_piece_v5 (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) :=
    { torusMap := fun j =>
        if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.torusMap (ρ' k).1
        else (fillOf k j (Bool.eq_false_iff.mpr h)).torusMap
      torusOpenDom := fun j =>
        if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.torusOpenDom (ρ' k).1
        else (fillOf k j (Bool.eq_false_iff.mpr h)).torusOpenDom
      htor_open := fun j => by
        split_ifs with h
        · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_open (ρ' k).2.1 (hρ'_rmax k j h)
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_open
      htor_cd := fun j => by
        split_ifs with h
        · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_cd (ρ' k).2.1 (hρ'_rmax k j h)
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_cd
      htor_bij := fun j => by
        split_ifs with h
        · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_bij (ρ' k).2.1 (hρ'_rmax k j h)
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_bij
      htor_dom := fun j => by
        split_ifs with h
        · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_dom (ρ' k).2.1 (hρ'_rmax k j h)
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_dom
      htor_inj := fun j => by
        split_ifs with h
        · exact (BN ⟨⟨k, j⟩, h⟩).G.htor_inj (ρ' k).2.1 (hρ'_rmax k j h)
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_inj
      htor_pw := fun j₁ j₂ hne => by
        dsimp only
        by_cases h1 : plan.isTubed ⟨k, j₁⟩ = true <;> by_cases h2 : plan.isTubed ⟨k, j₂⟩ = true
        · rw [dite_eq_left h1, dite_eq_left h2]
          exact htub_pw ⟨⟨k, j₁⟩, h1⟩ ⟨⟨k, j₂⟩, h2⟩ (fun he => hne (by cases he; rfl))
        · rw [dite_eq_left h1, dite_eq_right h2]
          refine Set.disjoint_right.mpr fun y hy2 hy1 => ?_
          rcases (fillOf k j₂ (Bool.eq_false_iff.mpr h2)).htor_sub hy2 with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ ≤ (δ k).1 j₂ := hp
          have hfar : (BN ⟨⟨k, j₁⟩, h1⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ := by
            have hgap : (swarmS1Choice Qv k).radiusMax j₂ + (swarmS1Choice Qv k).radiusMax j₁ <
                ‖(swarmS1Choice Qv k).u j₂ - (swarmS1Choice Qv k).u j₁‖ :=
              (swarmS1Choice Qv k).gap hne.symm
            have htri : ‖(swarmS1Choice Qv k).u j₂ - (swarmS1Choice Qv k).u j₁‖ ≤
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ +
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ := by
              calc _ = ‖((swarmS1Choice Qv k).u j₂ - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u j₁)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [norm_sub_rev]
            linarith [hp', hgap, htri, ((δ k).2 j₂).2, (BN ⟨⟨k, j₁⟩, h1⟩).hrH_le_rad, (BN ⟨⟨k, j₁⟩, h1⟩).hrH_pos]
          exact hbase_far_disj_own_tub k j₁ h1 p hfar hy1
        · rw [dite_eq_right h1, dite_eq_left h2]
          refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
          rcases (fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub hy1 with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ ≤ (δ k).1 j₁ := hp
          have hfar : (BN ⟨⟨k, j₂⟩, h2⟩).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ := by
            have hgap : (swarmS1Choice Qv k).radiusMax j₁ + (swarmS1Choice Qv k).radiusMax j₂ <
                ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ :=
              (swarmS1Choice Qv k).gap hne
            have htri : ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ ≤
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ +
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ := by
              calc _ = ‖((swarmS1Choice Qv k).u j₁ - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u j₂)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [norm_sub_rev]
            linarith [hp', hgap, htri, ((δ k).2 j₁).2, (BN ⟨⟨k, j₂⟩, h2⟩).hrH_le_rad, (BN ⟨⟨k, j₂⟩, h2⟩).hrH_pos]
          exact hbase_far_disj_own_tub k j₂ h2 p hfar hy2
        · rw [dite_eq_right h1, dite_eq_right h2]
          refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
          rcases (fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub hy1 with ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩
          rcases (fillOf k j₂ (Bool.eq_false_iff.mpr h2)).htor_sub hy2 with ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
          have hp_eq := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
            ⟨p₁, hball_sub_kept k j₁ (Bool.eq_false_iff.mpr h1) hp₁, rfl⟩
            ⟨p₂, hball_sub_kept k j₂ (Bool.eq_false_iff.mpr h2) hp₂, rfl⟩ hEq.symm)
          rw [← hp_eq] at hp₂
          have hp1' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ ≤ (δ k).1 j₁ := hp₁
          have hp2' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ ≤ (δ k).1 j₂ := hp₂
          have hgap : (δ k).1 j₁ + (δ k).1 j₂ <
              ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ :=
            (swarmS1Choice Qv k).size_gap (δ k) hne
          have htri : ‖(swarmS1Choice Qv k).u j₁ - (swarmS1Choice Qv k).u j₂‖ ≤
              ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₁‖ +
              ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u j₂‖ := by
            calc _ = ‖((swarmS1Choice Qv k).u j₁ - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k).u j₂)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
              _ = _ := by rw [norm_sub_rev]
          linarith [hp1', hp2', hgap, htri]
      htor_K := fun j => by
        dsimp only; split_ifs with h
        · refine (Disjoint.union_left
            ((hV_K ⟨⟨k, j⟩, h⟩).mono ((BN ⟨⟨k, j⟩, h⟩).hK_sub_V.trans interior_subset)
              (Set.subset_union_left.trans (Set.subset_union_left.trans
                (Set.subset_union_left.trans Set.subset_union_left))))
            (T_of ⟨⟨k, j⟩, h⟩ _).disjoint_obstacle).mono_left
            ((BN ⟨⟨k, j⟩, h⟩).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).htor_K
      seamParam := fun j =>
        if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.seamParam
        else (fillOf k j (Bool.eq_false_iff.mpr h)).seamParam
      hseam_glue := fun j p => by
        dsimp only; split_ifs with h
        · have hδ_eq : (δ k).1 j = (BN ⟨⟨k, j⟩, h⟩).G.r := by dsimp only [δ]; rw [dite_eq_left h]
          have hlt_a : ‖(swarmS1Choice Qv k).u j + (δ k).1 j • (p.1.1 : Euc 2)‖ < B.a k := by
            have htri := norm_add_le ((swarmS1Choice Qv k).u j) ((δ k).1 j • (p.1.1 : Euc 2))
            rw [norm_smul, Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one] at htri
            linarith [htri, ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
          have hp_u_mem : (swarmS1Choice Qv k).u j + (δ k).1 j • (p.1.1 : Euc 2) ∈ ClosedD2 :=
            mem_closedBall_zero_iff.mpr (hlt_a.le.trans (by linarith [(B.a_room k).2]))
          have hp_v_mem : (ρ' k).1 • (p.1.2 : Euc 2) ∈ ClosedD2 :=
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
              exact (mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.1.2.2)).trans
                (hρ'_le1 k))
          have hlhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
            (B.a_room k).2 (⟨(swarmS1Choice Qv k).u j + (δ k).1 j • p.1.1.1, hp_u_mem⟩, p.1.2) hlt_a
          change ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) (handleToEuc4 _) = _
          rw [hlhs, ← (Qv.Q.S.whitney k).extMap_eq]
          have hadd : handleToEuc4 (⟨(swarmS1Choice Qv k).u j + (δ k).1 j • p.1.1.1, hp_u_mem⟩,
              ⟨(ρ' k).1 • p.1.2.1, hp_v_mem⟩) =
              euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
              euc2ProdToEuc4 ((BN ⟨⟨k, j⟩, h⟩).G.r • p.1.1.1, (ρ' k).1 • p.1.2.1) := by
            ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hδ_eq]
          rw [hadd]
          exact (BN ⟨⟨k, j⟩, h⟩).G.hseam_glue (ρ' k).2.1 (hρ'_rmax k j h) p
        · exact (fillOf k j (Bool.eq_false_iff.mpr h)).hseam_glue p
      hbase_inter_torus := fun j => by
        ext y; constructor
        · rintro ⟨⟨_, ⟨p, hpR, rfl⟩, rfl⟩, hyT⟩
          dsimp only at hyT
          split_ifs at hyT with h
          · let t : TIdx := ⟨⟨k, j⟩, h⟩
            have hδ_eq : (δ k).1 j = (BN t).G.r := by dsimp only [δ]; rw [dite_eq_left h]
            by_cases hfar : (BN t).r_H / 2 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖
            · exact (hbase_far_disj_own_tub k j h p hfar hyT).elim
            · push Not at hfar
              have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
                have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ +
                    ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ := by
                  calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                    _ ≤ _ := norm_add_le _ _
                linarith [hfar, (BN t).hrH_le_rad, (BN t).hrH_pos, hRg_u k j, hab_gt_Rg k, hBa_ge k]
              rcases hyT with ⟨z, hz, hzEq⟩
              by_cases h1 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
              · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, _⟩, rfl⟩
                have hv := mem_closedBall_zero_iff.mp v.2
                obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open
                  (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
                  (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num))
                  (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num))
                have hsq := torusChordInv_fst_norm_sq h1.1; rw [k1, k2] at hsq
                have hqge : 1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ := by
                  have h16 : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hθφ
                  nlinarith [hsq, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
                rcases eq_or_lt_of_le hqge with hqeq | hqgt
                · have hbdry : (θ, φ) ∈ torusPuncturedBdry := by
                    change ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16
                    rw [← hsq, ← hqeq]; norm_num
                  let s : BoundaryS1 := (BN t).G.seamParam.symm ⟨(θ, φ), hbdry⟩
                  have hss := (BN t).G.seamParam.apply_symm_apply ⟨(θ, φ), hbdry⟩
                  let ar : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr
                    (mem_sphere_zero_iff_norm.mp s.2).le⟩, v), s.2⟩
                  let qH : StandardHandle :=
                    (⟨(swarmS1Choice Qv k).u j + (δ k).1 j • s.1, by
                      rw [mem_closedBall_zero_iff]
                      have htri := norm_add_le ((swarmS1Choice Qv k).u j) ((δ k).1 j • s.1)
                      rw [norm_smul, Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                        mem_sphere_zero_iff_norm.mp s.2, mul_one] at htri
                      linarith [htri, (swarmS1Choice Qv k).size_in (δ k) j]⟩, v)
                  refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
                  · change ‖(swarmS1Choice Qv k).u j + (δ k).1 j • s.1 - (swarmS1Choice Qv k).u j‖ = (δ k).1 j
                    rw [add_sub_cancel_left, norm_smul,
                      Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                      mem_sphere_zero_iff_norm.mp s.2, mul_one]
                  · have hlt_q : ‖(qH.1 : Euc 2)‖ < B.a k := by
                      have htri := norm_add_le ((swarmS1Choice Qv k).u j) ((δ k).1 j • s.1)
                      rw [norm_smul, Real.norm_of_nonneg ((swarmS1Choice Qv k).size_pos (δ k) j).le,
                        mem_sphere_zero_iff_norm.mp s.2, mul_one] at htri
                      linarith [htri, ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
                    have hgl := (BN t).G.hseam_glue (ρ' k).2.1 (hρ'_rmax k j h) ar
                    have hq_lhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
                      (B.a_room k).2 qH hlt_q
                    have hv_mem : (ρ' k).1 • (v : Euc 2) ∈ ClosedD2 :=
                      mem_closedBall_zero_iff.mpr (by
                        rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                        exact (mul_le_of_le_one_right (ρ' k).2.1.le
                          (mem_closedBall_zero_iff.mp v.2)).trans (hρ'_le1 k))
                    have hadd : handleToEuc4 (qH.1, ⟨(ρ' k).1 • v.1, hv_mem⟩) =
                        euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                        euc2ProdToEuc4 ((BN t).G.r • s.1, (ρ' k).1 • v.1) := by
                      dsimp only [qH]; ext i; fin_cases i <;>
                        simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hδ_eq]
                    change ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) (handleToEuc4 qH) = _
                    rw [hq_lhs, ← (Qv.Q.S.whitney k).extMap_eq, hadd]
                    have hst : ((BN t).G.seamParam s).1.1.1 = θ.1 ∧ ((BN t).G.seamParam s).1.2.1 = φ.1 :=
                      ⟨congrArg (fun x : torusPuncturedBdry => x.1.1.1) hss,
                       congrArg (fun x : torusPuncturedBdry => x.1.2.1) hss⟩
                    calc (Qv.Q.S.whitney k).extMap _ =
                            (BN t).G.torusMap (ρ' k).1 (torusThickMap θ.1 φ.1 v.1) := by
                          simpa only [ar, hst.1, hst.2] using hgl
                      _ = _ := hzEq
                · exfalso
                  have hp_lhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
                    (B.a_room k).2 p hlt_a
                  have hpv_mem : (ρ' k).1 • (p.2 : Euc 2) ∈ ClosedD2 :=
                    mem_closedBall_zero_iff.mpr (by
                      rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                      exact (mul_le_of_le_one_right (ρ' k).2.1.le
                        (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le1 k))
                  have hadd : handleToEuc4 (p.1, ⟨(ρ' k).1 • p.2.1, hpv_mem⟩) =
                      euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                      euc2ProdToEuc4 (p.1.1 - (swarmS1Choice Qv k).u j, (ρ' k).1 • p.2.1) := by
                    ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4]
                  have hEq_s : (BN t).G.torusMap (ρ' k).1 (torusThickMap θ.1 φ.1 v.1) =
                      (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                        euc2ProdToEuc4 (p.1.1 - (swarmS1Choice Qv k).u j, (ρ' k).1 • p.2.1)) := by
                    have hzEq' : (BN t).G.torusMap (ρ' k).1 (torusThickMap θ.1 φ.1 v.1) =
                        (B.base k).F (ρ' k) (handleToEuc4 p) := hzEq
                    rw [hzEq']; change ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) _ = _
                    rw [hp_lhs, ← (Qv.Q.S.whitney k).extMap_eq, hadd]
                  exact (BN t).G.hstart_local_disj (ρ' k).2.1 (hρ'_rmax k j h) _
                    ⟨((θ, φ), v), ⟨hθφ, Set.mem_univ _⟩, rfl⟩
                    ⟨h1.1, hqgt, h1.2.le⟩ (p.1.1 - (swarmS1Choice Qv k).u j) ((ρ' k).1 • p.2.1)
                    (hδ_eq ▸ hpR j) hfar.le
                    (by rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                        exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2))
                    hEq_s
              · exfalso
                have hout := (BN t).G.houter_torus_sub (ρ' k).2.1 (hρ'_rmax k j h) z hz h1
                change (BN t).G.torusMap (ρ' k).1 z = _ at hzEq
                rw [hzEq] at hout
                have hTmem : (B.base k).F (ρ' k) (handleToEuc4 p) ∈
                    (T_of t (BN t).G.sgnV1).torusMap '' s1nParPuncSet (BN t).G.r := by
                  rcases hout with ⟨w, hw, hwEq⟩ | ⟨w, hw, hwEq⟩
                  · exact ⟨w, s1n_parPuncSet_mono (BN t).G.hr_pos.le
                      ((BN t).G.hr_le_16.trans (by norm_num)) hw, hwEq⟩
                  · exact ⟨w, s1n_parTorus_mid_sub_parPuncSet (BN t).G.hr_pos.le (hρ'_le1 k) hw, hwEq⟩
                rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
                  s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt_a] at hTmem
                have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
                  rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                  exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
                exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
                  hlt_a.le hvn (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t, hTmem⟩)))
          · rcases (fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub hyT with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
            have hpq := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
              ⟨p, fun l _ => hpR l, rfl⟩
              ⟨q, hball_sub_kept k j (Bool.eq_false_iff.mpr h) hq, rfl⟩ hEq.symm)
            rw [← hpq] at hq
            exact ⟨handleToEuc4 p, ⟨p, le_antisymm hq (hpR j), rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ = (δ k).1 j := hp
          refine ⟨⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩, ?_⟩
          · by_cases hlj : l = j
            · subst hlj; exact hp'.ge
            · have hgap : (δ k).1 j + (δ k).1 l <
                  ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
                (swarmS1Choice Qv k).size_gap (δ k) (Ne.symm hlj)
              have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
                  ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ +
                  ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ := by
                calc _ = ‖((swarmS1Choice Qv k).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
                  _ = _ := by rw [norm_sub_rev]
              linarith [hp', hgap, htri]
          · let s : BoundaryS1 := ⟨((δ k).1 j)⁻¹ • (p.1.1 - (swarmS1Choice Qv k).u j), by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg
                (inv_nonneg.mpr ((swarmS1Choice Qv k).size_pos (δ k) j).le), hp',
                inv_mul_cancel₀ ((swarmS1Choice Qv k).size_pos (δ k) j).ne']⟩
            have hps : (swarmS1Choice Qv k).u j + (δ k).1 j • s.1 = p.1.1 := by
              dsimp only [s]; rw [smul_smul, mul_inv_cancel₀
                ((swarmS1Choice Qv k).size_pos (δ k) j).ne', one_smul, add_sub_cancel]
            let ar : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr
              (mem_sphere_zero_iff_norm.mp s.2).le⟩, p.2), s.2⟩
            dsimp only; split_ifs with h
            · have hδ_eq : (δ k).1 j = (BN ⟨⟨k, j⟩, h⟩).G.r := by dsimp only [δ]; rw [dite_eq_left h]
              have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
                have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
                  calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                    _ ≤ _ := norm_add_le _ _
                linarith [hp', ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
              let sp := (BN ⟨⟨k, j⟩, h⟩).G.seamParam s
              refine ⟨torusThickMap sp.1.1.1 sp.1.2.1 p.2.1,
                ⟨(sp.1, p.2), ⟨sp.2.ge, Set.mem_univ _⟩, rfl⟩, ?_⟩
              have hgl := (BN ⟨⟨k, j⟩, h⟩).G.hseam_glue (ρ' k).2.1 (hρ'_rmax k j h) ar
              have hlhs := s1n_thin_lt_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k)
                (B.a_room k).2 p hlt_a
              have hpv_mem : (ρ' k).1 • (p.2 : Euc 2) ∈ ClosedD2 :=
                mem_closedBall_zero_iff.mpr (by
                  rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
                  exact (mul_le_of_le_one_right (ρ' k).2.1.le
                    (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ'_le1 k))
              have hps0 : (swarmS1Choice Qv k).u j 0 + (δ k).1 j * s.1 0 = p.1.1 0 :=
                by simpa using congrArg (fun u : Euc 2 => u 0) hps
              have hps1 : (swarmS1Choice Qv k).u j 1 + (δ k).1 j * s.1 1 = p.1.1 1 :=
                by simpa using congrArg (fun u : Euc 2 => u 1) hps
              have hadd : handleToEuc4 (p.1, ⟨(ρ' k).1 • p.2.1, hpv_mem⟩) =
                  euc2ProdToEuc4 ((swarmS1Choice Qv k).u j, 0) +
                  euc2ProdToEuc4 ((BN ⟨⟨k, j⟩, h⟩).G.r • s.1, (ρ' k).1 • p.2.1) := by
                rw [← hδ_eq]; ext i; fin_cases i <;>
                  simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, hps0, hps1]
              change (BN ⟨⟨k, j⟩, h⟩).G.torusMap (ρ' k).1 _ =
                ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k)) (handleToEuc4 p)
              rw [hlhs, ← (Qv.Q.S.whitney k).extMap_eq, hadd]
              exact hgl.symm
            · let fl := fillOf k j (Bool.eq_false_iff.mpr h)
              let sp := fl.seamParam s
              refine ⟨torusThickMap sp.1.1.1 sp.1.2.1 p.2.1,
                ⟨(sp.1, p.2), ⟨sp.2.ge, Set.mem_univ _⟩, rfl⟩, ?_⟩
              have hgl := fl.hseam_glue ar
              change fl.torusMap _ = (B.base k).F (ρ' k) (handleToEuc4 p)
              rw [← hgl]; congr 1; apply congrArg handleToEuc4
              exact Prod.ext (Subtype.ext hps) rfl
      hseam_open := fun j p hpr hpv => by
        dsimp only; split_ifs with h
        · let t : TIdx := ⟨⟨k, j⟩, h⟩
          have hδ_eq : (δ k).1 j = (BN t).G.r := by dsimp only [δ]; rw [dite_eq_left h]
          exact swarmS1_seam_open_of_outer_collar
            ((swarmS1Choice Qv k).size_pos (δ k)) ((swarmS1Choice Qv k).size_in (δ k))
            ((swarmS1Choice Qv k).size_gap (δ k))
            ((BN t).G.htor_open (ρ' k).2.1 (hρ'_rmax k j h))
            ((BN t).G.htor_cd (ρ' k).2.1 (hρ'_rmax k j h))
            ((BN t).G.htor_bij (ρ' k).2.1 (hρ'_rmax k j h))
            (b_q := (BN t).G.b_q) (j := j) (a_thr := B.a k)
            (by linarith [((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k])
            (fun q v hq1 hq2 hv => by
              obtain ⟨hdom, heq⟩ := (BN t).G.houter_collar (ρ' k).2.1 (hρ'_rmax k j h) q v hq1 hq2 hv
              refine ⟨hdom, fun hxa => ?_⟩
              rw [heq, hδ_eq]
              change (Qv.Q.S.whitney k).extMap _ =
                (Qv.Q.S.whitney k).extMap (preparedThinMap (ρ' k).1 (B.a k) _)
              rw [preparedThinMap_product_eq_v3,
                thinNormalScale_eq_rho (by linarith [(B.a_room k).2] : 2 * B.a k < 1)
                  (by rw [← hδ_eq]; linarith)]
              congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4, t])
            p hpr hpv
        · obtain ⟨W, hW_open, hpW, hW_sub⟩ := (fillOf k j (Bool.eq_false_iff.mpr h)).hseam_open_local p hpr hpv
          refine ⟨W, hW_open, hpW, hW_sub.trans ?_⟩
          rintro x ((⟨z, ⟨hzV, hzd, hzv⟩, rfl⟩ | hT) | hS)
          · left; left
            let q : StandardHandle :=
              (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzV.2.1.le⟩,
               ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzv.le⟩)
            refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzV.2.1, mem_ball_zero_iff.mpr hzv⟩,
              fun l => by
                by_cases hlj : l = j
                · subst hlj; exact hzd
                · exact hzV.2.2 l hlj⟩, rfl⟩, ?_⟩
            rw [show handleToEuc4 q = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
          · left; right; exact hT
          · right; exact hS }
  let kindPar (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (h : plan.isTubed ⟨k, j⟩ = true) :
      SwarmStage1PunctureKind Qv (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) (tPieces k) j :=
      let t : TIdx := ⟨⟨k, j⟩, h⟩
      .parallelTorus (lOf t) (BN t).G.sgnV1 (αBand (lOf t) (rOf t)) (ρPar (lOf t))
        (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
        (fun p => by
          dsimp only [tPieces]; rw [dite_eq_left h]
          exact ((BN t).G.hbasisA_eq (ρ' k).2.1 (hρ'_rmax k j h) p).trans ((T_of t _).basisA_eq p))
        (fun p => by
          dsimp only [tPieces]; rw [dite_eq_left h]
          exact ((BN t).G.hbasisB_eq (ρ' k).2.1 (hρ'_rmax k j h) p).trans ((T_of t _).basisB_eq p))
  let kindLoc (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) (h : ¬plan.isTubed ⟨k, j⟩ = true) :
      SwarmStage1PunctureKind Qv (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) (tPieces k) j :=
      have hf : plan.isTubed ⟨k, j⟩ = false := Bool.eq_false_iff.mpr h
      .localFill (Vkj k j) (fillOf k j hf)
        (by change (if h' : plan.isTubed ⟨k, j⟩ = true then _ else _) = _; rw [dite_eq_right h])
        (by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p₁, ⟨hp₁, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
          have hp := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
            ⟨p₁, hball_sub_kept k j hf hp₁.le, rfl⟩ ⟨p₂, fun l _ => hp₂ l, rfl⟩ hEq.symm)
          rw [← hp] at hp₂; linarith [hp₂ j])
        (fun l hlj => by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p₁, ⟨hp₁, _⟩, rfl⟩, rfl⟩ hyT
          change _ ∈ (if h' : plan.isTubed ⟨k, l⟩ = true then _ else _) '' _ at hyT
          split_ifs at hyT with hl
          · have hfar : (BN ⟨⟨k, l⟩, hl⟩).r_H / 2 ≤ ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ := by
              have hgap : (swarmS1Choice Qv k).radiusMax j + (swarmS1Choice Qv k).radiusMax l <
                  ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
                (swarmS1Choice Qv k).gap hlj.symm
              have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
                  ‖p₁.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p₁.1.1 - (swarmS1Choice Qv k).u l‖ := by
                calc _ = ‖((swarmS1Choice Qv k).u j - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
                  _ ≤ _ := norm_add_le _ _
                  _ = _ := by rw [norm_sub_rev]
              linarith [hp₁, hgap, htri, ((δ k).2 j).2, (BN ⟨⟨k, l⟩, hl⟩).hrH_le_rad, (BN ⟨⟨k, l⟩, hl⟩).hrH_pos]
            exact hbase_far_disj_own_tub k l hl p₁ hfar hyT
          · rcases (fillOf k l (Bool.eq_false_iff.mpr hl)).htor_sub hyT with ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
            have hp := isEmbedding_handleToEuc4.injective ((hKept k (ρ' k)).1
              ⟨p₁, hball_sub_kept k j hf hp₁.le, rfl⟩
              ⟨p₂, hball_sub_kept k l (Bool.eq_false_iff.mpr hl) hp₂, rfl⟩ hEq.symm)
            rw [← hp] at hp₂
            have hp2' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv k).u l‖ ≤ (δ k).1 l := hp₂
            have hgap : (δ k).1 j + (δ k).1 l <
                ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ :=
              (swarmS1Choice Qv k).size_gap (δ k) hlj.symm
            have htri : ‖(swarmS1Choice Qv k).u j - (swarmS1Choice Qv k).u l‖ ≤
                ‖p₁.1.1 - (swarmS1Choice Qv k).u j‖ + ‖p₁.1.1 - (swarmS1Choice Qv k).u l‖ := by
              calc _ = ‖((swarmS1Choice Qv k).u j - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k).u l)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [norm_sub_rev]
            linarith [hp₁, hp2', hgap, htri])
        (by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, rfl⟩ hcol
          have hlt1 : ‖(p.1 : Euc 2)‖ < 1 := by
            have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
              calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
            linarith [hp, (swarmS1Choice Qv k).size_in (δ k) j]
          exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).1 p hlt1 hcol)
        (fun m hmk => by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hcol
          exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).2 m hmk.symm p hcol)
        ((B.N_small k).mono ((Set.image_mono (Set.image_mono fun p hp =>
          hball_sub_kept k j hf (by exact hp.1.le))).trans ((hKept k (ρ' k)).2.1.trans interior_subset)))
  let kindFn (k : Qv.Q.S.κ) (j : Fin (swarmS1Choice Qv k).g) :
      SwarmStage1PunctureKind Qv (swarmS1Choice Qv k) (δ k) ((B.base k).F (ρ' k)) (tPieces k) j :=
    dite (plan.isTubed ⟨k, j⟩ = true) (kindPar k j) (kindLoc k j)
  let S1 : SwarmTorusStage1NeckHandoff Qv hLift :=
    { δ := δ
      B := B
      ρ := ρ'
      t := tPieces
      torus_disj_foreign_base := fun k m hkm => by
        rw [Set.disjoint_iUnion_left]; intro j
        change Disjoint ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _) _
        split_ifs with h
        · rw [Set.disjoint_right]
          rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hy
          exact hbase_disj_foreign_tub m ⟨⟨k, j⟩, h⟩ hkm.symm p hy
        · exact (B.N_separated hkm).mono
            ((fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept k j (Bool.eq_false_iff.mpr h)))).trans
              ((hKept k (ρ' k)).2.1.trans interior_subset)))
            ((B.base_sub m (ρ' m)).trans interior_subset)
      torus_pw_cross := fun k m hkm => by
        dsimp only
        rw [Set.disjoint_iUnion_left]; intro j₁
        rw [Set.disjoint_iUnion_right]; intro j₂
        change Disjoint ((if h : plan.isTubed ⟨k, j₁⟩ = true then _ else _) '' _)
          ((if h : plan.isTubed ⟨m, j₂⟩ = true then _ else _) '' _)
        by_cases h1 : plan.isTubed ⟨k, j₁⟩ = true <;> by_cases h2 : plan.isTubed ⟨m, j₂⟩ = true
        · rw [dite_eq_left h1, dite_eq_left h2]
          exact htub_pw ⟨⟨k, j₁⟩, h1⟩ ⟨⟨m, j₂⟩, h2⟩ (fun h => hkm (congrArg (fun x : TIdx => x.1.1) h))
        · rw [dite_eq_left h1, dite_eq_right h2]
          rw [Set.disjoint_right]; intro y hy2 hy1
          rcases (fillOf m j₂ (Bool.eq_false_iff.mpr h2)).htor_sub hy2 with ⟨_, ⟨p, _, rfl⟩, rfl⟩
          exact hbase_disj_foreign_tub m ⟨⟨k, j₁⟩, h1⟩ hkm.symm p hy1
        · rw [dite_eq_right h1, dite_eq_left h2]
          rw [Set.disjoint_left]; intro y hy1 hy2
          rcases (fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub hy1 with ⟨_, ⟨p, _, rfl⟩, rfl⟩
          exact hbase_disj_foreign_tub k ⟨⟨m, j₂⟩, h2⟩ hkm p hy2
        · rw [dite_eq_right h1, dite_eq_right h2]
          exact (B.N_separated hkm).mono
            ((fillOf k j₁ (Bool.eq_false_iff.mpr h1)).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept k j₁ (Bool.eq_false_iff.mpr h1)))).trans
              ((hKept k (ρ' k)).2.1.trans interior_subset)))
            ((fillOf m j₂ (Bool.eq_false_iff.mpr h2)).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept m j₂ (Bool.eq_false_iff.mpr h2)))).trans
              ((hKept m (ρ' m)).2.1.trans interior_subset)))
      torus_own_collar := fun k j => by
        change Disjoint ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _) _
        split_ifs with h
        · exact (Disjoint.union_left
            ((hV_K ⟨⟨k, j⟩, h⟩).mono ((BN ⟨⟨k, j⟩, h⟩).hK_sub_V.trans interior_subset)
              (show _ ⊆ K_arc from fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,
                Set.image_subset_range _ _ hx⟩))))))
            (((T_of ⟨⟨k, j⟩, h⟩ _).disjoint_collars k).mono_right (Set.image_subset_range _ _))).mono_left
            ((BN ⟨⟨k, j⟩, h⟩).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · rw [Set.disjoint_left]; intro y hy hcol
          rcases (fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
          have hlt1 : ‖(p.1 : Euc 2)‖ < 1 := by
            have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
              calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
            linarith [hp', (swarmS1Choice Qv k).size_in (δ k) j]
          exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).1 p hlt1 hcol
      torus_foreign_collar := fun k m hkm j => by
        change Disjoint ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _) _
        split_ifs with h
        · exact (Disjoint.union_left
            ((hV_K ⟨⟨k, j⟩, h⟩).mono ((BN ⟨⟨k, j⟩, h⟩).hK_sub_V.trans interior_subset)
              (show _ ⊆ K_arc from fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))))))
            ((T_of ⟨⟨k, j⟩, h⟩ _).disjoint_collars m)).mono_left
            ((BN ⟨⟨k, j⟩, h⟩).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · rw [Set.disjoint_left]; intro y hy hcol
          rcases (fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub hy with ⟨_, ⟨p, _, rfl⟩, rfl⟩
          exact ((B.base k).collarOK (ρ' k).1 (ρ' k).2.1 (ρ' k).2.2).2 m hkm p hcol
      torus_small := fun k j => by
        change HasControlDiameter r _ ((if h : plan.isTubed ⟨k, j⟩ = true then _ else _) '' _)
        split_ifs with h
        · let t : TIdx := ⟨⟨k, j⟩, h⟩
          have hmeet : (γArc t ∩ (T_of t (BN t).G.sgnV1).torusMap '' swarmFullThickTorus4D).Nonempty := by
            have hz1 : segM t 1 = (T_of t false).torusMap (torusChordMap 0) := by
              dsimp only [segM, segPt]; rw [(hΦStrip_end (lOf t) (rOf t)).2]
              exact ((Qv.Q.S.whitney (lOf t)).extMap_eq
                (zOf (lOf t) (αBand (lOf t) (rOf t)), ⟨0, mem_closedBall_self zero_le_one⟩)).trans
                ((hzOf_prop (lOf t) _ (hαBand_Ioc (lOf t) (rOf t))).2.2.2
                  (ρPar (lOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
                  (hαBand_16 (lOf t) (rOf t))).1
            have h0p : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
              apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
            have htc0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
              unfold torusChordMap; rw [h0p]; simp [chordS1, torusBaseE0]
            have hfl := swarmLiftParTorus_flip_eq Qv hLift (lOf t) (BN t).G.sgnV1
              (hαBand_16 (lOf t) (rOf t)) (hρPar_pos (lOf t)) (hρPar_le_32 (lOf t))
              norm_torusBaseE0 norm_torusBaseE0 (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
            rw [s1n_tgReflY2D_zero] at hfl
            refine ⟨segM t 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
              ⟨torusThickMap torusBaseE0 torusBaseE0 0,
                ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩, ?_⟩⟩
            rw [hz1, htc0, hfl]
          have hγ_sub_fr : γArc t ⊆ Set.range (Qv.Q.S.whitney (lOf t)).framing :=
            (hγ_sub_W t).trans fun _ ⟨x, hx⟩ => ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
          exact (swarmS1_control_diameter_neck_union
            ((Qv.Q.S.whitney_small (lOf t)).mono hγ_sub_fr)
            (T_of t _).small hmeet
            (fun x hx => by
              obtain ⟨u, hu, h1, h2⟩ := (BN t).hK_near_γ x hx
              exact ⟨segM t u, ⟨u, hu, rfl⟩, h1, h2⟩)).mono
            ((BN t).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h))
        · exact (B.N_small k).mono ((fillOf k j (Bool.eq_false_iff.mpr h)).htor_sub.trans
            ((Set.image_mono (Set.image_mono (hball_sub_kept k j (Bool.eq_false_iff.mpr h)))).trans
              ((hKept k (ρ' k)).2.1.trans interior_subset)))
      kind := kindFn
      localFill_pw := fun k₁ j₁ k₂ j₂ hne => by
        dsimp only [kindFn]
        by_cases h1 : plan.isTubed ⟨k₁, j₁⟩ = true <;> by_cases h2 : plan.isTubed ⟨k₂, j₂⟩ = true
        · rw [dite_eq_left h1, dite_eq_left h2]; trivial
        · rw [dite_eq_left h1, dite_eq_right h2]; trivial
        · rw [dite_eq_right h1, dite_eq_left h2]; trivial
        · rw [dite_eq_right h1, dite_eq_right h2]
          dsimp only [kindLoc]
          by_cases hk : k₁ = k₂
          · subst hk
            have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
            rw [Set.disjoint_left]
            rintro _ ⟨_, ⟨p₁, ⟨hp₁, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨p₂, ⟨hp₂, _⟩, rfl⟩, hEq⟩
            have hp := isEmbedding_handleToEuc4.injective ((hKept k₁ (ρ' k₁)).1
              ⟨p₁, hball_sub_kept k₁ j₁ (Bool.eq_false_iff.mpr h1) hp₁.le, rfl⟩
              ⟨p₂, hball_sub_kept k₁ j₂ (Bool.eq_false_iff.mpr h2) hp₂.le, rfl⟩ hEq.symm)
            rw [← hp] at hp₂
            have hgap : (δ k₁).1 j₁ + (δ k₁).1 j₂ <
                ‖(swarmS1Choice Qv k₁).u j₁ - (swarmS1Choice Qv k₁).u j₂‖ :=
              (swarmS1Choice Qv k₁).size_gap (δ k₁) hj
            have htri : ‖(swarmS1Choice Qv k₁).u j₁ - (swarmS1Choice Qv k₁).u j₂‖ ≤
                ‖p₁.1.1 - (swarmS1Choice Qv k₁).u j₁‖ + ‖p₁.1.1 - (swarmS1Choice Qv k₁).u j₂‖ := by
              calc _ = ‖((swarmS1Choice Qv k₁).u j₁ - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv k₁).u j₂)‖ := by abel_nf
                _ ≤ _ := norm_add_le _ _
                _ = _ := by rw [norm_sub_rev]
            linarith [hp₁, hp₂, hgap, htri]
          · exact (B.N_separated hk).mono
              ((Set.image_mono (Set.image_mono fun p hp =>
                hball_sub_kept k₁ j₁ (Bool.eq_false_iff.mpr h1) (by exact hp.1.le))).trans
                ((hKept k₁ (ρ' k₁)).2.1.trans interior_subset))
              ((Set.image_mono (Set.image_mono fun p hp =>
                hball_sub_kept k₂ j₂ (Bool.eq_false_iff.mpr h2) (by exact hp.1.le))).trans
                ((hKept k₂ (ρ' k₂)).2.1.trans interior_subset))
      localFill_disj_foreign_stage1 := fun k m hkm j => by
        dsimp only [kindFn]
        by_cases h : plan.isTubed ⟨k, j⟩ = true
        · rw [dite_eq_left h]; trivial
        · rw [dite_eq_right h]; dsimp only [kindLoc]
          refine Disjoint.union_right ?_ ?_
          · exact (B.N_separated hkm).mono
              ((Set.image_mono (Set.image_mono fun p hp =>
                hball_sub_kept k j (Bool.eq_false_iff.mpr h) (by exact hp.1.le))).trans
                ((hKept k (ρ' k)).2.1.trans interior_subset))
              ((B.base_sub m (ρ' m)).trans interior_subset)
          · rw [Set.disjoint_iUnion_right]; intro j'
            change Disjoint _ ((if h' : plan.isTubed ⟨m, j'⟩ = true then _ else _) '' _)
            split_ifs with h'
            · rw [Set.disjoint_left]
              rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hy
              exact hbase_disj_foreign_tub k ⟨⟨m, j'⟩, h'⟩ hkm p hy
            · exact (B.N_separated hkm).mono
                ((Set.image_mono (Set.image_mono fun p hp =>
                  hball_sub_kept k j (Bool.eq_false_iff.mpr h) (by exact hp.1.le))).trans
                  ((hKept k (ρ' k)).2.1.trans interior_subset))
                ((fillOf m j' (Bool.eq_false_iff.mpr h')).htor_sub.trans ((Set.image_mono (Set.image_mono
                  (hball_sub_kept m j' (Bool.eq_false_iff.mpr h')))).trans
                  ((hKept m (ρ' m)).2.1.trans interior_subset))) }
  have hisPar_iff_top : ∀ k j, S1.isParTorus k j ↔ plan.isTubed ⟨k, j⟩ = true := fun k j => by
    unfold SwarmTorusStage1NeckHandoff.isParTorus
    by_cases h : plan.isTubed ⟨k, j⟩ = true
    · have hke : S1.kind k j = kindPar k j h := dite_eq_left h
      rw [hke]; simp [kindPar, h]
    · have hke : S1.kind k j = kindLoc k j h := dite_eq_right h
      rw [hke]; simp [kindLoc, h]
  refine ⟨S1, fun k => (hab_gt_amin k).le.trans (hBa_ge k),
    fun k => (ρ' k).2.2.trans (hBρ_le k),
    fun k j => by
      change (if h : plan.isTubed ⟨k, j⟩ = true then (BN ⟨⟨k, j⟩, h⟩).G.r else min _ (δ_cap k j)) ≤ δ_cap k j
      split_ifs with h
      · exact hBN_r_le_cap ⟨⟨k, j⟩, h⟩
      · exact min_le_right _ _,
    fun k j => ?_, fun k m c => ?_, ?_, ?_⟩
  · by_cases h : plan.isTubed ⟨k, j⟩ = true
    · have hke : S1.kind k j = kindPar k j h := dite_eq_left h
      rw [hke]; dsimp only [kindPar]
      let t : TIdx := ⟨⟨k, j⟩, h⟩
      refine ⟨(hαBand (lOf t) (rOf t)).1,
        (hαBand (lOf t) (rOf t)).2.1.trans (min_le_left _ _),
        (hαBand (lOf t) (rOf t)).2.2.1,
        hρPar_le_cap (lOf t),
        (hρPar_le_w (lOf t)).trans (hαBand (lOf t) (rOf t)).2.2.2,
        ⟨(BN t).G.K_neck, (BN t).G.hK_compact, ?_, ?_, ?_⟩, ?_⟩
      · have htm : (S1.t k).torusMap j = (BN t).G.torusMap (ρ' k).1 := dite_eq_left h
        rw [htm]
        exact (BN t).G.himg_sub (ρ' k).2.1 (hρ'_rmax k j h)
      · exact (hV_K t).mono ((BN t).hK_sub_V.trans interior_subset) fun _ hx => by
          rcases hx with hZ | hC
          · exact Or.inr hZ
          · exact Or.inl (Or.inl (Or.inr hC))
      · have htm : (S1.t k).torusMap j = (BN t).G.torusMap (ρ' k).1 := dite_eq_left h
        rw [htm]
        exact (BN t).himg_split_516 (ρ' k).2.1 (hρ'_rmax k j h)
      · have htm : (S1.t k).torusMap j = (BN ⟨⟨k, j⟩, h⟩).G.torusMap (ρ' k).1 := dite_eq_left h
        have hdom : (S1.t k).torusOpenDom j = (BN ⟨⟨k, j⟩, h⟩).G.torusOpenDom (ρ' k).1 := dite_eq_left h
        rw [htm, hdom]
        -- Reduce the projections of the index first, so that both sides agree literally.
        have key := (BN ⟨⟨k, j⟩, h⟩).htor_ext_open_and_eq (ρ' k).2.1 (hρ'_rmax k j h)
        dsimp only at key ⊢
        exact key
    · have hke : S1.kind k j = kindLoc k j h := dite_eq_right h
      rw [hke]; dsimp only [kindLoc]
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ (hZ | hC)
      · have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
        have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
          have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
            calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          linarith [hp', ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
        rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
          s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt_a] at hZ
        have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
          rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
          exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
        exact hρ'_keptZ k j (Bool.eq_false_iff.mpr h)
          (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩) hp' hvn hZ
      · have hp' : ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (δ k).1 j := hp
        have hlt_a : ‖(p.1 : Euc 2)‖ < B.a k := by
          have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv k).u j‖ + ‖p.1.1 - (swarmS1Choice Qv k).u j‖ := by
            calc _ = ‖(swarmS1Choice Qv k).u j + (p.1.1 - (swarmS1Choice Qv k).u j)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          linarith [hp', ((δ k).2 j).2, hRg_u k j, hab_gt_Rg k, hBa_ge k]
        rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
          s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt_a] at hC
        have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
          rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
          exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
        exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
          hlt_a.le hvn (Or.inr hC)
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hc
    by_cases hlt : ‖(p.1 : Euc 2)‖ < B.a k
    · rw [show (B.base k).F (ρ' k) = (Qv.Q.S.whitney k).extMap ∘ preparedThinMap (ρ' k).1 (B.a k) from rfl,
        s1n_thin_lt_band (ρ' k).2.1 (hρ'_le1 k) (B.a_room k).2 p hlt] at hc
      have hvn : ‖(ρ' k).1 • (p.2 : Euc 2)‖ ≤ (ρ' k).1 := by
        rw [norm_smul, Real.norm_of_nonneg (ρ' k).2.1.le]
        exact mul_le_of_le_one_right (ρ' k).2.1.le (mem_closedBall_zero_iff.mp p.2.2)
      exact hρ'_glob k (p.1, ⟨(ρ' k).1 • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans (hρ'_le1 k))⟩)
        hlt.le hvn (Or.inr (Set.mem_iUnion₂.mpr ⟨m, c, hc⟩))
    · rcases s1n_thin_ge_band (W := Qv.Q.S.whitney k) (ρ' k).2.1 (hρ'_le1 k) p (le_of_not_gt hlt)
        with ⟨q, hq, hqEq⟩
      exact Set.disjoint_left.mp (hab_caps k m c) ⟨q, (hBa_ge k).trans hq, hqEq⟩ hc
  · have hisPar_iff : ∀ k j, S1.isParTorus k j ↔ plan.isTubed ⟨k, j⟩ = true := fun k j => by
      unfold SwarmTorusStage1NeckHandoff.isParTorus
      by_cases h : plan.isTubed ⟨k, j⟩ = true
      · have hke : S1.kind k j = kindPar k j h := dite_eq_left h
        rw [hke]; simp [kindPar, h]
      · have hke : S1.kind k j = kindLoc k j h := dite_eq_right h
        rw [hke]; simp [kindLoc, h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l j hnot
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      refine ⟨Vkj l j, hVkj_open l j, ?_, (hVk_spec l).2.1.mono Set.inter_subset_left,
        fun z hz => (hVk_spec l).2.2.1 z hz.1, (hVk_spec l).2.2.2.1.mono Set.inter_subset_left⟩
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hu1 : ‖u‖ ≤ 1 := by
        have htri : ‖u‖ ≤ ‖(swarmS1Choice Qv l).u j‖ + ‖u - (swarmS1Choice Qv l).u j‖ := by
          calc ‖u‖ = ‖(swarmS1Choice Qv l).u j + (u - (swarmS1Choice Qv l).u j)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hu, (swarmS1Choice Qv l).size_in (δ l) j]
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩)
      change handleToEuc4 p ∈ Vkj l j
      refine ⟨(hVk_spec l).2.2.2.2 ⟨p, hball_sub_kept l j hf hu, rfl⟩, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]
        have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(swarmS1Choice Qv l).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ := by
          calc ‖(p.1 : Euc 2)‖ = ‖(swarmS1Choice Qv l).u j + ((p.1 : Euc 2) - (swarmS1Choice Qv l).u j)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hu, (swarmS1Choice Qv l).size_in (δ l) j]
      · intro j' hj'
        rw [euc4ToEuc2Prod_handleToEuc4]
        have hgap : (δ l).1 j + (δ l).1 j' < ‖(swarmS1Choice Qv l).u j - (swarmS1Choice Qv l).u j'‖ :=
          (swarmS1Choice Qv l).size_gap (δ l) hj'.symm
        have htri : ‖(swarmS1Choice Qv l).u j - (swarmS1Choice Qv l).u j'‖ ≤
            ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ + ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j'‖ := by
          calc _ = ‖((swarmS1Choice Qv l).u j - p.1.1) + (p.1.1 - (swarmS1Choice Qv l).u j')‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        linarith [hu, hgap, htri]
    · intro l₁ j₁ l₂ j₂ hnot₁ hnot₂ hne
      have hf₁ : plan.isTubed ⟨l₁, j₁⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l₁ j₁).mpr hnot₁)
      have hf₂ : plan.isTubed ⟨l₂, j₂⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l₂ j₂).mpr hnot₂)
      by_cases hl : l₁ = l₂
      · subst hl
        have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
        have hp := isEmbedding_handleToEuc4.injective ((hKept l₁ (ρ' l₁)).1
          ⟨p₁, hball_sub_kept l₁ j₁ hf₁ hp₁, rfl⟩
          ⟨p₂, hball_sub_kept l₁ j₂ hf₂ hp₂, rfl⟩ hEq.symm)
        rw [← hp] at hp₂
        have hgap : (δ l₁).1 j₁ + (δ l₁).1 j₂ <
            ‖(swarmS1Choice Qv l₁).u j₁ - (swarmS1Choice Qv l₁).u j₂‖ :=
          (swarmS1Choice Qv l₁).size_gap (δ l₁) hj
        have htri : ‖(swarmS1Choice Qv l₁).u j₁ - (swarmS1Choice Qv l₁).u j₂‖ ≤
            ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₁‖ + ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₂‖ := by
          calc _ = ‖((swarmS1Choice Qv l₁).u j₁ - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv l₁).u j₂)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        change ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₁‖ ≤ (δ l₁).1 j₁ at hp₁
        change ‖p₁.1.1 - (swarmS1Choice Qv l₁).u j₂‖ ≤ (δ l₁).1 j₂ at hp₂
        linarith [hp₁, hp₂, hgap, htri]
      · exact (B.N_separated hl).mono
          ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l₁ j₁ hf₁ hp)).trans
            ((hKept l₁ (ρ' l₁)).2.1.trans interior_subset))
          ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l₂ j₂ hf₂ hp)).trans
            ((hKept l₂ (ρ' l₂)).2.1.trans interior_subset))
    · intro l j hnot
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ ⟨_, ⟨p₂, hp₂, rfl⟩, hEq⟩
      have hp₁' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ < (δ l).1 j := hp₁
      have hp := isEmbedding_handleToEuc4.injective ((hKept l (ρ' l)).1
        ⟨p₁, hball_sub_kept l j hf hp₁'.le, rfl⟩ ⟨p₂, fun l' _ => hp₂ l', rfl⟩ hEq.symm)
      rw [← hp] at hp₂; linarith [hp₂ j]
    · intro l j m hnot hml
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      rw [S1.stage1_thickening_eq m]
      refine Disjoint.union_right ?_ ?_
      · exact (B.N_separated hml.symm).mono
          ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l j hf hp)).trans
            ((hKept l (ρ' l)).2.1.trans interior_subset))
          ((B.base_sub m (ρ' m)).trans interior_subset)
      · rw [Set.disjoint_iUnion_right]; intro j'
        change Disjoint _ ((if h' : plan.isTubed ⟨m, j'⟩ = true then _ else _) '' _)
        split_ifs with h'
        · rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hy
          exact hbase_disj_foreign_tub l ⟨⟨m, j'⟩, h'⟩ hml.symm p hy
        · exact (B.N_separated hml.symm).mono
            ((Set.image_mono (Set.image_mono fun p hp => hball_sub_kept l j hf hp)).trans
              ((hKept l (ρ' l)).2.1.trans interior_subset))
            ((fillOf m j' (Bool.eq_false_iff.mpr h')).htor_sub.trans ((Set.image_mono (Set.image_mono
              (hball_sub_kept m j' (Bool.eq_false_iff.mpr h')))).trans
              ((hKept m (ρ' m)).2.1.trans interior_subset)))
    · intro l j j' hnot hpar
      have hf : plan.isTubed ⟨l, j⟩ = false := Bool.eq_false_iff.mpr (mt (hisPar_iff l j).mpr hnot)
      have ht : plan.isTubed ⟨l, j'⟩ = true := (hisPar_iff l j').mp hpar
      have hjj' : j' ≠ j := fun h => by rw [h, hf] at ht; exact Bool.false_ne_true ht
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩ hyT
      have hp₁' : ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ ≤ (δ l).1 j := hp₁
      change _ ∈ (if h' : plan.isTubed ⟨l, j'⟩ = true then _ else _) '' _ at hyT
      rw [dite_eq_left ht] at hyT
      have hfar : (BN ⟨⟨l, j'⟩, ht⟩).r_H / 2 ≤ ‖(p₁.1 : Euc 2) - (swarmS1Choice Qv l).u j'‖ := by
        have hgap : (swarmS1Choice Qv l).radiusMax j + (swarmS1Choice Qv l).radiusMax j' <
            ‖(swarmS1Choice Qv l).u j - (swarmS1Choice Qv l).u j'‖ :=
          (swarmS1Choice Qv l).gap hjj'.symm
        have htri : ‖(swarmS1Choice Qv l).u j - (swarmS1Choice Qv l).u j'‖ ≤
            ‖p₁.1.1 - (swarmS1Choice Qv l).u j‖ + ‖p₁.1.1 - (swarmS1Choice Qv l).u j'‖ := by
          calc _ = ‖((swarmS1Choice Qv l).u j - p₁.1.1) + (p₁.1.1 - (swarmS1Choice Qv l).u j')‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
            _ = _ := by rw [norm_sub_rev]
        linarith [hp₁', hgap, htri, ((δ l).2 j).2, (BN ⟨⟨l, j'⟩, ht⟩).hrH_le_rad, (BN ⟨⟨l, j'⟩, ht⟩).hrH_pos]
      exact hbase_far_disj_own_tub l j' ht p₁ hfar hyT
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro k j hpar z hz hcd hq_le
      have ht : plan.isTubed ⟨k, j⟩ = true := (hisPar_iff_top k j).mp hpar
      have htm : (S1.t k).torusMap j = (BN ⟨⟨k, j⟩, ht⟩).G.torusMap (ρ' k).1 := dite_eq_left ht
      rw [htm]
      exact (BN ⟨⟨k, j⟩, ht⟩).hNeck_firstHalf_avoid_512 (ρ' k).2.1 (hρ'_rmax k j ht) z hz hcd hq_le
    · intro k j hpar z hz hcd hq_ge hq_lt
      have ht : plan.isTubed ⟨k, j⟩ = true := (hisPar_iff_top k j).mp hpar
      have htm : (S1.t k).torusMap j = (BN ⟨⟨k, j⟩, ht⟩).G.torusMap (ρ' k).1 := dite_eq_left ht
      rw [htm]
      exact (BN ⟨⟨k, j⟩, ht⟩).hNeck_secondHalf_in_256 (ρ' k).2.1 (hρ'_rmax k j ht) z hz hcd hq_ge hq_lt
    · intro k j hpar
      have ht : plan.isTubed ⟨k, j⟩ = true := (hisPar_iff_top k j).mp hpar
      have htm : (S1.t k).torusMap j = (BN ⟨⟨k, j⟩, ht⟩).G.torusMap (ρ' k).1 := dite_eq_left ht
      have hδ_eq : (S1.δ k).1 j = (BN ⟨⟨k, j⟩, ht⟩).G.r := dite_eq_left ht
      obtain ⟨b_q, hb_q⟩ := (BN ⟨⟨k, j⟩, ht⟩).hNeck_outer_eq
      refine ⟨b_q, fun q v hq_lo hq_hi hv_lt => ?_⟩
      obtain ⟨hcd, hinv⟩ := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq_hi])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_lt])
      have hq_inv : (euc4ToEuc2Prod (torusChordInv (torusChordMap (euc2ProdToEuc4 (q, v))))).1 = q := by
        rw [hinv, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv_inv : (euc4ToEuc2Prod (torusChordInv (torusChordMap (euc2ProdToEuc4 (q, v))))).2 = v := by
        rw [hinv, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [htm, hb_q (ρ' k).2.1 (hρ'_rmax k j ht) _ hcd (by rwa [hq_inv]) (by rwa [hq_inv]) (by rwa [hv_inv]),
        hq_inv, hv_inv, ← hδ_eq]
      have hq_pos : 0 < ‖q‖ := by linarith only [hq_lo]
      have hnu : ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := by
        unfold swarmNeckU
        rw [tgReflX2D_norm, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by linarith only [hq_hi]) (inv_nonneg.mpr hq_pos.le)),
          mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one]
      have hu_lt_a : ‖(S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q q‖ < B.a k := by
        have htri := norm_add_le ((S1.C k).u j) ((S1.δ k).1 j • swarmNeckU b_q q)
        have hsn : ‖(S1.δ k).1 j • swarmNeckU b_q q‖ = (S1.δ k).1 j * (3 - 8 * ‖q‖) := by
          rw [norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le, hnu]
        have hr_half : (S1.δ k).1 j ≤ (swarmS1Choice Qv k).radiusMax j / 2 := by
          rw [hδ_eq]; exact (BN ⟨⟨k, j⟩, ht⟩).hr_le_half_rad
        have h38 : 3 - 8 * ‖q‖ < 2 := by linarith only [hq_lo]
        have hprod : (S1.δ k).1 j * (3 - 8 * ‖q‖) ≤ (swarmS1Choice Qv k).radiusMax j := by
          nlinarith only [hr_half, h38, (S1.C k).size_pos (S1.δ k) j, hq_hi]
        linarith only [htri, hsn, hprod, hRg_u k j, hab_gt_Rg k, hBa_ge k]
      change (Qv.Q.S.whitney k).extMap _ =
        (Qv.Q.S.whitney k).extMap (preparedThinMap (ρ' k).1 (B.a k)
          (euc2ProdToEuc4 ((S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q q, v)))
      rw [preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith only [(B.a_room k).2] : 2 * B.a k < 1) (by linarith only [hu_lt_a])]
      congr 1
      ext idx; fin_cases idx <;> simp [euc2ProdToEuc4]
    · intro k j hpar
      have ht : plan.isTubed ⟨k, j⟩ = true := (hisPar_iff_top k j).mp hpar
      exact sub24Prot_tubed_puncture_not_mem_torusCarrier hEx plan ⟨k, j⟩ ht k


end MainStage1Necks

section ExactDualMirror

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Halfway Monotone-Entry Stage-1 Raw Builder (`sub24Prot_exists_stage1_monotone_raw`)**:
Upgrade of `v0d_exists_stage1_exactDual_clear_extSplit_closedLoc` adding:
1. Two-shell halfway-split necks (`Sub24ProtStage1HalfwayNeck Qv hLift S1`),
2. Pre-Stage-1 contraction-sphere avoidance on ALL Stage-1 tori and closed `.localFill` balls,
3. Arbitrary `.localFill` puncture radius caps `δ_cap k j > 0`. -/
theorem sub24Prot_exists_stage1_monotone_raw
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {η_sph : ControlRadius} {starSet : Qv.Q.S.κ → Set M}
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOneGen η_sph (starSet m) Qv hLift m)
    (hSph_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sph₀ m).sphere.core)
    (α_cap ρ_cap : Qv.Q.S.κ → ℝ)
    (hα_cap : ∀ l, 0 < α_cap l) (hρ_cap : ∀ l, 0 < ρ_cap l)
    (a_min : Qv.Q.S.κ → ℝ) (ha_min : ∀ k, a_min k < 1 / 2)
    (ρ_min_cap : Qv.Q.S.κ → ℝ) (hρ_min_cap : ∀ k, 0 < ρ_min_cap k)
    (δ_cap : ∀ k : Qv.Q.S.κ, Fin (swarmS1Choice Qv k).g → ℝ)
    (hδ_cap : ∀ k j, 0 < δ_cap k j)
    {Z_extra : Set M} (hZ_closed : IsClosed Z_extra)
    (hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra) :
    let Z_exact : Set M := ⋃ k : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv k
    let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
      Set.range (Qv.capSmooth m c).disc.framing
    let K_sph : Set M := ⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core
    ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
      (∀ k, a_min k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_min_cap k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_cap k j) ∧
      (∀ k j, match S1.kind k j with
        | .localFill .. =>
            Disjoint
              ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))
              (Z_extra ∪ Z_exact ∪ Z_caps) ∧
            Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
              (Z_extra ∪ Z_exact ∪ Z_caps)
        | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
            0 < α ∧ α ≤ α_cap l ∧ α ≤ 1 / 200 ∧
            ρ_par ≤ ρ_cap l ∧ ρ_par ≤ α / 8 ∧
            (∃ K_n : Set M, IsCompact K_n ∧
              (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
                K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
              Disjoint K_n (Z_extra ∪ Z_exact ∪ Z_caps) ∧
              ∀ z ∈ modelPuncturedTorus4D,
                (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
                  (S1.t k).torusMap j z ∈ K_n) ∧
                (¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
                  (S1.t k).torusMap j z ∈
                    (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) ∧
            Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_exact ∧
            (∀ m (c : PreparedCapIndex (Qv.Q.transverseSurface m)), m ≠ l →
              Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
                (Set.range (Qv.capSmooth m c).disc.framing)) ∧
            (∀ z ∈ torusThickOpenDom ∩ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
              (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
                ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
              z ∈ (S1.t k).torusOpenDom j ∧
              (S1.t k).torusMap j z = (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z)) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      (∀ k j, Disjoint K_sph ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ k j, ¬ S1.isParTorus k j →
        Disjoint K_sph
          ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))) := by
  intro Z_exact Z_caps K_sph
  obtain ⟨hZe_cl, hZe_clear⟩ := swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift
  obtain ⟨S1, ha, hρ, hδ, hkind, hBase, hClosedLoc, hHalfway⟩ :=
    sub24Prot_exists_monotone_stage1_raw_inner Qv hLift hEx sph₀ hSph_lf
    α_cap ρ_cap hα_cap hρ_cap a_min ha_min ρ_min_cap hρ_min_cap δ_cap hδ_cap
    (hZ_closed.union hZe_cl)
    (fun l x hx hnq hmem => hmem.elim (hZ_clear l x hx hnq) (hZe_clear l x hnq))
  have hSubZ : Z_extra ∪ Z_exact ∪ Z_caps ⊆ (Z_extra ∪ Z_exact) ∪ K_sph ∪ Z_caps := fun y hy => by
    rcases hy with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inr h3
  have hSubSph : K_sph ⊆ (Z_extra ∪ Z_exact) ∪ K_sph ∪ Z_caps := fun y hy => Or.inl (Or.inr hy)
  refine ⟨S1, ha, hρ, hδ, fun k j => ?_, hBase, hClosedLoc, hHalfway, fun k j => ?_, fun k j hnot => ?_⟩
  · have hkj := hkind k j
    cases hk : S1.kind k j with
    | localFill V fill htor_eq _ _ _ _ _ =>
        rw [hk] at hkj
        have hkj' := hkj.mono_right hSubZ
        refine ⟨hkj', ?_⟩
        rw [htor_eq]
        exact hkj'.mono_left fill.htor_sub
    | parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB =>
        rw [hk] at hkj
        obtain ⟨hα0, hαle, hα200, hρle, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, hKn_split⟩, hExtEq⟩ := hkj
        have hKn_disj' := hKn_disj.mono_right hSubZ
        refine ⟨hα0, hαle, hα200, hρle, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj', hKn_split⟩, ?_, ?_, hExtEq⟩
        · refine (Disjoint.union_left
            (hKn_disj'.mono_right (Set.subset_union_right.trans Set.subset_union_left)) ?_).mono_left hsub
          rw [Set.disjoint_iUnion_right]; intro m
          refine Disjoint.union_right ?_ ?_
          · exact swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
              Qv hLift m l sgn hα0 hα200 hρ0 hρ8 (1 / 16)
          · let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
              Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
            have hSlabEq : (Qv.Q.cornerChart m).chart.scaledEmbed ''
                (swarmModelMeridianB.framing ''
                  {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) =
                (Qv.capSmooth m jB).disc.framing ''
                  {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
              ext y; constructor
              · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
                exact ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]⟩
              · rintro ⟨p, hp, rfl⟩
                exact ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
                  by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]⟩
            rw [hSlabEq]
            exact swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift m l
              (Qv.capSmooth m jB)
              (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp])
              sgn hα0 hα200 hρ0 hρ8
        · intro m c hml
          refine (Disjoint.union_left
            (hKn_disj'.mono_right ((Set.subset_iUnion₂ m c).trans Set.subset_union_right)) ?_).mono_left hsub
          have hT := (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture
          have hD : Disjoint
              ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
              (Set.range (Qv.capSmooth m c).disc.framing) := by
            rw [Qv.capSmooth_eq m c]
            exact Disjoint.union_left
              (Qv.cap_foreign_body_clear m l hml c).symm
              (Qv.cap_puncture_clear m l c).symm
          exact hD.mono_left hT
  · have hkj := hkind k j
    cases hk : S1.kind k j with
    | localFill V fill htor_eq _ _ _ _ _ =>
        rw [hk] at hkj
        rw [htor_eq]
        exact (hkj.mono_left fill.htor_sub).mono_right hSubSph |>.symm
    | parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB =>
        rw [hk] at hkj
        obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, _, hsub, hKn_disj, _⟩, _⟩ := hkj
        refine (Disjoint.union_left (hKn_disj.mono_right hSubSph) ?_).mono_left hsub |>.symm
        rw [Set.disjoint_iUnion_right]; intro m
        exact ((sph₀ m).clear_parTorus l sgn hα0 hα200 hρ0 hρ8).symm
  · have hkj := hkind k j
    cases hk : S1.kind k j with
    | localFill V fill htor_eq _ _ _ _ _ =>
        rw [hk] at hkj
        exact (hkj.mono_right hSubSph).symm
    | parallelTorus =>
        exfalso; exact hnot (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk])

end ExactDualMirror

end SwarmV5

#print axioms SwarmV5.sub24Prot_exists_stage1_monotone_raw

end Poincare4DModern.Core
