import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C1c_GuardedStage1Setup4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C1b2_TightFinishB4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C1b3_TightFinishA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c3_FamilyEpsStability4D

/-!
# Swarm Whitney 13 — Part 2C1: Guarded Stage-1 Multi-Sphere Ribbon Push-Off & Small-`ε` Stability

Combines:
- `Part2C0c3` (`swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill`),
- `Part2C1a` (`swarmW13_part2C_exists_step0`, unconditional cap-cutout-guarded Step 0),
- `Part2C1c` (`swarmW13_part2C_build_stage1_setup`, under the single 1-line `SwarmW13Part2CNeck0Clear`),
- `Part2C1b2/b3` (`swarmW13_part2C_singleHit_finish{B,A}_tight`, tight `‖z‖ ≤ 15/8` ribbon supports)

to choose uniform `0 < ε_sym k ≤ min (ε_stab k) (min (1/64) (ηM_sym k / 2))`, build `symFam`,
discharge the full small-`ε` stability package (`SwarmW13Part2CSymStabilityOutput`), push all
Whitney discs off every `symFam.sph k` (keeping the unique transverse hit at `pre.x_sym k`),
and preserve `BandRadialScaled`, corner freezing (`swarmV5SealBodyModelDisc`), tight star-union
support (`hW₁_rng_sub`), and every clearance needed by Stage 2 (`Part2C2`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section GuardedStage1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Tight push-off envelope around symmetric chart `k` (contained in `pre.closedEnvelope k`). -/
def swarmW13_part2C_tightEnv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing ∪
    (pre.C_par k).scaledEmbed '' (symRibBoxB_tight ∪ symRibBoxA_tight)

lemma swarmW13_part2C_tightEnv_sub_env
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) :
    swarmW13_part2C_tightEnv pre k ⊆ pre.closedEnvelope k := by
  refine Set.union_subset_union_right _ (Set.image_mono ?_)
  rintro z (hB | hA)
  · exact mem_closedBall_zero_iff.mpr (hB.1.trans (by norm_num))
  · exact mem_closedBall_zero_iff.mpr (hA.1.trans (by norm_num))

/-- Complete Stage-1 push-off + small-`ε` symmetric stability package fed directly into Stage 2. -/
structure SwarmW13Part2CStage1Data
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) where
  ε_sym : fb.B.S3.S.κ → ℝ
  hε_pos : ∀ k, 0 < ε_sym k
  hε_le : ∀ k, ε_sym k ≤ 1 / 64
  hε_leη : ∀ k, ε_sym k ≤ pre.ηM_sym k / 2
  symFam : SwarmV5FinalSymSphereFamily fb pre.C_par pre.MA_par pre.MB_par pre.ηM_sym pre.x_sym ε_sym
  hSymStab : SwarmW13Part2CSymStabilityOutput fb pre ε_sym symFam.sph
  x_q : fb.B.S3.S.κ → ClosedD2
  hx_q_hit : ∀ l, (fb.B.S3.S.whitney l).core (x_q l) = fb.B.S3.pkg.q l
  hx_q_pos : ∀ l, 0 < ‖(x_q l : Euc 2)‖
  hx_q_lt_band : ∀ l, ‖(x_q l : Euc 2)‖ < fb.B.S3.bandStart l
  hx_q_uniq : ∀ l y, (fb.B.S3.S.whitney l).core y = fb.B.S3.pkg.q l → y = x_q l
  W₁ : ∀ l, CInfFramedDisc (fb.B.S3.S.b_W l)
  hW₁_bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W₁ l).extMap (handleToEuc4 p)) ∘ (W₁ l).extMap) (handleToEuc4 p))
  hW₁_band_eq : ∀ l (p : StandardHandle), fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W₁ l).framing p = (fb.B.S3.S.whitney l).framing p
  hW₁_br : ∀ l, BandRadialScaled (fb.B.S3.S.whitney l) (W₁ l) (fb.B.S3.bandStart l)
  hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W₁ l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW₁_self_central : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart l ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart l
  hW₁_rng_sub : ∀ l, Set.range (W₁ l).framing ⊆ Set.range (fb.B.S3.S.whitney l).framing ∪
    ⋃ k ∈ {k : fb.B.S3.S.κ | (Set.range (fb.B.S3.S.whitney l).framing ∩ pre.closedEnvelope k).Nonempty},
      pre.closedEnvelope k
  hW₁_small : ∀ l, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W₁ l).framing)
  hW₁_lf : LocallyFinite fun l => Set.range (W₁ l).framing
  hW₁_outer_clear : ∀ k l, k ≠ l →
    Disjoint ((W₁ k).core '' {x : ClosedD2 | fb.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (W₁ l).framing)
  hW₁_central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W₁ l).core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
  hW₁_foreign_collar : ∀ l m, l ≠ m →
    Disjoint (Set.range (W₁ l).core) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  hW₁_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W₁ l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW₁_own_corner_fwd : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
    (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hW₁_own_corner_bwd_W : ∀ l (x : ClosedD2),
    (W₁ l).core x ∈ Set.range (fb.B.S3.S.whitney l).core ∩
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
    (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hW₁_foreign_corner_W : ∀ k l, k ≠ l →
    Disjoint (Set.range (W₁ l).core)
      (Set.range (fb.B.S3.S.whitney k).core ∩
        (fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
  hW₁_own_bodyPunc : ∀ l (x : ClosedD2),
    (W₁ l).core x ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing →
    (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hW₁_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W₁ l).core)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW₁_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hW₁_q_ev : ∀ l, discCoreMap4D (W₁ l) =ᶠ[𝓝 (x_q l).1] discCoreMap4D (fb.B.S3.S.whitney l)
  hW₁_sym_hit : ∀ k, (W₁ k).core (pre.x_sym k) = pre.sym_q k
  hW₁_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W₁ k))
    (swarmV5SphereCoreAt (symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW₁_sym_clear : ∀ k l (x : ClosedD2) (u : SphereS2),
    (symFam.sph k).sphere.core u = (W₁ l).core x → l = k ∧ x = pre.x_sym k ∧ u = symHitPole

private lemma fold_max_lt {α : Type*} (s : Finset α) (c B : ℝ) (f : α → ℝ)
    (hc : c < B) (hf : ∀ a ∈ s, f a < B) :
    s.fold max c f < B ∧ ∀ a ∈ s, f a ≤ s.fold max c f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hc, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    have ih' := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Finset.fold_insert ha]
    refine ⟨max_lt (hf a (Finset.mem_insert_self a s)) ih'.1, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact le_max_left _ _
    · exact (ih'.2 b hbs).trans (le_max_right _ _)

private lemma stage1_symCore_mem_coreUniv {ε : ℝ} (hε0 : 0 < ε) (hε64 : ε ≤ 1 / 64)
    {q : SphereS2} (hB : 1 / 128 ≤ symRadSqB q.1) (hA : 1 / 128 ≤ symRadSqA q.1) :
    symCore ε q.1 ∈ swarmW09CSymCoreUnivBox := by
  rw [← symModel_zero ε 0 q.1]
  exact swarmW09C_symModel_mem_symCoreUnivBox hε0 hε64 le_rfl (by norm_num) q hB hA (by simp)

set_option maxHeartbeats 1600000 in
/-- **Main Stage-1 + Small-`ε` Stability Theorem (`swarmW13_part2C_exists_stage1_with_epsStability`)**:
Constructs `SwarmW13Part2CStage1Data fb pre` using ONLY `SwarmW13Part2CNeck0Clear fb pre` (no
avoidable rib-box hypotheses, using cap-cutout-guarded `x_sym_unique_model` and tight `‖z‖ ≤ 15/8`
ribbon push-offs!). -/
theorem swarmW13_part2C_exists_stage1_with_epsStability
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hNeck0 : SwarmW13Part2CNeck0Clear fb pre) :
    Nonempty (SwarmW13Part2CStage1Data fb pre) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let κ := fb.B.S3.S.κ
  let W₀ := fb.B.S3.S.whitney
  let bS := fb.B.S3.bandStart
  let Corner4 : κ → Set M := fun m =>
    (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hBP_sub_c4 : ∀ m, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing ⊆ Corner4 m := fun m => by
    have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
    exact Set.union_subset ((fb.B.S3.pkg.lift m).body_in_ball2.trans (Set.image_mono h24))
      ((fb.B.S3.pkg.lift m).puncture_in_ball2.trans (Set.image_mono h24))
  -- 1. Obtain `ε_stab`, Step-0 clean discs `st0`, and Stage-1 local setup `setup`:
  obtain ⟨ε_stab, hεstab_bd, hεstab_spec⟩ :=
    swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill fb pre
  obtain ⟨st0⟩ := swarmW13_part2C_exists_step0 fb pre
  obtain ⟨setup⟩ := swarmW13_part2C_build_stage1_setup fb pre hNeck0 st0
  let Hits := swarmW13_part2C_hits st0
  let Mdisc := swarmW13_part2C_Mdisc pre
  let D_hit := setup.D_hit
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union
      ((isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
        ((pre.C_par k).scaledEmbed_continuousOn (pre.hR_par k).le |>.mono
          (Metric.closedBall_subset_closedBall (by norm_num))))
  have hHit_W0_env : ∀ l (h : Hits l),
      (Set.range (W₀ l).framing ∩ pre.closedEnvelope h.1.1).Nonempty := fun l h => by
    refine ⟨(st0.W_s0 l).core h.1.2.2.1, st0.sub l ((st0.W_s0 l).range_core_subset ⟨_, rfl⟩), ?_⟩
    rw [h.2]; cases h.1.2.1
    · exact Or.inl (Or.inl ((pre.MA_par h.1.1).range_core_subset ⟨_, rfl⟩))
    · exact Or.inl (Or.inr ((pre.MB_par h.1.1).range_core_subset ⟨_, rfl⟩))
  -- 2. Choose per-sphere `ε_sym k ≤ min (ε_stab k) (min (1/64) (ηM_sym k / 2))`:
  have hEps_ex : ∀ k : κ, ∃ ε_k : ℝ, 0 < ε_k ∧ ε_k ≤ ε_stab k ∧
      ε_k ≤ 1 / 64 ∧ ε_k ≤ pre.ηM_sym k / 2 ∧
      (∀ (l : κ) (h : Hits l), h.1.1 = k →
        4 * ε_k ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
        Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
          ((pre.C_par k).scaledEmbed '' symNeckSet ε_k) ∧
        Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
          ((Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k}) ∧
        Disjoint ((Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
              ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
          ((pre.C_par k).scaledEmbed '' symNeckSet ε_k) ∧
        Disjoint ((Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
          ((Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k}) ∧
        Disjoint ((Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
          ((Mdisc k h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k})) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
        ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k}) ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxB) ∧
      Disjoint ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
        ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k}) ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      Disjoint ((pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k})
        ((pre.C_par k).scaledEmbed '' symRibBoxA) ∧
      (∀ (l : κ) (h : Hits l), h.1.1 ≠ k →
        Disjoint ((D_hit l h).Supp01 ∪
            (st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k})) ∧
      (∀ l : κ, Disjoint
        ((st0.W_s0 l).core '' {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
        ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k} ∪
         (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k})) := by
    intro k
    let NearL : Set κ := {l : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}
    have hNearL_fin : NearL.Finite :=
      (swarmW13_locallyFinite_finite_inter_compact fb.B.S3.S.whitney_lf (hEnv_cpt k)).subset
        fun _ ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    let NearK' : Set κ := {k' : κ | (pre.closedEnvelope k' ∩ pre.closedEnvelope k).Nonempty}
    have hNearK'_fin : NearK'.Finite :=
      (swarmW13_locallyFinite_finite_inter_compact pre.env_lf (hEnv_cpt k)).subset
        fun _ ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩
    let RelL : Set κ := NearL ∪ ⋃ k' ∈ NearK',
      {l : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k').Nonempty}
    have hRelL_fin : RelL.Finite := hNearL_fin.union (hNearK'_fin.biUnion fun k' _ =>
      (swarmW13_locallyFinite_finite_inter_compact fb.B.S3.S.whitney_lf (hEnv_cpt k')).subset
        fun _ ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩)
    -- Ribbon-box tube clearances `ρ_b1..ρ_b4`:
    let oc := OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)
    have hRibB_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxB) :=
      (isCompact_symRibBoxB.image_of_continuousOn
        (oc.smooth_on.continuousOn.mono symRibBoxB_subset_ball4)).isClosed
    have hRibA_cl : IsClosed ((pre.C_par k).scaledEmbed '' symRibBoxA) :=
      (isCompact_symRibBoxA.image_of_continuousOn
        (oc.smooth_on.continuousOn.mono symRibBoxA_subset_ball4)).isClosed
    have hHalf_cpt : IsCompact {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2} :=
      (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
        (isClosed_le continuous_subtype_val.norm continuous_const) (Set.subset_univ _)
    obtain ⟨ρ_b1, hρb1_pos, _, hρb1⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
      hHalf_cpt hRibB_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k true (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
    obtain ⟨ρ_b2, hρb2_pos, _, hρb2⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      isCompact_univ hRibB_cl fun u _ ⟨z, hz, hEq⟩ => by
        by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
        · exact pre.M_int_avoid_neck_rib k false (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inl (Or.inr hz), hEq⟩
        · push Not at hu
          let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hcol : (pre.MA_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianA (pre.ηM_sym k) p0) :=
            pre.hMA_col k p0 (by linarith)
          have hzeq := oc.injective (symRibBoxB_subset_ball4 hz)
            (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) u).2 (hEq.trans hcol)
          have h0 := hz.2.1; rw [hzeq] at h0
          have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
          simp [symFlatMeridianA] at h0; linarith [(abs_le.mp hu0).1]
    obtain ⟨ρ_b3, hρb3_pos, _, hρb3⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
      hHalf_cpt hRibA_cl fun u hu ⟨z, hz, hEq⟩ =>
        pre.M_int_avoid_neck_rib k false (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inr hz, hEq⟩
    obtain ⟨ρ_b4, hρb4_pos, _, hρb4⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
      isCompact_univ hRibA_cl fun u _ ⟨z, hz, hEq⟩ => by
        by_cases hu : ‖(u : Euc 2)‖ ≤ 1 / 2
        · exact pre.M_int_avoid_neck_rib k true (1 / 64) (by norm_num) le_rfl u hu ⟨z, Or.inr hz, hEq⟩
        · push Not at hu
          let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hcol : (pre.MB_par k).core u = (pre.C_par k).scaledEmbed (symFlatMeridianB (pre.ηM_sym k) p0) :=
            pre.hMB_col k p0 (by linarith)
          have hzeq := oc.injective (symRibBoxA_subset_ball4 hz)
            (swarmW13_symFlat_core_mem_ball4 (pre.ηM_sym k) u).1 (hEq.trans hcol)
          have h2 := hz.2.1; rw [hzeq] at h2
          have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
          simp [symFlatMeridianB] at h2; linarith [(abs_le.mp hu0).1]
    let ε_b : ℝ := min (ε_stab k) (pre.ηM_sym k * min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4))
    have hεb_pos : 0 < ε_b := lt_min (hεstab_bd k).1
      (mul_pos (pre.hηM_pos k) (lt_min (lt_min hρb1_pos hρb2_pos) (lt_min hρb3_pos hρb4_pos)))
    -- Per-`l` threshold `ε_l > 0`:
    have hεL_ex : ∀ l : κ, ∃ ε_l : ℝ, 0 < ε_l ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 64 → ε ≤ ε_l →
        (∀ h : Hits l, h.1.1 = k →
          4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
          Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
            ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
          Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
            ((Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
          Disjoint ((Mdisc k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
            ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
          Disjoint ((Mdisc k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
            ((Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
          Disjoint ((Mdisc k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
            ((Mdisc k h.1.2.1).framing ''
              {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
        (∀ h : Hits l, h.1.1 ≠ k →
          Disjoint ((D_hit l h).Supp01 ∪
              (st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
            ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
             (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
        Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖})
          ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
           (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) := by
      intro l
      let K_out_dom : Set ClosedD2 := {x | ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖}
      have hKout_cl : IsClosed K_out_dom := by
        have : K_out_dom = ⋂ h : Hits l, {x : ClosedD2 | (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖} := by
          ext x; simp [K_out_dom]
        rw [this]
        exact isClosed_iInter fun h => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hKout_img_cl : IsClosed ((st0.W_s0 l).core '' K_out_dom) :=
        (((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset hKout_cl (Set.subset_univ _)).image
          (st0.W_s0 l).core.continuous).isClosed
      obtain ⟨ρ_dA, hρdA_pos, _, hρdA⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
        isCompact_univ hKout_img_cl fun u _ ⟨x, hxOut, hxEq⟩ => by
          have hle := hxOut ⟨(k, false, x, u), hxEq⟩; simp only [sub_self, norm_zero] at hle
          linarith [(D_hit l ⟨(k, false, x, u), hxEq⟩).r_h_pos]
      obtain ⟨ρ_dB, hρdB_pos, _, hρdB⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
        isCompact_univ hKout_img_cl fun u _ ⟨x, hxOut, hxEq⟩ => by
          have hle := hxOut ⟨(k, true, x, u), hxEq⟩; simp only [sub_self, norm_zero] at hle
          linarith [(D_hit l ⟨(k, true, x, u), hxEq⟩).r_h_pos]
      have hPerHit : ∀ h : Hits l, ∃ ε_h : ℝ, 0 < ε_h ∧
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 64 → ε ≤ ε_h →
            (h.1.1 = k →
              4 * ε ≤ min (pre.ηM_sym k * (D_hit l h).ρ_cap) (1 / 4) ∧
              Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
                    ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((pre.C_par k).scaledEmbed '' symNeckSet ε) ∧
              Disjoint ((Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((Mdisc k (!h.1.2.1)).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k}) ∧
              Disjoint ((Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
                ((Mdisc k h.1.2.1).framing ''
                  {p : StandardHandle | p.1.1 ∉ (D_hit l h).K_u_big ∧ ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) ∧
            (h.1.1 ≠ k →
              Disjoint ((D_hit l h).Supp01 ∪
                  (st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
                ((pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k} ∪
                 (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε / pre.ηM_sym k})) := by
        intro h
        let Wball : Set M := (st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h}
        have hWball_cl : IsClosed Wball :=
          (((isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
            (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)
            (Set.subset_univ _)).image (st0.W_s0 l).core.continuous).isClosed
        by_cases hkEq : h.1.1 = k
        · let D := D_hit l h
          let McoreSet : Set M := (Mdisc h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}
          let McoreIntSet : Set M := (Mdisc h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube}
          have hMcore_cl : IsClosed McoreSet :=
            (((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const))
              (Set.subset_univ _)).image (Mdisc h.1.1 h.1.2.1).framing.continuous).isClosed
          have hMcoreInt_cl : IsClosed McoreIntSet :=
            (((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
              ((D.K_u_core_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
                ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
                  (isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const)))
              (Set.subset_univ _)).image (Mdisc h.1.1 h.1.2.1).framing.continuous).isClosed
          obtain ⟨ε_n2, hεn2_pos, hεn2⟩ := swarmW13_exists_eps_avoid_neck
            (pre.C_par h.1.1) (pre.hR_par h.1.1) hMcoreInt_cl
            ((setup.hD_MintAvInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inr hz, hEq⟩))
          obtain ⟨ρ_wOpp, hρwOpp_pos, _, hρwOpp⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (Mdisc h.1.1 (!h.1.2.1)) isCompact_univ hWball_cl fun u _ hW =>
              Set.disjoint_left.mp (setup.hD_avInt l h) hW (Or.inl (Or.inr ⟨u, rfl⟩))
          obtain ⟨ρ_mOpp, hρmOpp_pos, _, hρmOpp⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (Mdisc h.1.1 (!h.1.2.1)) isCompact_univ hMcore_cl fun u _ hM =>
              Set.disjoint_left.mp (setup.hD_McoreAvExtra l h) hM
                (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u, rfl⟩)))))))
          let K_out_M : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ D.K_u_open}
          have hKoutM_cpt : IsCompact K_out_M :=
            (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).of_isClosed_subset
              (D.K_u_open_isOpen.isClosed_compl.preimage continuous_subtype_val) (Set.subset_univ _)
          obtain ⟨ρ_mOut, hρmOut_pos, _, hρmOut⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2
            (Mdisc h.1.1 h.1.2.1) hKoutM_cpt hMcore_cl fun u hu hM =>
              Set.disjoint_left.mp D.core_out_disj hM ⟨u, hu, rfl⟩
          let ε_cap : ℝ := min (pre.ηM_sym h.1.1 * D.ρ_cap) (1 / 4) / 4
          have hεcap_pos : 0 < ε_cap := div_pos
            (lt_min (mul_pos (pre.hηM_pos h.1.1) D.ρ_cap_pos) (by norm_num)) (by norm_num)
          let ε_h : ℝ := min (min ε_cap ε_n2) (pre.ηM_sym h.1.1 * min (min ρ_wOpp ρ_mOpp) ρ_mOut)
          have hεh_pos : 0 < ε_h := lt_min (lt_min hεcap_pos hεn2_pos)
            (mul_pos (pre.hηM_pos h.1.1) (lt_min (lt_min hρwOpp_pos hρmOpp_pos) hρmOut_pos))
          refine ⟨ε_h, hεh_pos, fun {ε} hε0 hε64 hεle => ⟨fun _ => ?_, fun hne => absurd hkEq hne⟩⟩
          subst hkEq
          have hle_cap : ε ≤ ε_cap := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
          have hle_n2 : ε ≤ ε_n2 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
          have hle_ρ : ε / pre.ηM_sym h.1.1 ≤ min (min ρ_wOpp ρ_mOpp) ρ_mOut :=
            (div_le_iff₀ (pre.hηM_pos h.1.1)).mpr (by have := hεle.trans (min_le_right _ _); linarith)
          refine ⟨by dsimp only [ε_cap] at hle_cap; linarith, ?_, ?_, hεn2 ε hε0 hle_n2, ?_, ?_⟩
          · -- `Wball` avoids `symNeckSet ε` directly via `st0.x_sym_unique_model`!
            rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨q, ⟨hqB, hqA⟩, rfl⟩, hEq⟩
            obtain ⟨hlk, hxs, _⟩ := st0.x_sym_unique_model h.1.1 l hε0 hε64 x q
              (by linarith) (by linarith) hEq.symm
            have h1 := setup.hr_sep_s l h
            have hx_eq : (pre.x_sym l : Euc 2) = x.1 := by rw [hlk, ← hxs]
            rw [hx_eq, dist_eq_norm, norm_sub_rev] at h1
            linarith [show ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ D.r_h from hx,
              setup.hD_rh l h, setup.hr_sep_pos l h, setup.hr_s_pos l]
          · exact hρwOpp.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact
              ⟨p, ⟨Set.mem_univ _, hp.trans (hle_ρ.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩, hEq⟩)
          · exact hρmOpp.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact
              ⟨p, ⟨Set.mem_univ _, hp.trans (hle_ρ.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩, hEq⟩)
          · exact hρmOut.symm.mono_right (by rintro _ ⟨p, ⟨hnotB, hp⟩, hEq⟩; exact
              ⟨p, ⟨fun ho => hnotB (D.K_u_open_sub_big ho), hp.trans (hle_ρ.trans (min_le_right _ _))⟩, hEq⟩)
        · have hUnion_cl : IsClosed ((D_hit l h).Supp01 ∪ Wball) :=
            (D_hit l h).Supp01_cpt.isClosed.union hWball_cl
          have hUnion_disj_coreEnv : Disjoint ((D_hit l h).Supp01 ∪ Wball) (swarmW13_part2C_coreEnv pre k) :=
            Set.disjoint_union_left.mpr
              ⟨(setup.hD_avExtra l h).mono_right fun _ hy =>
                  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                    (Set.mem_iUnion.mpr ⟨⟨k, Ne.symm hkEq⟩, hy⟩))))))),
               (setup.hD_avInt l h).mono_right fun _ hy =>
                  Or.inr (Set.mem_iUnion.mpr ⟨⟨k, Ne.symm hkEq⟩, hy⟩)⟩
          obtain ⟨ρ_fA, hρfA_pos, _, hρfA⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MA_par k)
            isCompact_univ hUnion_cl fun u _ hm =>
              Set.disjoint_left.mp hUnion_disj_coreEnv hm (Or.inl (Or.inl ⟨u, rfl⟩))
          obtain ⟨ρ_fB, hρfB_pos, _, hρfB⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 (pre.MB_par k)
            isCompact_univ hUnion_cl fun u _ hm =>
              Set.disjoint_left.mp hUnion_disj_coreEnv hm (Or.inl (Or.inr ⟨u, rfl⟩))
          refine ⟨pre.ηM_sym k * min ρ_fA ρ_fB,
            mul_pos (pre.hηM_pos k) (lt_min hρfA_pos hρfB_pos),
            fun {ε} _ _ hεle => ⟨fun hEq => absurd hEq hkEq, fun _ => ?_⟩⟩
          have hdiv : ε / pre.ηM_sym k ≤ min ρ_fA ρ_fB :=
            (div_le_iff₀ (pre.hηM_pos k)).mpr (by linarith)
          exact Set.disjoint_union_right.mpr
            ⟨hρfA.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact
                ⟨p, ⟨Set.mem_univ _, hp.trans (hdiv.trans (min_le_left _ _))⟩, hEq⟩),
             hρfB.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact
                ⟨p, ⟨Set.mem_univ _, hp.trans (hdiv.trans (min_le_right _ _))⟩, hEq⟩)⟩
      choose ε_hit hεhit_pos hεhit_spec using hPerHit
      let FH : Finset (Hits l) :=
        (setup.hHits_fin l).toFinset.attach.image fun h => ⟨h.1, (setup.hHits_fin l).mem_toFinset.mp h.2⟩
      have hFH_all : ∀ h : Hits l, h ∈ FH := fun h =>
        Finset.mem_image.mpr ⟨⟨h.1, (setup.hHits_fin l).mem_toFinset.mpr h.2⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩
      let ε_d : ℝ := pre.ηM_sym k * min ρ_dA ρ_dB
      have hεd_pos : 0 < ε_d := mul_pos (pre.hηM_pos k) (lt_min hρdA_pos hρdB_pos)
      have hfold := swarmW13_part2C_fold_min FH ε_d ε_hit hεd_pos hεhit_pos
      refine ⟨FH.fold min ε_d ε_hit, hfold.1, fun {ε} hε0 hε64 hεle => ?_⟩
      have hdiv : ε / pre.ηM_sym k ≤ min ρ_dA ρ_dB :=
        (div_le_iff₀ (pre.hηM_pos k)).mpr (by have := hεle.trans hfold.2.1; dsimp only [ε_d] at this; linarith)
      refine ⟨fun h hkEq => (hεhit_spec h hε0 hε64 (hεle.trans (hfold.2.2 h (hFH_all h)))).1 hkEq,
        fun h hkNe => (hεhit_spec h hε0 hε64 (hεle.trans (hfold.2.2 h (hFH_all h)))).2 hkNe,
        Set.disjoint_union_right.mpr
          ⟨hρdA.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact
              ⟨p, ⟨Set.mem_univ _, hp.trans (hdiv.trans (min_le_left _ _))⟩, hEq⟩),
           hρdB.symm.mono_right (by rintro _ ⟨p, hp, hEq⟩; exact
              ⟨p, ⟨Set.mem_univ _, hp.trans (hdiv.trans (min_le_right _ _))⟩, hEq⟩)⟩⟩
    choose ε_L hεL_pos hεL_spec using hεL_ex
    let FRel : Finset κ := hRelL_fin.toFinset
    have hfoldK := swarmW13_part2C_fold_min FRel ε_b ε_L hεb_pos hεL_pos
    let ε_k : ℝ := FRel.fold min ε_b ε_L
    have hεk_pos : 0 < ε_k := hfoldK.1
    have hεk_le_b : ε_k ≤ ε_b := hfoldK.2.1
    have hεk_le_stab : ε_k ≤ ε_stab k := hεk_le_b.trans (min_le_left _ _)
    have hεk_le64 : ε_k ≤ 1 / 64 := hεk_le_stab.trans ((hεstab_bd k).2.trans (min_le_left _ _))
    have hεk_leη : ε_k ≤ pre.ηM_sym k / 2 := hεk_le_stab.trans ((hεstab_bd k).2.trans (min_le_right _ _))
    have hεk_div_b : ε_k / pre.ηM_sym k ≤ min (min ρ_b1 ρ_b2) (min ρ_b3 ρ_b4) :=
      (div_le_iff₀ (pre.hηM_pos k)).mpr (by have := hεk_le_b.trans (min_le_right _ _); linarith)
    have hTgt_sub_env :
        (pre.MA_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k} ∪
        (pre.MB_par k).framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ε_k / pre.ηM_sym k} ⊆
        pre.closedEnvelope k :=
      Set.union_subset
        ((Set.image_subset_range _ _).trans (Set.subset_union_left.trans Set.subset_union_left))
        ((Set.image_subset_range _ _).trans (Set.subset_union_right.trans Set.subset_union_left))
    refine ⟨ε_k, hεk_pos, hεk_le_stab, hεk_le64, hεk_leη, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l h hkEq
      have hlRel : l ∈ RelL := Or.inl (by have hw := hHit_W0_env l h; rwa [hkEq] at hw)
      exact (hεL_spec l hεk_pos hεk_le64 (hfoldK.2.2 l (hRelL_fin.mem_toFinset.mpr hlRel))).1 h hkEq
    · exact hρb1.mono_left (by rintro _ ⟨p, ⟨h1, h2⟩, hEq⟩; exact
        ⟨p, ⟨h1, h2.trans (hεk_div_b.trans ((min_le_left _ _).trans (min_le_left _ _)))⟩, hEq⟩)
    · exact hρb2.mono_left (by rintro _ ⟨p, h2, hEq⟩; exact
        ⟨p, ⟨Set.mem_univ _, h2.trans (hεk_div_b.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩, hEq⟩)
    · exact hρb3.mono_left (by rintro _ ⟨p, ⟨h1, h2⟩, hEq⟩; exact
        ⟨p, ⟨h1, h2.trans (hεk_div_b.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩, hEq⟩)
    · exact hρb4.mono_left (by rintro _ ⟨p, h2, hEq⟩; exact
        ⟨p, ⟨Set.mem_univ _, h2.trans (hεk_div_b.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩, hEq⟩)
    · intro l h hkNe
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hεk_pos hεk_le64 (hfoldK.2.2 l (hRelL_fin.mem_toFinset.mpr hlRel))).2.1 h hkNe
      · refine Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun y hyS hyT => ?_,
          Set.disjoint_left.mpr (by rintro _ ⟨x, _, rfl⟩ hyT; exact hlRel (Or.inl ⟨_,
            st0.sub l ((st0.W_s0 l).range_core_subset ⟨x, rfl⟩), hTgt_sub_env hyT⟩))⟩
        have hyE' : y ∈ pre.closedEnvelope h.1.1 := by
          obtain ⟨p, _, hpEq⟩ := (D_hit l h).Supp01_sub hyS; rw [← hpEq]
          cases h.1.2.1; exact Or.inl (Or.inl ⟨p, rfl⟩); exact Or.inl (Or.inr ⟨p, rfl⟩)
        exact hlRel (Or.inr (Set.mem_iUnion₂.mpr ⟨h.1.1, ⟨y, hyE', hTgt_sub_env hyT⟩, hHit_W0_env l h⟩))
    · intro l
      by_cases hlRel : l ∈ RelL
      · exact (hεL_spec l hεk_pos hεk_le64 (hfoldK.2.2 l (hRelL_fin.mem_toFinset.mpr hlRel))).2.2
      · exact Set.disjoint_left.mpr (by rintro _ ⟨x, _, rfl⟩ hyT; exact hlRel (Or.inl ⟨_,
          st0.sub l ((st0.W_s0 l).range_core_subset ⟨x, rfl⟩), hTgt_sub_env hyT⟩))
  choose ε_sym hε_pos hε_le_stab hε_le hε_leη hε_onHit hε_ribB1 hε_ribB2 hε_ribA1 hε_ribA2
    hε_forHit hε_outW using hEps_ex
  -- 3. Build `symFam` & small-`ε` stability package `hSymStab`:
  obtain ⟨symFam⟩ := pre.build_sym ε_sym hε_pos hε_le
  have hSymStab := hεstab_spec ε_sym hε_pos hε_le_stab symFam
  -- 4. Finish every hit `(l, h)` using tight `‖z‖ ≤ 15/8` ribbon diffeos (`Part2C1b2/b3`):
  have hFinish_ex : ∀ (l : κ) (h : Hits l),
      ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ swarmW13_part2C_tightEnv pre h.1.1 ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ →
          ‖u - h.1.2.2.1.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (st0.W_s0 l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - h.1.2.2.1.1‖ < (D_hit l h).r_h →
          ∀ m : κ, Φ_h ((st0.W_s0 l).core x) ∉ Set.range (symFam.sph m).sphere.core) := by
    intro l ⟨⟨k, side, x_h, u_h⟩, hMem⟩
    let h : Hits l := ⟨(k, side, x_h, u_h), hMem⟩
    have hOn := hε_onHit k l h rfl
    have hFinOne : ∃ (Φ_h : SmoothDiffeo4D M) (Supp_h : Set M),
        IsCompact Supp_h ∧
        Supp_h ⊆ (D_hit l h).Supp01 ∪
          (pre.C_par k).scaledEmbed '' (if side then symRibBoxB_tight else symRibBoxA_tight) ∧
        (∀ y : M, y ∉ Supp_h → Φ_h y = y ∧ Φ_h.toHomeomorph.symm y = y) ∧
        (∀ u v : Euc 2, (D_hit l h).r_h / 2 < ‖u - x_h.1‖ →
          ‖u - x_h.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
          (st0.W_s0 l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉ Supp_h) ∧
        (∀ x : ClosedD2, ‖(x : Euc 2) - x_h.1‖ < (D_hit l h).r_h →
          Φ_h ((st0.W_s0 l).core x) ∉ Set.range (symFam.sph k).sphere.core) := by
      cases side
      · exact swarmW13_part2C_singleHit_finishA_tight (pre.C_par k) (pre.hR_par k)
          (swarmW13_part2C_ws0K st0 l) (pre.MA_par k) (pre.MB_par k)
          (hε_pos k) ((hε_le k).trans (by norm_num)) (pre.hηM_pos k) (pre.hηM_le1 k)
          (fun p hp => pre.hMA_col k p (by linarith)) (fun p hp => pre.hMB_col k p (by linarith))
          (D_hit l h) (symFam.sph k) hOn.1
          ((setup.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩))
          hOn.2.1 hOn.2.2.1
          ((setup.hD_MintAvInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩))
          hOn.2.2.2.1 hOn.2.2.2.2.1 hOn.2.2.2.2.2 (hε_ribA1 k) (hε_ribA2 k)
          (fun u v hlo hhi hv ⟨z, hz, hEq⟩ => setup.hD_annInt l h u v hlo hhi hv
            (Or.inl (Or.inl ⟨z, Or.inl (Or.inr hz), hEq⟩)))
      · exact swarmW13_part2C_singleHit_finishB_tight (pre.C_par k) (pre.hR_par k)
          (swarmW13_part2C_ws0K st0 l) (pre.MA_par k) (pre.MB_par k)
          (hε_pos k) ((hε_le k).trans (by norm_num)) (pre.hηM_pos k) (pre.hηM_le1 k)
          (fun p hp => pre.hMA_col k p (by linarith)) (fun p hp => pre.hMB_col k p (by linarith))
          (D_hit l h) (symFam.sph k) hOn.1
          ((setup.hD_avInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩))
          hOn.2.1 hOn.2.2.1
          ((setup.hD_MintAvInt l h).mono_right fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩))
          hOn.2.2.2.1 hOn.2.2.2.2.1 hOn.2.2.2.2.2 (hε_ribB1 k) (hε_ribB2 k)
          (fun u v hlo hhi hv ⟨z, hz, hEq⟩ => setup.hD_annInt l h u v hlo hhi hv
            (Or.inl (Or.inl ⟨z, Or.inl (Or.inl hz), hEq⟩)))
    obtain ⟨Φ_h, Supp_h, hSh_cpt, hSh_sub, hΦh_out, hAnn_h, hClear_k⟩ := hFinOne
    have hSh_tight : Supp_h ⊆ swarmW13_part2C_tightEnv pre k :=
      hSh_sub.trans (Set.union_subset
        (fun y hy => by
          obtain ⟨p, _, hpEq⟩ := (D_hit l h).Supp01_sub hy; rw [← hpEq]
          cases side; exact Or.inl (Or.inl ⟨p, rfl⟩); exact Or.inl (Or.inr ⟨p, rfl⟩))
        (Set.image_mono (by cases side; exact Set.subset_union_right; exact Set.subset_union_left)
          |>.trans Set.subset_union_right))
    refine ⟨Φ_h, Supp_h, hSh_cpt, hSh_tight, hΦh_out, hAnn_h, fun x hx m ⟨q, hqEq⟩ => ?_⟩
    by_cases hmk : m = k
    · subst hmk; exact hClear_k x hx ⟨q, hqEq⟩
    · have hcase := swarmW13_part2C_symSphere_core_cases64 (hε_pos m) (pre.hηM_pos m) (hε_leη m)
        (symFam.sph m) q
      by_cases hInS : Φ_h ((st0.W_s0 l).core x) ∈ Supp_h
      · rcases hSh_sub hInS with hIn01 | hInRib
        · rcases hcase with hA | hB | ⟨hqB, hqA, hMod⟩
          · exact Set.disjoint_left.mp (hε_forHit m l h (Ne.symm hmk)) (Or.inl hIn01) (hqEq ▸ Or.inl hA)
          · exact Set.disjoint_left.mp (hε_forHit m l h (Ne.symm hmk)) (Or.inl hIn01) (hqEq ▸ Or.inr hB)
          · exact Set.disjoint_left.mp (setup.hD_avExtra l h) hIn01
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
                (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, Or.inr ⟨symCore (ε_sym m) q.1,
                  stage1_symCore_mem_coreUniv (hε_pos m) (hε_le m) (by linarith) (by linarith),
                  hMod.symm.trans hqEq⟩⟩))))))))
        · have hInCU : Φ_h ((st0.W_s0 l).core x) ∈ (pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox :=
            Set.image_mono (by cases side; exact symRibBoxA_tight_sub_coreUniv; exact symRibBoxB_tight_sub_coreUniv) hInRib
          have hInEnv_m : Φ_h ((st0.W_s0 l).core x) ∈ pre.closedEnvelope m :=
            hqEq ▸ symFam.framing_sub_env m ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
          rcases hInEnv_m with hM_m | ⟨z₂, hz₂, hz₂Eq⟩
          · exact Set.disjoint_left.mp (pre.M_par_avoid_foreign_model m k hmk) hM_m hInCU
          · obtain ⟨z₁, hz₁, hz₁Eq⟩ := hInCU
            have hz1_b4 : z₁ ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall ((swarmW09C_symCoreUnivBox_subset_ball2 hz₁).trans
                (by norm_num : (2 : ℝ) < 4))
            exact Set.disjoint_left.mp (pre.C_par_pw hmk)
              ((pre.C_par m).scaledEmbed_subset_imgBall (pre.hR_par m).le
                ⟨z₂, Metric.closedBall_subset_closedBall (by norm_num) hz₂, hz₂Eq⟩)
              ((pre.C_par k).scaledEmbed_subset_imgBall (pre.hR_par k).le ⟨z₁, hz1_b4, hz₁Eq⟩)
      · have hfix : Φ_h ((st0.W_s0 l).core x) = (st0.W_s0 l).core x := by
          have h1 := (hΦh_out _ hInS).2; rw [Φ_h.toHomeomorph.symm_apply_apply] at h1; exact h1.symm
        rw [hfix] at hqEq
        rcases hcase with hA | hB | ⟨hqB, hqA, hMod⟩
        · exact Set.disjoint_left.mp (hε_forHit m l h (Ne.symm hmk)) (Or.inr ⟨x, hx.le, rfl⟩) (hqEq ▸ Or.inl hA)
        · exact Set.disjoint_left.mp (hε_forHit m l h (Ne.symm hmk)) (Or.inr ⟨x, hx.le, rfl⟩) (hqEq ▸ Or.inr hB)
        · exact Set.disjoint_left.mp (setup.hD_avInt l h) ⟨x, hx.le, rfl⟩
            (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, Or.inr ⟨symCore (ε_sym m) q.1,
              stage1_symCore_mem_coreUniv (hε_pos m) (hε_le m) (by linarith) (by linarith),
              hMod.symm.trans hqEq⟩⟩))
  choose Φ_hit Supp_hit hSupp_cpt hSupp_tight hΦhit_out hAnn_hit hClear_all using hFinish_ex
  -- Tight-envelope clearance helpers:
  have hRibU : ∀ m, (pre.C_par m).scaledEmbed '' (symRibBoxB_tight ∪ symRibBoxA_tight) ⊆
      (pre.C_par m).scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) := fun m =>
    Set.image_mono (Set.union_subset symRibBoxB_tight_sub_univ symRibBoxA_tight_sub_univ)
  have hTE_obs : ∀ m, Disjoint (swarmW13_part2C_tightEnv pre m) (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    fun m => Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_obs m,
      (pre.ribBox_avoid_bodyObs m).mono (hRibU m) (fun _ h => Or.inl (Or.inl h))⟩
  have hTE_col : ∀ m l, Disjoint (swarmW13_part2C_tightEnv pre m)
      (Set.range (fb.B.S3.S.outerCollar l).collarMap) := fun m l =>
    Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_collar m l,
      (pre.ribBox_avoid_collar m l).mono_left (hRibU m)⟩
  have hTE_bp : ∀ m l, Disjoint (swarmW13_part2C_tightEnv pre m)
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) := fun m l =>
    Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_orig_body_punc m l,
      (pre.chart_ball2_avoid_orig_body_punc m l).mono_left
        ((hRibU m).trans (Set.image_mono Set.inter_subset_left))⟩
  have hTE_om : ∀ m l b, Disjoint (swarmW13_part2C_tightEnv pre m)
      (fb.B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    fun m l b => Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_outer_meridian m l b,
      (pre.ribBox_avoid_outer_meridian m l b).mono_left (hRibU m)⟩
  have hTE_wb : ∀ m l, Disjoint (swarmW13_part2C_tightEnv pre m)
      ((W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖}) := fun m l =>
    Set.disjoint_union_left.mpr ⟨pre.M_par_avoid_whitney_band m l,
      (pre.ribBox_avoid_whitney_band m l).mono_left (hRibU m)⟩
  have hTE_cW : ∀ m l, Disjoint (swarmW13_part2C_tightEnv pre m) (Set.range (W₀ l).core ∩ Corner4 l) :=
    fun m l => Set.disjoint_left.mpr fun y hy ⟨⟨x, hx⟩, hc4⟩ => by
      rcases hy with (hA | hB) | ⟨z, hz, rfl⟩
      · exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W m l false) ⟨hA, ⟨x, hx⟩⟩ hc4
      · exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W m l true) ⟨hB, ⟨x, hx⟩⟩ hc4
      · exact (pre.W_avoid_chart_rib_and_Mcollar m l x).1
          ⟨z, hz.elim (fun h => Or.inl (symRibBoxB_tight_sub_box h))
            (fun h => Or.inr (symRibBoxA_tight_sub_box h)), hx.symm⟩
  -- 5. Glue `{Φ_hit l h}` domain-locally on each `st0.W_s0 l`:
  have hPushDisc_ex : ∀ l : κ, ∃ W₁_l : CInfFramedDisc (fb.B.S3.S.b_W l),
      (∀ p : StandardHandle, (∀ h : Hits l, 2 * (D_hit l h).r_h ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖) →
        W₁_l.framing p = (st0.W_s0 l).framing p) ∧
      (∀ x : ClosedD2, W₁_l.core x = (st0.W_s0 l).core x ∨
        ∃ h : Hits l, W₁_l.core x ∈ swarmW13_part2C_tightEnv pre h.1.1) ∧
      Set.range W₁_l.framing ⊆ Set.range (W₀ l).framing ∪
        ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty},
          swarmW13_part2C_tightEnv pre k ∧
      (∀ k (x : ClosedD2) (u : SphereS2), (symFam.sph k).sphere.core u = W₁_l.core x →
        l = k ∧ x = pre.x_sym k ∧ u = symHitPole) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₁_l.extMap (handleToEuc4 p)) ∘ W₁_l.extMap) (handleToEuc4 p))) := by
    intro l
    let : Fintype (Hits l) := (setup.hHits_fin l).fintype
    let N : ℕ := Fintype.card (Hits l)
    let eH : Fin N ≃ Hits l := (Fintype.equivFin (Hits l)).symm
    let c : Fin N → Euc 2 := fun j => (eH j).1.2.2.1.1
    let rad : Fin N → ℝ := fun j => (D_hit l (eH j)).r_h
    have hrad_pos : ∀ j, 0 < rad j := fun j => (D_hit l (eH j)).r_h_pos
    have h2rad_lt_sep : ∀ j, 2 * rad j < setup.r_sep l (eH j) := fun j => by
      linarith [setup.hD_rh l (eH j), setup.hr_sep_pos l (eH j)]
    have h2rad_sub : ∀ j, Metric.ball (c j) (2 * rad j) ⊆ OpenD2 := fun j u hu => by
      rw [mem_ball_zero_iff]; rw [Metric.mem_ball, dist_eq_norm] at hu
      have htri : ‖u‖ ≤ ‖u - c j‖ + ‖c j‖ := by simpa using norm_add_le (u - c j) (c j)
      linarith [setup.hr_sep_band l (eH j), fb.B.S3.bandStart_lt_half l, h2rad_lt_sep j]
    have hpw2 : Pairwise fun i j : Fin N =>
        Disjoint (Metric.ball (c i) (2 * rad i)) (Metric.ball (c j) (2 * rad j)) := fun i j hij =>
      Set.disjoint_left.mpr fun u hui huj => by
        have h1 : dist (c i) u < 2 * rad i := by simpa [dist_comm] using Metric.mem_ball.mp hui
        have h2 : dist u (c j) < 2 * rad j := Metric.mem_ball.mp huj
        linarith [dist_triangle (c i) u (c j),
          setup.hr_sep_pw l (eH i) (eH j) (fun h => hij (eH.injective h)),
          h2rad_lt_sep i, h2rad_lt_sep j]
    obtain ⟨W_thin, lam, _, _, _, hlam_core, hWthin_ext, hWthin_core, hWthin_rng, hWthin_out, hWthin_bij⟩ :=
      swarmW13_thin_disc_in_balls (st0.W_s0 l) (st0.bij l) c (fun j => 2 * rad j)
        (fun j => (D_hit l (eH j)).s_thin) (fun j => by linarith [hrad_pos j]) h2rad_sub hpw2
        (fun j => (D_hit l (eH j)).s_thin_pos) (fun j => (D_hit l (eH j)).s_thin_le)
    have hAnn_thin : ∀ j (u v : Euc 2), rad j / 2 < ‖u - c j‖ → ‖u - c j‖ < rad j → ‖v‖ < 3 / 2 →
        W_thin.extMap (euc2ProdToEuc4 (u, v)) ∉ Supp_hit l (eH j) := fun j u v hlo hhi hv => by
      rw [hWthin_ext, show euc4FstCLM (euc2ProdToEuc4 (u, v)) = u by ext i; fin_cases i <;> rfl,
        show euc4SndCLM (euc2ProdToEuc4 (u, v)) = v by ext i; fin_cases i <;> rfl,
        hlam_core j u (by linarith)]
      exact hAnn_hit l (eH j) u v hlo hhi hv
    obtain ⟨W', _, hW'_fr_out, hW'_core_in, hW'_core_out, hW'_rng, hW'_bij⟩ :=
      swarmW13_piecewise_diffeo_disc W_thin hWthin_bij c rad hrad_pos
        (fun j => (Metric.ball_subset_ball (by linarith [hrad_pos j])).trans (h2rad_sub j))
        (fun i j hij => (hpw2 hij).mono (Metric.ball_subset_ball (by linarith [hrad_pos i]))
          (Metric.ball_subset_ball (by linarith [hrad_pos j])))
        (fun j => Supp_hit l (eH j)) (fun j => Φ_hit l (eH j))
        (fun j => (hSupp_cpt l (eH j)).isClosed)
        (fun j => (hTE_obs (eH j).1.1).mono_left (hSupp_tight l (eH j)))
        (fun j => hΦhit_out l (eH j)) hAnn_thin
    refine ⟨W', ?_, ?_, ?_, ?_, hW'_bij⟩
    · intro p hp
      rw [hW'_fr_out p (fun j => by linarith [hp (eH j), hrad_pos j]), hWthin_out p (fun j => hp (eH j))]
    · intro x
      by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex; rw [hW'_core_in j x hj, hWthin_core]
        by_cases hInS : Φ_hit l (eH j) ((st0.W_s0 l).core x) ∈ Supp_hit l (eH j)
        · exact Or.inr ⟨eH j, hSupp_tight l (eH j) hInS⟩
        · left; have h1 := (hΦhit_out l (eH j) _ hInS).2
          rw [(Φ_hit l (eH j)).toHomeomorph.symm_apply_apply] at h1; exact h1.symm
      · push Not at hex; left; rw [hW'_core_out x hex, hWthin_core]
    · refine (hW'_rng.trans (Set.union_subset_union_left _ (hWthin_rng.trans (st0.sub l)))).trans
        (Set.union_subset_union_right _ (Set.iUnion_subset fun j =>
          (hSupp_tight l (eH j)).trans (Set.subset_biUnion_of_mem (hHit_W0_env l (eH j)))))
    · intro k x u hHit
      by_cases hex : ∃ j : Fin N, ‖(x : Euc 2) - c j‖ < rad j
      · obtain ⟨j, hj⟩ := hex; rw [hW'_core_in j x hj, hWthin_core] at hHit
        exact absurd ⟨u, hHit⟩ (hClear_all l (eH j) x hj k)
      · push Not at hex; rw [hW'_core_out x hex, hWthin_core] at hHit
        have hxOut : ∀ h : Hits l, (D_hit l h).r_h ≤ ‖(x : Euc 2) - h.1.2.2.1.1‖ := fun h => by
          have := hex (eH.symm h); dsimp only [c, rad] at this; rwa [Equiv.apply_symm_apply] at this
        rcases swarmW13_part2C_symSphere_core_cases64 (hε_pos k) (pre.hηM_pos k) (hε_leη k)
            (symFam.sph k) u with hA | hB | ⟨hqB, hqA, hMod⟩
        · exact absurd (Or.inl hA) (Set.disjoint_left.mp (hε_outW k l) ⟨x, hxOut, hHit.symm⟩)
        · exact absurd (Or.inr hB) (Set.disjoint_left.mp (hε_outW k l) ⟨x, hxOut, hHit.symm⟩)
        · exact st0.x_sym_unique_model k l (hε_pos k) (hε_le k) x u (by linarith) (by linarith)
            (hHit.symm.trans hMod)
  choose W₁ hW₁_out hW₁_core_or hW₁_tight_sub hW₁_sym_clear hW₁_bij using hPushDisc_ex
  -- 6. Derive all remaining fields of `SwarmW13Part2CStage1Data`:
  have hW₁_rng_sub : ∀ l, Set.range (W₁ l).framing ⊆ Set.range (W₀ l).framing ∪
      ⋃ k ∈ {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty},
        pre.closedEnvelope k := fun l =>
    (hW₁_tight_sub l).trans (Set.union_subset_union_right _
      (Set.iUnion₂_mono fun k _ => swarmW13_part2C_tightEnv_sub_env pre k))
  have hW₁_band_eq : ∀ l p, bS l ≤ ‖(p.1 : Euc 2)‖ → (W₁ l).framing p = (W₀ l).framing p := fun l p hp =>
    (hW₁_out l p fun h => by
      have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖ + ‖h.1.2.2.1.1‖ := by
        simpa using norm_add_le ((p.1 : Euc 2) - h.1.2.2.1.1) h.1.2.2.1.1
      linarith [setup.hr_sep_band l h, setup.hD_rh l h, setup.hr_sep_pos l h]).trans
      (st0.band_eq l p hp)
  have hW₁_br : ∀ l, BandRadialScaled (W₀ l) (W₁ l) (bS l) := fun l => by
    obtain ⟨R_in, hRin_lt, hRin⟩ := st0.br l
    let FH : Finset (Hits l) :=
      (setup.hHits_fin l).toFinset.attach.image fun h => ⟨h.1, (setup.hHits_fin l).mem_toFinset.mp h.2⟩
    have hf := fold_max_lt FH 0 (bS l) (fun h => ‖h.1.2.2.1.1‖ + 2 * (D_hit l h).r_h)
      (lt_trans (setup.hx_q_pos l) (setup.hx_q_lt_band l))
      (fun h _ => by linarith [setup.hr_sep_band l h, setup.hD_rh l h, setup.hr_sep_pos l h])
    refine ⟨max R_in (FH.fold max 0 _), max_lt hRin_lt hf.1, fun p hp => ?_⟩
    rw [hW₁_out l p fun h => by
      have hm : h ∈ FH := Finset.mem_image.mpr
        ⟨⟨h.1, (setup.hHits_fin l).mem_toFinset.mpr h.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2) - h.1.2.2.1.1‖ + ‖h.1.2.2.1.1‖ := by
        simpa using norm_add_le ((p.1 : Euc 2) - h.1.2.2.1.1) h.1.2.2.1.1
      linarith [hf.2 h hm, le_max_right R_in (FH.fold max 0 (fun h => ‖h.1.2.2.1.1‖ + 2 * (D_hit l h).r_h))]]
    exact hRin p (lt_of_le_of_lt (le_max_left _ _) hp)
  have hW₁_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < bS l →
      (W₁ l).core x ∉ (W₀ l).framing '' {p : StandardHandle | bS l ≤ ‖(p.1 : Euc 2)‖} := fun l x hx hm =>
    (hW₁_core_or l x).elim (fun h0 => st0.band_avoid l x hx (h0 ▸ hm))
      (fun ⟨h, hT⟩ => Set.disjoint_left.mp (hTE_wb h.1.1 l) hT hm)
  have hW₁_own_corner_fwd : ∀ l (x : ClosedD2), (W₀ l).core x ∈ Corner4 l →
      (W₁ l).core x = (W₀ l).core x := fun l x hx4 => by
    have h1 := hW₁_out l (x, ⟨0, mem_closedBall_self zero_le_one⟩) fun h => by
      have hd := setup.hr_sep_corner l h x hx4; rw [dist_eq_norm, norm_sub_rev] at hd
      linarith [setup.hD_rh l h, setup.hr_sep_pos l h]
    exact h1.trans (st0.corner_fwd l x hx4)
  have hcp_b2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hW₁_ev_ball : ∀ l (x₀ : ClosedD2) (r₀ : ℝ), 0 < r₀ → ‖x₀.1‖ < bS l →
      (∀ h : Hits l, setup.r_sep l h + r₀ ≤ dist h.1.2.2.1.1 x₀.1) →
      (W₀ l).core x₀ ∈ Corner4 l →
      discCoreMap4D (W₁ l) =ᶠ[𝓝 x₀.1] discCoreMap4D (W₀ l) := fun l x₀ r₀ hr₀ hlt hsep hc4 => by
    have h1 : discCoreMap4D (W₁ l) =ᶠ[𝓝 x₀.1] discCoreMap4D (st0.W_s0 l) := by
      have hopen : IsOpen (Metric.ball x₀.1 r₀ ∩ OpenD2) := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hmem : x₀.1 ∈ Metric.ball x₀.1 r₀ ∩ OpenD2 := ⟨Metric.mem_ball_self hr₀,
        mem_ball_zero_iff.mpr (hlt.trans ((fb.B.S3.bandStart_lt_half l).trans (by norm_num)))⟩
      filter_upwards [hopen.mem_nhds hmem] with u ⟨huB, huO⟩
      let uD : ClosedD2 := ⟨u, Metric.ball_subset_closedBall huO⟩
      rw [discCoreMap4D_eq_core (W₁ l) uD, discCoreMap4D_eq_core (st0.W_s0 l) uD]
      exact hW₁_out l (uD, ⟨0, mem_closedBall_self zero_le_one⟩) fun h => by
        have htri := dist_triangle h.1.2.2.1.1 u x₀.1
        have hu' : dist u x₀.1 < r₀ := Metric.mem_ball.mp huB
        have hs := hsep h; simp only [dist_eq_norm] at htri hs hu'
        rw [norm_sub_rev h.1.2.2.1.1 u] at htri
        linarith [setup.hD_rh l h, setup.hr_sep_pos l h]
    exact h1.trans (st0.corner_ev l x₀ hlt.le hc4)
  have hW₁_sym_ev : ∀ k, discCoreMap4D (W₁ k) =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (W₀ k) := fun k =>
    hW₁_ev_ball k (pre.x_sym k) (setup.r_s k) (setup.hr_s_pos k) (pre.x_sym_lt_band k)
      (setup.hr_sep_s k) (pre.x_sym_hit k ▸ pre.C_par_ball2_sub_corner4 k ⟨_, hcp_b2, rfl⟩)
  exact ⟨{
    ε_sym, hε_pos, hε_le, hε_leη, symFam, hSymStab
    x_q := setup.x_q, hx_q_hit := setup.hx_q_hit, hx_q_pos := setup.hx_q_pos
    hx_q_lt_band := setup.hx_q_lt_band, hx_q_uniq := setup.hx_q_uniq
    W₁, hW₁_bij, hW₁_band_eq, hW₁_br, hW₁_band_self_avoid
    hW₁_self_central := fun l x y hxy hEq => by
      refine ⟨?_, ?_⟩
      · by_contra hge; push Not at hge
        have hx0 := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        by_cases hyb : bS l ≤ ‖(y : Euc 2)‖
        · have hy0 := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hyb
          linarith [(fb.W_self_band_clear l x y hxy (hx0.symm.trans (hEq.trans hy0))).1]
        · exact hW₁_band_self_avoid l y (lt_of_not_ge hyb)
            ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hx0.symm.trans hEq⟩
      · by_contra hge; push Not at hge
        have hy0 := hW₁_band_eq l (y, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        by_cases hxb : bS l ≤ ‖(x : Euc 2)‖
        · have hx0 := hW₁_band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
          linarith [(fb.W_self_band_clear l x y hxy (hx0.symm.trans (hEq.trans hy0))).2]
        · exact hW₁_band_self_avoid l x (lt_of_not_ge hxb)
            ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hy0.symm.trans hEq.symm⟩
    hW₁_rng_sub
    hW₁_small := fun l => (swarmW13_hasControlDiameter_starUnion3 (fb.W_small_fine l)
      fun k _ => pre.env_small k).mono (hW₁_rng_sub l)
    hW₁_lf := (swarmW13_locallyFinite_starUnion fb.B.S3.S.whitney_lf pre.env_lf hEnv_cpt).subset hW₁_rng_sub
    hW₁_outer_clear := fun k l hkl => Set.disjoint_left.mpr (by
      rintro _ ⟨x, hxb, rfl⟩ hm
      have hx0 : (W₁ k).core x = (W₀ k).core x :=
        hW₁_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxb
      rw [hx0] at hm
      rcases hW₁_tight_sub l hm with h0 | hU
      · exact Set.disjoint_left.mp (fb.W_outer_clear k l hkl) ⟨x, hxb, rfl⟩ h0
      · obtain ⟨m, _, hmT⟩ := Set.mem_iUnion₂.mp hU
        exact Set.disjoint_left.mp (hTE_wb m k) hmT ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hxb, rfl⟩)
    hW₁_central_collar := fun l x hx hm => (hW₁_core_or l x).elim
      (fun h0 => st0.central_collar l x hx (h0 ▸ hm))
      (fun ⟨h, hT⟩ => Set.disjoint_left.mp (hTE_col h.1.1 l) hT (Set.image_subset_range _ _ hm))
    hW₁_foreign_collar := fun l m hlm => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hm; exact (hW₁_core_or l x).elim
        (fun h0 => Set.disjoint_left.mp (st0.foreign_collar l m hlm) ⟨x, h0.symm⟩ hm)
        (fun ⟨h, hT⟩ => Set.disjoint_left.mp (hTE_col h.1.1 m) hT hm))
    hW₁_outer_meridian_disj := fun k l b => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hm; exact (hW₁_core_or l x).elim
        (fun h0 => Set.disjoint_left.mp (st0.outer_meridian_disj k l b) ⟨x, h0.symm⟩ hm)
        (fun ⟨h, hT⟩ => Set.disjoint_left.mp (hTE_om h.1.1 k b) hT hm))
    hW₁_own_corner_fwd
    hW₁_own_corner_bwd_W := fun l x hx => (hW₁_core_or l x).elim
      (fun h0 => h0.trans (st0.corner_bwd l x (h0 ▸ hx.2)))
      (fun ⟨h, hT⟩ => absurd hx (Set.disjoint_left.mp (hTE_cW h.1.1 l) hT))
    hW₁_foreign_corner_W := fun k l hkl => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hx; exact (hW₁_core_or l x).elim
        (fun h0 => Set.disjoint_left.mp (st0.foreign_corner k l hkl) ⟨x, h0.symm⟩ hx.2)
        (fun ⟨h, hT⟩ => Set.disjoint_left.mp (hTE_cW h.1.1 k) hT hx))
    hW₁_own_bodyPunc := fun l x hx => (hW₁_core_or l x).elim
      (fun h0 => h0.trans (st0.corner_bwd l x (hBP_sub_c4 l (h0 ▸ hx))))
      (fun ⟨h, hT⟩ => absurd hx (Set.disjoint_left.mp (hTE_bp h.1.1 l) hT))
    hW₁_foreign_bodyPunc := fun k l hkl => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hx; exact (hW₁_core_or l x).elim
        (fun h0 => Set.disjoint_left.mp (st0.foreign_corner k l hkl) ⟨x, h0.symm⟩ (hBP_sub_c4 k hx))
        (fun ⟨h, hT⟩ => Set.disjoint_left.mp (hTE_bp h.1.1 k) hT hx))
    hW₁_bodyDisc_eq := fun l x hx => hW₁_own_corner_fwd l x
      (Set.image_mono swarmW13_part2C_bodyModelDisc_compact_sub_cl4.2 hx)
    hW₁_q_ev := fun l => hW₁_ev_ball l (setup.x_q l) (setup.r_q l) (setup.hr_q_pos l)
      (setup.hx_q_lt_band l) (setup.hr_sep_q l)
      (by rw [setup.hx_q_hit l, fb.B.S3.pkg.q_eq l]
          exact ⟨_, Metric.closedBall_subset_closedBall (by norm_num) hcp_b2, rfl⟩)
    hW₁_sym_hit := fun k => (hW₁_own_corner_fwd k (pre.x_sym k)
      (pre.x_sym_hit k ▸ pre.C_par_ball2_sub_corner4 k ⟨_, hcp_b2, rfl⟩)).trans (pre.x_sym_hit k)
    hW₁_sym_tr := fun k hEq => by
      have hevW := hW₁_sym_ev k
      have hevS := swarmW13_sphereCoreAt_symHitPole_evEq (symFam.sph k)
      have htr0 := pre.x_sym_transverse k 0 (hevW.self_of_nhds.symm.trans (hEq.trans hevS.self_of_nhds))
      have he_eq : chartAt Euc4 (discCoreMap4D (W₁ k) (pre.x_sym k).1) =
          chartAt Euc4 (discCoreMap4D (W₀ k) (pre.x_sym k).1) := by rw [hevW.self_of_nhds]
      dsimp only at htr0 ⊢
      rw [he_eq, (hevW.fun_comp _).fderiv_eq, (hevS.fun_comp _).fderiv_eq]; exact htr0
    hW₁_sym_clear := fun k l x u => hW₁_sym_clear l k x u }⟩

end GuardedStage1

end Poincare4DModern.Core
