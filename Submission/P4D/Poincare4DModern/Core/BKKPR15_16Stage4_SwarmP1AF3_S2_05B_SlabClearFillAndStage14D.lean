import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_05A_ExtraFullOutwardCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub2 — Module 05B: Unconditional Native-Scale `Slab`-Cleared Fill & Stage-1 Exact-Dual Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_S2_05B_SlabClearFillAndStage14D`)

Unconditionally discharges the native-scale simultaneous filling + 5-face `Slab(k)` cup retraction
and Stage-1 exact-dual clearance at the exact radii of `SwarmP1AExtra_05A_CanonicalInv24D`
(`extra05_r1PreSlabRadius` → `extra05_r1SlabClearRadius`):

1. **`f3s2_selectedParSubcap_hit_lt_half`**: under `V6AttackFrontier2Extra Qv`, every off-diagonal
   intersection between selected parallel subcaps occurs strictly in `{‖u‖ < 1/2}`.
2. **`f3s2_extraFull_slabClear_nativeFill_uncond`**: unconditionally produces `ε` (`0 < ε i ≤ 1/4`)
   so that for every `F : SwarmSelectedParSubcapFamily Qv ε`, simultaneous `SwarmFilledPairing`s
   exist at `extra05_r1PreSlabRadius η_fill` AND retract continuously off all `exactNeckAndSlab`
   into a closed locally-finite union `Z_fill_slab` disjoint from `extra05_bodyAndNeckSlabObs Qv`
   at `extra05_r1SlabClearRadius η_fill`!
3. **`f3s2_extraFull_stage1_exactDualClear`**: certifies that every `outCaps.clean.carrierUnion`-clear
   Stage-1 handoff `S1` automatically clears `SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.clean.capB k)`
   on all Stage-1 tori, retained bases, and `.localFill` open balls.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section NativeSlabClearFillAndStage1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private def f3s2_puncDiskMap (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, mem_closedBall_zero_iff.mpr
    (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2)⟩

private lemma f3s2_capIndex_eq_bool
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    j = if j.isRight then extra05_capBIdx Qv k else extra05_capAIdx Qv k := by
  rcases j with i | i <;> simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega

private lemma f3s2_parSubCap_core_eq_framing
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε) (a : F.Idx) (u : ClosedD2) :
    let off_a : ClosedD2 := ⟨swarmCapOffset (F.offset a),
      mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le a])⟩
    (F.cap a).disc.core u =
      (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing (f3s2_puncDiskMap u, off_a) := by
  intro off_a
  change (F.cap a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [← (F.cap a).disc.extMap_eq, ← (Qv.capSmooth (F.label a).1 (F.label a).2).disc.extMap_eq]
  exact (Qv.capSmooth (F.label a).1 (F.label a).2).swarm_parallel_coreMap_eq_v5
    (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a) u.1

/-- Under `V6AttackFrontier2Extra Qv`, every off-diagonal intersection between parallel subcaps
in `F : SwarmSelectedParSubcapFamily Qv ε` occurs strictly inside `{‖u‖ < 1/2}`. -/
lemma f3s2_selectedParSubcap_hit_lt_half
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    {a b : F.Idx} {x y : ClosedD2}
    (hne : (F.label a, x, F.offset a) ≠ (F.label b, y, F.offset b))
    (hEq : (F.cap a).disc.core x = (F.cap b).disc.core y) :
    ‖(x : Euc 2)‖ < 1 / 2 := by
  by_contra hnot
  have hx_ge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := not_lt.mp hnot
  let off_a : ClosedD2 := ⟨swarmCapOffset (F.offset a),
    mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le a])⟩
  let off_b : ClosedD2 := ⟨swarmCapOffset (F.offset b),
    mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le b])⟩
  let p_a : StandardHandle := (f3s2_puncDiskMap x, off_a)
  let p_b : StandardHandle := (f3s2_puncDiskMap y, off_b)
  have hpa_ge : (1 / 2 : ℝ) ≤ ‖(p_a.1 : Euc 2)‖ := by
    change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv x.1‖
    rw [norm_swarmPuncDiskDiffeo2D]; exact hx_ge
  have hfr_eq : (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing p_a =
      (Qv.capSmooth (F.label b).1 (F.label b).2).disc.framing p_b := by
    rw [← f3s2_parSubCap_core_eq_framing F a x, ← f3s2_parSubCap_core_eq_framing F b y, hEq]
  have hmodel (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k))
      (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (Qv.capSmooth k j).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed
          ((if j.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
            else swarmModelMeridianA.framing) p) := by
    rw [f3s2_capIndex_eq_bool Qv k j]
    cases hb : j.isRight
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hEx.capA_matches_model_collar k p hp
    · simp only [↓reduceIte]
      exact (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k _)) p).trans
        (Qv.capB_matches_model_collar k p hp)
  have hma := hmodel (F.label a).1 (F.label a).2 p_a hpa_ge
  have hjb := f3s2_capIndex_eq_bool Qv (F.label b).1 (F.label b).2
  have hpb_mem : (Qv.capSmooth (F.label b).1
      (if (F.label b).2.isRight then extra05_capBIdx Qv (F.label b).1 else extra05_capAIdx Qv (F.label b).1)).disc.framing p_b ∈
      (Qv.Q.cornerChart (F.label a).1).chart.scaledEmbed ''
        ((if (F.label a).2.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
          else swarmModelMeridianA.framing) ''
          {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) :=
    ⟨_, ⟨p_a, hpa_ge, rfl⟩,
      hma.symm.trans (hfr_eq.trans (congrArg (fun j => (Qv.capSmooth (F.label b).1 j).disc.framing p_b) hjb))⟩
  by_cases hcond : ((F.label b).1, (F.label b).2.isRight) ≠ ((F.label a).1, (F.label a).2.isRight) ∨
      ‖(p_b.1 : Euc 2)‖ < 1 / 2
  · exact hEx.cap_outer_meridian_disj (F.label b).1 (F.label a).1
      (F.label b).2.isRight (F.label a).2.isRight p_b hcond hpb_mem
  · push Not at hcond
    obtain ⟨hkb_eq, hpb_ge⟩ := hcond
    have hk_eq : (F.label b).1 = (F.label a).1 := congrArg Prod.fst hkb_eq
    have hb_eq : (F.label b).2.isRight = (F.label a).2.isRight := congrArg Prod.snd hkb_eq
    have hlab_eq : F.label a = F.label b := by
      have hgen : ∀ (la lb : SwarmV5.SwarmV4CapLabel Qv),
          lb.1 = la.1 → lb.2.isRight = la.2.isRight → la = lb := by
        rintro ⟨ka, ja⟩ ⟨kb, jb⟩ h1 h2
        dsimp only at h1 h2; subst h1
        refine Sigma.ext rfl (heq_of_eq ?_)
        rw [f3s2_capIndex_eq_bool Qv kb ja, f3s2_capIndex_eq_bool Qv kb jb, h2]
      exact hgen (F.label a) (F.label b) hk_eq hb_eq
    have hfr_same : (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing p_a =
        (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing p_b := by
      rw [← hlab_eq] at hfr_eq; exact hfr_eq
    have hmb := hmodel (F.label a).1 (F.label a).2 p_b hpb_ge
    rw [hma, hmb] at hfr_same
    have hInj4 := (Qv.Q.cornerChart (F.label a).1).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart (F.label a).1).scale_four.le
    have hball (p : StandardHandle) :
        (if (F.label a).2.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
          else swarmModelMeridianA.framing) p ∈ Metric.closedBall (0 : Euc4) 4 := by
      cases (F.label a).2.isRight
      · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩))
      · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
    have hmod_eq := hInj4 (hball p_a) (hball p_b) hfr_same
    have hp_eq : p_a = p_b := by
      cases hb_val : (F.label a).2.isRight <;> rw [hb_val] at hmod_eq
      · exact swarmMeridianA_handle_injective hmod_eq
      · exact swarmMeridianB_handle_injective hmod_eq
    have hxy : x = y := Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective
      (congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hp_eq))
    have hoff : F.offset a = F.offset b :=
      swarmCapOffset_injective (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hp_eq)
    exact hne (Prod.ext hlab_eq (Prod.ext hxy hoff))

private lemma f3s2_selectedParSubcap_inner_disj_slab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a : F.Idx) (k : Qv.Q.S.κ) :
    Disjoint ((F.cap a).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (v6attack_capBOuterSlab Qv k) := by
  rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  let off_a : ClosedD2 := ⟨swarmCapOffset (F.offset a),
    mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le a])⟩
  let p_a : StandardHandle := (f3s2_puncDiskMap u, off_a)
  have hpa_lt : ‖(p_a.1 : Euc 2)‖ < 1 / 2 := by
    change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2
    rw [norm_swarmPuncDiskDiffeo2D]; exact hu
  rw [f3s2_parSubCap_core_eq_framing F a u] at hEq
  have hja := f3s2_capIndex_eq_bool Qv (F.label a).1 (F.label a).2
  refine hEx.cap_outer_meridian_disj (F.label a).1 k (F.label a).2.isRight true p_a (Or.inr hpa_lt) ?_
  exact ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩,
    hEq.trans (congrArg (fun j => (Qv.capSmooth (F.label a).1 j).disc.framing p_a) hja)⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma f3s2_whitneySegLoop_inner_disj_slab
    {f g : C(ClosedD2, M)} {Z : Set M}
    {x₁ x₂ y₁ y₂ : ClosedD2} (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂)
    (hx₁ : ‖(x₁ : Euc 2)‖ < 1 / 2) (hx₂ : ‖(x₂ : Euc 2)‖ < 1 / 2)
    (hy₁ : ‖(y₁ : Euc 2)‖ < 1 / 2) (hy₂ : ‖(y₂ : Euc 2)‖ < 1 / 2)
    (hf : Disjoint (f '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z)
    (hg : Disjoint (g '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) Z) :
    Disjoint (Set.range (whitneySegLoop f g x₁ x₂ y₁ y₂ h₁ h₂)) Z := by
  have hseg (u v : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) (hv : ‖(v : Euc 2)‖ < 1 / 2)
      (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖(closedD2Seg u v t ht0 ht1 : Euc 2)‖ < 1 / 2 := by
    change ‖(1 - t) • (u : Euc 2) + t • (v : Euc 2)‖ < 1 / 2
    calc ‖(1 - t) • (u : Euc 2) + t • (v : Euc 2)‖
        ≤ ‖(1 - t) • (u : Euc 2)‖ + ‖t • (v : Euc 2)‖ := norm_add_le _ _
      _ = (1 - t) * ‖(u : Euc 2)‖ + t * ‖(v : Euc 2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < (1 - t) * (1 / 2) + t * (1 / 2) := by
          by_cases h0 : t = 0
          · subst h0; linarith
          · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
            nlinarith
      _ = 1 / 2 := by ring
  rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hzZ
  unfold whitneySegLoop at hzZ
  dsimp only [ContinuousMap.coe_mk] at hzZ
  split_ifs at hzZ with h0
  · exact Set.disjoint_left.mp hf ⟨_, hseg x₁ x₂ hx₁ hx₂ _ _ _, rfl⟩ hzZ
  · exact Set.disjoint_left.mp hg ⟨_, hseg y₁ y₂ hy₁ hy₂ _ _ _, rfl⟩ hzZ

/-- **UNCONDITIONAL Native-Scale `Slab`-Cleared Simultaneous Fill (`f3s2_extraFull_slabClear_nativeFill_uncond`)**:
At native `stage4TwoRoundEta_v4 η_fill`, produces an offset threshold `ε` (`0 < ε i ≤ 1/4`) so that
for EVERY `F : SwarmSelectedParSubcapFamily Qv ε`, simultaneous `SwarmFilledPairing`s exist at
`extra05_r1PreSlabRadius η_fill` and retract into a closed locally-finite union `Z_fill_slab`
disjoint from `extra05_bodyAndNeckSlabObs Qv` at `extra05_r1SlabClearRadius η_fill`! -/
theorem f3s2_extraFull_slabClear_nativeFill_uncond
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
        ∃ (pair : ∀ a b : F.Idx,
            SwarmV5.SwarmFilledPairing r (extra05_r1PreSlabRadius η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
          (Z_fill_slab : Set M),
          IsClosed Z_fill_slab ∧
          Disjoint Z_fill_slab (extra05_bodyAndNeckSlabObs Qv) ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D' : C(ClosedD2, M),
              (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D' ⊆ Z_fill_slab ∧
              HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range D')) := by
  classical
  have hEx := hFull.toV6AttackExtra
  obtain ⟨ε, hε, hThresh⟩ :=
    SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled Qv (extra05_r1PreSlabRadius η_fill)
      (extra05_twoRoundEta_le_chain3_r1PreSlab η_fill)
  refine ⟨ε, hε, fun F => ?_⟩
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  let pair (a b : F.Idx) := Classical.choice
    (hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b))
  have hSlab_disj_bodyObs (k : Qv.Q.S.κ) :
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening)
        Qv.Q.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩, hxNotBody⟩ hxObs
    have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
        Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)) :=
      ⟨p, Qv.capB_matches_model_collar k p hp_half⟩
    rcases hxObs with (hK | hCol) | hBP
    · rcases hmem with ⟨q, hq⟩; rw [← Qv.capSmooth_eq k (extra05_capBIdx Qv k)] at hq
      exact Set.disjoint_left.mp (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.disjoint_K ⟨q, hq⟩ hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
        (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩))
        (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
      · by_cases hkm : k = m
        · subst hkm; exact hxNotBody hB
        · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm (extra05_capBIdx Qv k)) hmem hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m (extra05_capBIdx Qv k)) hmem hP
  have hRetract (a b : F.Idx) (p : S_ab a b) :
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        (∀ m, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        Disjoint (Set.range D') Qv.Q.bodyObstacle_v4 ∧
        HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range D') := by
    obtain ⟨D, hD_bdry, hD_obs, hD_sm⟩ := (pair a b).fill p
    have hx₁ : ‖(p.1.1 : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hEx F p.2.1 p.2.2
    have hy₁ : ‖(p.1.2 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm p.2.1) p.2.2.symm
    have hx₂ : ‖(((pair a b).inv p).1.1 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F ((pair a b).inv p).2.1 ((pair a b).inv p).2.2
    have hy₂ : ‖(((pair a b).inv p).1.2 : Euc 2)‖ < 1 / 2 :=
      f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm ((pair a b).inv p).2.1) ((pair a b).inv p).2.2.symm
    have hD_bdry_slab (k : Qv.Q.S.κ) :
        Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k) := by
      have heq : (D ∘ boundaryS1ToD2 : BoundaryS1 → M) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) := funext hD_bdry
      rw [heq]
      exact f3s2_whitneySegLoop_inner_disj_slab
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) hx₁ hx₂ hy₁ hy₂
        (f3s2_selectedParSubcap_inner_disj_slab hEx F a k)
        (f3s2_selectedParSubcap_inner_disj_slab hEx F b k)
    obtain ⟨D', hbd, hclr, hobs, hsm⟩ :=
      v6attack_disc_clear_all_neckAndSlabs Qv hLift hEx Qv.swarm_bodyObstacle_v4_closed Subset.rfl
        hSlab_disj_bodyObs (fun _ => le_rfl) (extra05_pieceTwoRound_le_chain3_r1SlabClear η_fill)
        D hD_obs hD_bdry_slab hD_sm
    exact ⟨D', fun z => (hbd z).trans (hD_bdry z), hclr, hobs, hsm⟩
  choose D'_ab hD'_bdry hD'_ns hD'_obs hD'_sm using hRetract
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U'_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D'_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD'_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D'_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D'_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD'_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [closedD2Seg, h1]
    rw [heq]; exact hCap_sub_car a ⟨p.1.1, rfl⟩
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier.elim_nhds_subcover U
        (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    exact mem_biUnion ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩ rfl
  let U'_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U'_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U'_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D'_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U'_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (extra05_r1SlabClearRadius η_fill) R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD'_meets_car a.1 b.1 p
    have hd := (hD'_sm a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨pair, ⋃ k : Qv.Q.S.κ, U'_k k, hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    Disjoint.union_right
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD'_obs a.1 b.1 p)
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p =>
          disjoint_iUnion_right.mpr fun m => hD'_ns a.1 b.1 p m),
    fun a b p => ⟨D'_ab a b p, hD'_bdry a b p, ?_, hD'_sm a b p⟩⟩
  have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
  exact (subset_iUnion (fun p' : S_ab a b => Set.range (D'_ab a b p')) p).trans
    ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U'_pair (a, b'.1)) ⟨b, hne⟩).trans
      ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
          ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U'_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
        (subset_iUnion U'_k (F.label a).1)))

/-- **Unconditional Stage-1 Exact-Dual Clearance (`f3s2_extraFull_stage1_exactDualClear`)**:
Every `outCaps.clean.carrierUnion`-clear Stage-1 handoff `S1` automatically clears
`SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.clean.capB k)` on all Stage-1 tori, retained bases,
and `.localFill` open balls! -/
theorem f3s2_extraFull_stage1_exactDualClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2ExtraFullOutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1 : F3S2Stage1ClearHyp outCaps.clean ε S1) :
    (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.clean.capB k))) ∧
    (∀ k l, Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (outCaps.clean.capB k).disc.core)) ∧
    (∀ k l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv k (outCaps.clean.capB k))) := by
  have hCoreSub (k : Qv.Q.S.κ) :
      Set.range (outCaps.clean.capB k).disc.core ⊆ outCaps.clean.carrierUnion :=
    (outCaps.clean.capB k).disc.range_core_subset.trans
      (subset_union_right.trans (Set.subset_iUnion (fun m =>
        Set.range (outCaps.clean.capA m).disc.framing ∪ Set.range (outCaps.clean.capB m).disc.framing) k))
  have hInnerSub (k : Qv.Q.S.κ) :
      (outCaps.clean.capB k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
        outCaps.clean.carrierUnion :=
    (Set.image_subset_range _ _).trans (hCoreSub k)
  refine ⟨fun k l j => ?_, fun k l => (hS1.retained_disj_outCaps l).mono_right (hCoreSub k),
    fun k l j hnot => ?_⟩
  · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (outCaps.clean.capB k)
      (outCaps.clean.capB_outer_eq k)]
    refine Disjoint.union_right (hS1.tor_exact_clear k l j) ?_
    have hEx := hS1.extra_clear l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right ((hInnerSub k).trans (subset_union_left.trans subset_union_left))
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hEx; obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
      refine Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right ((hInnerSub k).trans (subset_union_left.trans subset_union_left))) ?_)
      by_cases hkm : k = m
      · subst hkm
        refine (outCaps.clean.capB_open_disj_own_par k sgn hα hρ0 hρ).symm.mono_right ?_
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (by have hu' : ‖(u : Euc 2)‖ < 1 / 2 := hu; linarith), rfl⟩
      · exact (Disjoint.union_right (outCaps.clean.capB_disj_foreign_body k m hkm)
          (outCaps.clean.capB_disj_punc k m)).symm.mono
          (SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).subset_body_union_puncture
          ((Set.image_subset_range _ _).trans (outCaps.clean.capB k).disc.range_core_subset)
  · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (outCaps.clean.capB k)
      (outCaps.clean.capB_outer_eq k)]
    have hEx := hS1.extra_clear l j
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hEx
      have hball : (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) :=
        Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
      exact Disjoint.union_right
        (hEx.1.mono hball ((Set.subset_iUnion (fun m =>
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans (subset_union_right.trans subset_union_left)))
        (hEx.1.mono hball ((hInnerSub k).trans (subset_union_left.trans subset_union_left)))

end NativeSlabClearFillAndStage1

#print axioms f3s2_extraFull_slabClear_nativeFill_uncond
#print axioms f3s2_extraFull_stage1_exactDualClear

end Poincare4DModern.Core
