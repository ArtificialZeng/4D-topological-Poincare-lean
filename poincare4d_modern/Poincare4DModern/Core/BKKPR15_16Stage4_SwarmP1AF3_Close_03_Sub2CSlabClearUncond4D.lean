import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Close_02_Sub2ABUncond4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2_02_Stage1AndCapBExactClear4D

/-!
# Frontier #3 (`3 → 2`) Direct `Sub2 + Sub3` Joint Witness Closer — Module 03:
Unconditional Discharge of `Sub2C` (Simultaneous 5-Face `Slab(k)` Cup Retraction)
(`BKKPR15_16Stage4_SwarmP1AF3_Close_03_Sub2CSlabClearUncond4D`)

Discharges the 3rd of 4 2nd-level sublemmas from Module `01` UNCONDITIONALLY (with ZERO smoothness
or Lipschitz regularity assumptions on continuous filling discs `D : C(ClosedD2, M)`):
1. **`swarmP1AF3Close_sub2C_slabCupRetraction_uncond : P1AF3CloseSub2C_SlabCupRetraction`** —
   proves that under `V6AttackFrontier2Extra Qv` alone, every off-diagonal intersection between
   parallel subcaps `(F.cap a, F.cap b)` is strictly central (`‖x‖ < 1/2 ∧ ‖y‖ < 1/2`), so every
   `whitneySegLoop` boundary avoids every 3D `v6attack_capBOuterSlab Qv k`; then invokes the
   compiled 5-face cup retraction `v6attack_disc_clear_all_slabs_bodyObs` simultaneously across all
   pairs `(a, b, p)` and proves closedness of the locally-finite retracted union `Z_fill'` at
   `swarmP1AF3CloseSlabClearFillRadius η_fill` (`= chainControlRadius topCap 3`)!
2. **`swarmP1AF3Close_hP1A_v3_of_sub2D`** — reduces ALL of untouched frozen
   **`Poincare4DModern.Core.hP1A_v3`** strictly to the **SINGLE** remaining 2nd-level sublemma
   `P1AF3CloseSub2D_WideShellPushedBranches` (with Frontier #2 `Extra`, Stage-4 `Sub1`/`Sub3`/
   `Sub4`/`Sub5`/`Sub6`, AND `Sub2A`/`Sub2B`/`Sub2C` ALL unconditionally closed!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub2CSlabCupRetractionUncond

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private def f3close03_puncDiskMap (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv u.1, mem_closedBall_zero_iff.mpr
    (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp u.2)⟩

private lemma f3close03_puncDiskMap_norm (u : ClosedD2) :
    ‖(f3close03_puncDiskMap u : Euc 2)‖ = ‖(u : Euc 2)‖ :=
  norm_swarmPuncDiskDiffeo2D u.1

private lemma f3close03_puncDiskMap_inj : Function.Injective f3close03_puncDiskMap := fun _ _ h =>
  Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective (congrArg Subtype.val h))

private lemma f3close03_capIndex_eq_bool
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    j = if j.isRight then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
        else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm) := by
  rcases j with i | i <;> simp only [Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte]
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega
  · congr 1; apply Fin.ext; have hi : i.val < 1 := Qv.Q.genus_one k ▸ i.2; simp only [Fin.val_cast, Fin.val_zero]; omega

private lemma f3close03_parSubCap_core_eq_framing
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε) (a : F.Idx) (u : ClosedD2) :
    let off_a : ClosedD2 := ⟨swarmCapOffset (F.offset a),
      mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le a])⟩
    (F.cap a).disc.core u =
      (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing (f3close03_puncDiskMap u, off_a) := by
  intro off_a
  change (F.cap a).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
  rw [← (F.cap a).disc.extMap_eq, ← (Qv.capSmooth (F.label a).1 (F.label a).2).disc.extMap_eq]
  exact (Qv.capSmooth (F.label a).1 (F.label a).2).swarm_parallel_coreMap_eq_v5
    (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a) u.1

private lemma f3close03_pair_pt_fst_lt_half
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
  let p_a : StandardHandle := (f3close03_puncDiskMap x, off_a)
  let p_b : StandardHandle := (f3close03_puncDiskMap y, off_b)
  have hpa_ge : (1 / 2 : ℝ) ≤ ‖(p_a.1 : Euc 2)‖ := by
    change (1 / 2 : ℝ) ≤ ‖(f3close03_puncDiskMap x : Euc 2)‖
    rw [f3close03_puncDiskMap_norm]; exact hx_ge
  have hfr_eq : (Qv.capSmooth (F.label a).1 (F.label a).2).disc.framing p_a =
      (Qv.capSmooth (F.label b).1 (F.label b).2).disc.framing p_b := by
    rw [← f3close03_parSubCap_core_eq_framing F a x, ← f3close03_parSubCap_core_eq_framing F b y, hEq]
  let k_a := (F.label a).1; let b_a := (F.label a).2.isRight
  let k_b := (F.label b).1; let b_b := (F.label b).2.isRight
  have hjb := f3close03_capIndex_eq_bool Qv k_b (F.label b).2
  have hmodel (k : Qv.Q.S.κ) (j : PreparedCapIndex (Qv.Q.transverseSurface k))
      (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (Qv.capSmooth k j).disc.framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed
          ((if j.isRight then (swarmModelMeridianB.framing : StandardHandle → Euc4)
            else swarmModelMeridianA.framing) p) := by
    rw [f3close03_capIndex_eq_bool Qv k j]
    cases hb : j.isRight
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hEx.capA_matches_model_collar k p hp
    · simp only [↓reduceIte]
      exact (congrFun (congrArg DFunLike.coe (Qv.capSmooth_eq k _)) p).trans
        (Qv.capB_matches_model_collar k p hp)
  have hma := hmodel k_a (F.label a).2 p_a hpa_ge
  have hpb_mem : (Qv.capSmooth k_b (if b_b then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k_b).symm)
      else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k_b).symm))).disc.framing p_b ∈
      (Qv.Q.cornerChart k_a).chart.scaledEmbed ''
        ((if b_a then (swarmModelMeridianB.framing : StandardHandle → Euc4)
          else swarmModelMeridianA.framing) ''
          {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) :=
    ⟨_, ⟨p_a, hpa_ge, rfl⟩,
      hma.symm.trans (hfr_eq.trans (congrArg (fun j => (Qv.capSmooth k_b j).disc.framing p_b) hjb))⟩
  by_cases hcond : (k_b, b_b) ≠ (k_a, b_a) ∨ ‖(p_b.1 : Euc 2)‖ < 1 / 2
  · exact hEx.cap_outer_meridian_disj k_b k_a b_b b_a p_b hcond hpb_mem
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
        rw [f3close03_capIndex_eq_bool Qv kb ja, f3close03_capIndex_eq_bool Qv kb jb, h2]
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
    have hxy : x = y := f3close03_puncDiskMap_inj (congrArg Prod.fst hp_eq)
    have hoff : F.offset a = F.offset b :=
      swarmCapOffset_injective (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hp_eq)
    exact hne (Prod.ext hlab_eq (Prod.ext hxy hoff))

private lemma f3close03_parSubCap_inner_disj_slab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} (hEx : V6AttackFrontier2Extra Qv)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
    (a : F.Idx) (k : Qv.Q.S.κ) :
    Disjoint ((F.cap a).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (v6attack_capBOuterSlab Qv k) := by
  rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
  let off_a : ClosedD2 := ⟨swarmCapOffset (F.offset a),
    mem_closedBall_zero_iff.mpr (by rw [swarmCapOffset_norm]; linarith [F.offset_le a])⟩
  let p_a : StandardHandle := (f3close03_puncDiskMap u, off_a)
  have hpa_lt : ‖(p_a.1 : Euc 2)‖ < 1 / 2 := by
    change ‖(f3close03_puncDiskMap u : Euc 2)‖ < 1 / 2
    rw [f3close03_puncDiskMap_norm]; exact hu
  rw [f3close03_parSubCap_core_eq_framing F a u] at hEq
  have hja := f3close03_capIndex_eq_bool Qv (F.label a).1 (F.label a).2
  refine hEx.cap_outer_meridian_disj (F.label a).1 k (F.label a).2.isRight true p_a (Or.inr hpa_lt) ?_
  exact ⟨swarmModelMeridianB.framing q, ⟨q, hq.1, rfl⟩,
    hEq.trans (congrArg (fun j => (Qv.capSmooth (F.label a).1 j).disc.framing p_a) hja)⟩

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA `2C` (`swarmP1AF3Close_sub2C_slabCupRetraction_uncond`)**:
Simultaneous 5-face cup retraction of ALL continuous filling discs in `(F, pair)` off
`⋃ k, v6attack_capBOuterSlab Qv k` into a closed locally-finite union `Z_fill'` at
`swarmP1AF3CloseSlabClearFillRadius η_fill` (`= chainControlRadius topCap 3`)! -/
theorem swarmP1AF3Close_sub2C_slabCupRetraction_uncond : P1AF3CloseSub2C_SlabCupRetraction := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx ε F pair
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  have hη_ch (t : HalfLine) :
      stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (swarmP1AF3CloseSlabClearFillRadius η_fill) 3 (by omega) t := by
    have h1 : stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t := by
      rw [stage4PieceRadius_eq_div_A3]
      exact (div_le_self ((stage4GropeTargetRadius_A3 _).pos t).le (by norm_num)).trans
        (stage4TargetRadius_lt_etaFill_A3 _ t).le
    exact h1.trans ((swarmP1AF3Close_scale_twoRoundEta_le_chain3_preSlab η_fill t).trans
      (chainControlRadius_le_self _ (by omega) t))
  have hRetract (a b : F.Idx) (p : S_ab a b) :
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        (∀ k, Disjoint (Set.range D') (v6attack_capBOuterSlab Qv k)) ∧
        Disjoint (Set.range D') Qv.Q.bodyObstacle_v4 ∧
        HasControlDiameter r (swarmP1AF3CloseSlabClearFillRadius η_fill) (Set.range D') := by
    obtain ⟨D, hD_bdry, hD_obs, hD_sm⟩ := (pair a b).fill p
    have hx₁ : ‖(p.1.1 : Euc 2)‖ < 1 / 2 := f3close03_pair_pt_fst_lt_half hEx F p.2.1 p.2.2
    have hy₁ : ‖(p.1.2 : Euc 2)‖ < 1 / 2 :=
      f3close03_pair_pt_fst_lt_half hEx F (Ne.symm p.2.1) p.2.2.symm
    have hx₂ : ‖(((pair a b).inv p).1.1 : Euc 2)‖ < 1 / 2 :=
      f3close03_pair_pt_fst_lt_half hEx F ((pair a b).inv p).2.1 ((pair a b).inv p).2.2
    have hy₂ : ‖(((pair a b).inv p).1.2 : Euc 2)‖ < 1 / 2 :=
      f3close03_pair_pt_fst_lt_half hEx F (Ne.symm ((pair a b).inv p).2.1) ((pair a b).inv p).2.2.symm
    have hD_bdry_slab (k : Qv.Q.S.κ) :
        Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
          (v6attack_capBOuterSlab Qv k) := by
      have heq : (fun z : BoundaryS1 => D (boundaryS1ToD2 z)) =
          whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) := funext hD_bdry
      rw [heq]
      exact swarmP1AF3R2_whitneySegLoop_inner_disj_capBOuterSlab Qv k
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) hx₁ hx₂ hy₁ hy₂
        (f3close03_parSubCap_inner_disj_slab hEx F a k)
        (f3close03_parSubCap_inner_disj_slab hEx F b k)
    obtain ⟨D', hbd, hclr, hobs, _, hsm⟩ :=
      v6attack_disc_clear_all_slabs_bodyObs (hLift := hLift) hEx (fun _ => le_rfl) hη_ch
        D hD_obs hD_sm hD_bdry_slab
    exact ⟨D', fun z => (hbd z).trans (hD_bdry z), hclr, hobs, hsm⟩
  choose D'_ab hD'_bdry hD'_slab hD'_obs hD'_sm using hRetract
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
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (swarmP1AF3CloseSlabClearFillRadius η_fill) R
    refine ⟨R + C, fun k x hx hxr => ?_⟩
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD'_meets_car a.1 b.1 p
    have hd := (hD'_sm a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  refine ⟨⋃ k : Qv.Q.S.κ, U'_k k, hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed,
    Disjoint.union_right
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p => hD'_obs a.1 b.1 p)
      (disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b => disjoint_iUnion_left.mpr fun p =>
          disjoint_iUnion_right.mpr fun m => hD'_slab a.1 b.1 p m),
    fun a b p => ⟨D'_ab a b p, hD'_bdry a b p, ?_, hD'_sm a b p⟩⟩
  have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
  exact (subset_iUnion (fun p' : S_ab a b => Set.range (D'_ab a b p')) p).trans
    ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U'_pair (a, b'.1)) ⟨b, hne⟩).trans
      ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
          ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U'_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
        (subset_iUnion U'_k (F.label a).1)))

/-- **FLAGSHIP SINGLE-SUBLEMMA REDUCTION TO UNTOUCHED FROZEN `Poincare4DModern.Core.hP1A_v3`**:
Closes Frontier #2 (`Extra`), Stage-4 `Sub1`/`Sub3`/`Sub4`/`Sub5`/`Sub6`, AND 2nd-level
`Sub2A` (clean outward A/B caps) + `Sub2B` (native-scale fill) + `Sub2C` (5-face `Slab(k)` cup
retraction) **UNCONDITIONALLY**, reducing ALL of untouched frozen **`Poincare4DModern.Core.hP1A_v3`**
strictly to the SINGLE remaining 2nd-level geometric sublemma `P1AF3CloseSub2D_WideShellPushedBranches`! -/
theorem swarmP1AF3Close_hP1A_v3_of_sub2D
    (h2D : P1AF3CloseSub2D_WideShellPushedBranches) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3Close_hP1A_v3_of_sub2C_sub2D
    swarmP1AF3Close_sub2C_slabCupRetraction_uncond
    h2D

end Sub2CSlabCupRetractionUncond

#print axioms swarmP1AF3Close_sub2C_slabCupRetraction_uncond
#print axioms swarmP1AF3Close_hP1A_v3_of_sub2D
end Poincare4DModern.Core
