import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusDirectV4_Stage1Helpers

/-!
# Frontier #3 Direct V4 — Unconditional Global Stage-1 Ambient Neck Insertion
(`BKKPR15_16Stage4_SwarmTorusDirectV4_Stage1Assembly`)

Constructs **`S1 : SwarmTorusStage1NeckHandoff Qv hLift` 100% UNCONDITIONALLY** for **EVERY**
`Qv : P1APreparedStage3Output_v4 η P` and **EVERY** `hLift : SwarmCliffordModelLiftEq Qv`
(arbitrary Whitney self- and cross-intersections, arbitrary cycles, arbitrary non-embedded
transverse caps!):

1. Uses `exists_swarmDirectV4PuncturePlan` to partition all punctures `Σ k, Fin (C k).g` into
   `isKept` (dummy + kept side of each double point) and `isTubed` (other side, with unique kept
   partner and finite target fiber per label `l`).
2. Uses `swarm_directV4_whitney_hits_parTorus` + `swarm_exists_parallel_bands` to assign every
   tubed puncture on target label `l` a strictly separated positive offset
   `0 < α ≤ min (a_cap l) (1 / 200)` and width `0 < ρ_par ≤ α / 8`.
3. Routes pairwise disjoint smooth 2D strips `Φ l i` inside `ball (0 : Euc 2) (1 / 2)` avoiding
   `x_l` and all non-assigned puncture centers via `directV4_exists_disjoint_2d_strips_in_ball`,
   lifts to globally injective regular 4D strip charts via `directV4_exists_strip_chart`, and
   separates ALL global strip cores simultaneously via `exists_disjoint_controlled_compact_nbhds`.
4. Constructs every matched Euclidean tube neck independently via
   `directV4_exists_single_tube_in_strip` (avoiding foreign strip neighborhoods, `K_obs`, ALL
   outer collars, ALL full transverse caps, ALL other parallel tori, own far torus, far Whitney
   cores, AND arbitrary caller-supplied closed `Z_extra`), with uniform core clearance `r_min > 0`
   and compact envelope `tubeCompact` independent of downstream thinning `ρ_k`.
5. Sets `δ k` (`r_i` on `isTubed`, strip-interior radius on kept partners, `radiusMax` on dummies),
   builds `B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` and `ρ k` satisfying all finite bounds
   without circularity (even for self-intersections `k = l` and cycles!), attaches
   `SwarmLocalPunctureFill` on every `isKept` puncture and `directV4_scale_and_glue_tube` +
   `directV4_seam_open_of_collar_match` on every `isTubed` puncture!

## Exported Main Theorems
- `DirectV4Stage1Package`
- `exists_swarm_directV4_stage1Package`
- `exists_swarm_directV4_stage1NeckHandoff`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage1Aux

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Compact thick torus with chord-distance `< R_cut` around `(torusBaseE0, torusBaseE0)` removed. -/
def directV4ThickTorusCut (R_cut : ℝ) : Set Euc4 :=
  (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
    torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
    {p : (BoundaryS1 × BoundaryS1) × ClosedD2 |
      R_cut ^ 2 ≤ ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(p.1.2 : Euc 2) - torusBaseE0‖ ^ 2}

lemma directV4ThickTorusCut_subset_full (R_cut : ℝ) :
    directV4ThickTorusCut R_cut ⊆ swarmFullThickTorus4D := by
  rintro _ ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
  exact ⟨θ.1, φ.1, v.1, mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2,
    mem_closedBall_zero_iff.mp v.2, rfl⟩

lemma isCompact_directV4ThickTorusCut (R_cut : ℝ) : IsCompact (directV4ThickTorusCut R_cut) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcl : IsClosed {p : (BoundaryS1 × BoundaryS1) × ClosedD2 |
      R_cut ^ 2 ≤ ‖(p.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(p.1.2 : Euc 2) - torusBaseE0‖ ^ 2} :=
    isClosed_le continuous_const
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2
        |>.add (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))).prodMk
       ((continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  exact hcl.isCompact.image hcont

lemma directV4_far_subset_thickTorusCut {R_cut : ℝ} (hR0 : 0 < R_cut) (hR1 : R_cut ≤ 1) :
    {z ∈ swarmFullThickTorus4D | ∀ q w : Euc 2, ‖q‖ < R_cut → ‖w‖ ≤ 1 →
      z ≠ torusChordMap (euc2ProdToEuc4 (q, w))} ⊆
    directV4ThickTorusCut R_cut := by
  rintro z ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hfar⟩
  refine ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ?_, rfl⟩
  by_contra hlt; push Not at hlt
  have hcoord_gt : ∀ u : Euc 2, ‖u‖ = 1 → ‖u - torusBaseE0‖ ^ 2 < 1 → -1 < u 0 := fun u hu hd => by
    have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have h2 : (u 0 - 1) ^ 2 + u 1 ^ 2 = ‖u - torusBaseE0‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (u - torusBaseE0); rw [Fin.sum_univ_two] at h
      simpa [torusBaseE0, Real.norm_eq_abs, sq_abs] using h.symm
    nlinarith
  have hR2 : R_cut ^ 2 ≤ 1 := by nlinarith
  have hθ0 : -1 < θ 0 := hcoord_gt θ hθ (by nlinarith [sq_nonneg ‖φ - torusBaseE0‖])
  have hφ0 : -1 < φ 0 := hcoord_gt φ hφ (by nlinarith [sq_nonneg ‖θ - torusBaseE0‖])
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs (v 0) ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs (v 1) ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have hL := torusThickInv_leftInverse_open hθ hφ (by linarith) (by linarith)
  have hdom : torusThickMap θ φ v ∈ torusThickOpenDom := hL.2.2.2
  have hq_sq := directV4_norm_sq_chordQ hdom (by rw [hL.1]; exact hθ0) (by rw [hL.2.1]; exact hφ0)
  rw [hL.1, hL.2.1] at hq_sq
  have hq_lt : ‖directV4ChordQ (torusThickMap θ φ v)‖ < R_cut := by
    nlinarith [norm_nonneg (directV4ChordQ (torusThickMap θ φ v))]
  have hrinv := directV4_chordMap_rightInverse hdom (by rw [hL.1]; exact hθ0) (by rw [hL.2.1]; exact hφ0)
  have hinv_eq : directV4ChordInv (torusThickMap θ φ v) =
      euc2ProdToEuc4 (directV4ChordQ (torusThickMap θ φ v), v) := by
    unfold directV4ChordInv; rw [hL.2.2.1]
  rw [hinv_eq] at hrinv
  exact hfar _ v hq_lt hv hrinv.symm

lemma directV4_parTorus_cut_img_eq_false
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (R_cut : ℝ) :
    (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap '' directV4ThickTorusCut R_cut =
    (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap '' directV4ThickTorusCut R_cut := by
  have hinvol (b : Bool) (v : Euc 2) : tgReflY2D b (tgReflY2D b v) = v := by
    cases b <;> (ext i; fin_cases i <;> simp [tgReflY2D])
  ext y; constructor
  · rintro ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, hp, rfl⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    refine ⟨torusThickMap θ.1 φ.1 (tgReflY2D (!sgnV1) v.1),
      ⟨((θ, φ), ⟨tgReflY2D (!sgnV1) v.1, mem_closedBall_zero_iff.mpr
        (by rw [directV4_norm_tgReflY2D]; exact hv)⟩), hp, rfl⟩, ?_⟩
    simp only [(swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap_eq,
      (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap_eq]
    have hfl := directV4_parTorus_flipV1_eq (!sgnV1) α ρ hθ hφ
      ((Real.norm_eq_abs (v.1 0) ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans_lt (by linarith))
      ((Real.norm_eq_abs (v.1 1) ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans_lt (by linarith))
    rw [Bool.not_not] at hfl
    exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed hfl
  · rintro ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, hp, rfl⟩, rfl⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    let v' := tgReflY2D (!sgnV1) v.1
    have hv' : ‖v'‖ ≤ 1 := by dsimp only [v']; rw [directV4_norm_tgReflY2D]; exact hv
    refine ⟨torusThickMap θ.1 φ.1 v',
      ⟨((θ, φ), ⟨v', mem_closedBall_zero_iff.mpr hv'⟩), hp, rfl⟩, ?_⟩
    simp only [(swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap_eq,
      (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap_eq]
    have hfl := directV4_parTorus_flipV1_eq (!sgnV1) α ρ hθ hφ
      ((Real.norm_eq_abs (v' 0) ▸ PiLp.norm_apply_le v' (0 : Fin 2)).trans_lt (by linarith))
      ((Real.norm_eq_abs (v' 1) ▸ PiLp.norm_apply_le v' (1 : Fin 2)).trans_lt (by linarith))
    rw [Bool.not_not, show tgReflY2D (!sgnV1) v' = v.1 from hinvol (!sgnV1) v.1] at hfl
    exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed hfl.symm

lemma directV4_parTorus_full_img_eq_false
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap '' swarmFullThickTorus4D =
    (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap '' swarmFullThickTorus4D := by
  have heq : swarmFullThickTorus4D = directV4ThickTorusCut 0 := by
    ext z; constructor
    · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
      exact ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by positivity, rfl⟩
    · exact fun h => directV4ThickTorusCut_subset_full 0 h
  rw [heq]; exact directV4_parTorus_cut_img_eq_false Qv hLift l sgnV1 hα hρ0 hρ 0

lemma directV4_parTorus_cut_disjoint_whitney
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ R_cut : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hR0 : 0 < R_cut)
    (m : Qv.Q.S.κ) :
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap '' directV4ThickTorusCut R_cut)
      (Set.range (Qv.Q.S.whitney m).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, hp, rfl⟩, rfl⟩
  have hne : θ.1 ≠ torusBaseE0 ∨ φ.1 ≠ torusBaseE0 := by
    by_contra hall; push Not at hall
    have hle : R_cut ^ 2 ≤ 0 := by simpa [hall.1, hall.2] using hp
    nlinarith
  exact directV4_parTorus_punctured_disjoint_all_whitney Qv hLift l sgnV1 hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
    (mem_closedBall_zero_iff.mp v.2) hne m

/-- Compact thick torus whose normal fiber inside chord radius `7 / 16` is thinned to radius `μ`. -/
def directV4ThickTorusThinNeck (μ : ℝ) : Set Euc4 :=
  directV4ThickTorusCut (7 / 16) ∪
    (fun p : Euc 2 × Euc 2 => torusChordMap (euc2ProdToEuc4 p)) ''
      (Metric.closedBall (0 : Euc 2) (7 / 16) ×ˢ Metric.closedBall (0 : Euc 2) μ)

lemma directV4ThickTorusThinNeck_subset_full {μ : ℝ} (hμ1 : μ ≤ 1) :
    directV4ThickTorusThinNeck μ ⊆ swarmFullThickTorus4D := by
  refine union_subset (directV4ThickTorusCut_subset_full (7 / 16)) ?_
  rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
  have hqn : ‖q‖ ≤ 7 / 16 := mem_closedBall_zero_iff.mp hq
  have hvn : ‖v‖ ≤ 1 := (mem_closedBall_zero_iff.mp hv).trans hμ1
  have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn).trans (by norm_num)
  have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn).trans (by norm_num)
  exact ⟨chordS1 (q 0), chordS1 (q 1), v, norm_chordS1 hq0, norm_chordS1 hq1, hvn,
    by simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]⟩

lemma isCompact_directV4ThickTorusThinNeck {μ : ℝ} (hμ1 : μ ≤ 1) :
    IsCompact (directV4ThickTorusThinNeck μ) := by
  refine (isCompact_directV4ThickTorusCut (7 / 16)).union ?_
  have hKcpt : IsCompact (Metric.closedBall (0 : Euc 2) (7 / 16) ×ˢ Metric.closedBall (0 : Euc 2) μ) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine hKcpt.image_of_continuousOn ?_
  refine directV4_contDiffOn_chordMap.continuousOn.comp contDiff_euc2ProdToEuc4.continuous.continuousOn ?_
  rintro ⟨q, v⟩ ⟨hq, hv⟩
  have hqn : ‖q‖ ≤ 7 / 16 := mem_closedBall_zero_iff.mp hq
  have hvn : ‖v‖ ≤ μ := mem_closedBall_zero_iff.mp hv
  exact ⟨by simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hqn.trans_lt (by norm_num),
    by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (hvn.trans hμ1).trans_lt (by norm_num)⟩

lemma directV4_parTorus_thinNeck_img_eq_false
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l : Qv.Q.S.κ) (sgnV1 : Bool) {α ρ μ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hμ1 : μ ≤ 1) :
    (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap '' directV4ThickTorusThinNeck μ =
    (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap '' directV4ThickTorusThinNeck μ := by
  have hinvol (b : Bool) (v : Euc 2) : tgReflY2D b (tgReflY2D b v) = v := by
    cases b <;> (ext i; fin_cases i <;> simp [tgReflY2D])
  have hcut := directV4_parTorus_cut_img_eq_false Qv hLift l sgnV1 hα hρ0 hρ (7 / 16)
  ext y; simp only [directV4ThickTorusThinNeck, Set.image_union, Set.mem_union]
  constructor
  · rintro (h | ⟨_, ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩)
    · left; rwa [← hcut]
    · right
      have hqn : ‖q‖ ≤ 7 / 16 := mem_closedBall_zero_iff.mp hq
      have hvn : ‖v‖ ≤ μ := mem_closedBall_zero_iff.mp hv
      have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn).trans (by norm_num)
      have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn).trans (by norm_num)
      refine ⟨torusChordMap (euc2ProdToEuc4 (q, tgReflY2D (!sgnV1) v)),
        ⟨(q, tgReflY2D (!sgnV1) v), ⟨hq, mem_closedBall_zero_iff.mpr
          (by rw [directV4_norm_tgReflY2D]; exact hvn)⟩, rfl⟩, ?_⟩
      simp only [(swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap_eq,
        (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap_eq,
        torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfl := directV4_parTorus_flipV1_eq (!sgnV1) α ρ (norm_chordS1 hq0) (norm_chordS1 hq1)
        ((Real.norm_eq_abs (v 0) ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt (by linarith))
        ((Real.norm_eq_abs (v 1) ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt (by linarith))
      rw [Bool.not_not] at hfl
      exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed hfl
  · rintro (h | ⟨_, ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩)
    · left; rwa [hcut]
    · right
      have hqn : ‖q‖ ≤ 7 / 16 := mem_closedBall_zero_iff.mp hq
      have hvn : ‖v‖ ≤ μ := mem_closedBall_zero_iff.mp hv
      have hq0 : |q 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn).trans (by norm_num)
      have hq1 : |q 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn).trans (by norm_num)
      let v' := tgReflY2D (!sgnV1) v
      have hv' : ‖v'‖ ≤ μ := by dsimp only [v']; rw [directV4_norm_tgReflY2D]; exact hvn
      refine ⟨torusChordMap (euc2ProdToEuc4 (q, v')),
        ⟨(q, v'), ⟨hq, mem_closedBall_zero_iff.mpr hv'⟩, rfl⟩, ?_⟩
      simp only [(swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap_eq,
        (swarmLiftParTorus Qv hLift l sgnV1 hα hρ0 hρ).torusMap_eq,
        torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hfl := directV4_parTorus_flipV1_eq (!sgnV1) α ρ (norm_chordS1 hq0) (norm_chordS1 hq1)
        ((Real.norm_eq_abs (v' 0) ▸ PiLp.norm_apply_le v' (0 : Fin 2)).trans_lt (by linarith))
        ((Real.norm_eq_abs (v' 1) ▸ PiLp.norm_apply_le v' (1 : Fin 2)).trans_lt (by linarith))
      rw [Bool.not_not, show tgReflY2D (!sgnV1) v' = v from hinvol (!sgnV1) v] at hfl
      exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed hfl.symm

lemma directV4_outer_subset_thinNeck {r_i ρ_k μ : ℝ} (hρμ : ρ_k ≤ μ) :
    {z ∈ swarmFullThickTorus4D |
      (∀ q w : Euc 2, ‖q‖ < r_i → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) ∧
      (∀ q w : Euc 2, ‖q‖ < 7 / 16 → ‖w‖ ≤ 1 → z = torusChordMap (euc2ProdToEuc4 (q, w)) → ‖w‖ ≤ ρ_k)} ⊆
    directV4ThickTorusThinNeck μ := by
  rintro z ⟨hz_full, _, hthin⟩
  by_cases h : ∃ q w : Euc 2, ‖q‖ < 7 / 16 ∧ ‖w‖ ≤ 1 ∧ z = torusChordMap (euc2ProdToEuc4 (q, w))
  · rcases h with ⟨q, w, hq, hw, hEq⟩
    exact Or.inr ⟨(q, w), ⟨mem_closedBall_zero_iff.mpr hq.le,
      mem_closedBall_zero_iff.mpr ((hthin q w hq hw hEq).trans hρμ)⟩, hEq.symm⟩
  · push Not at h
    exact Or.inl (directV4_far_subset_thickTorusCut (by norm_num) (by norm_num) ⟨hz_full, h⟩)

/-- Helper: positive minimum bounded above by `1` for any finite family (including `n = 0`). -/
private lemma directV4_fin_pos_min {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i, r ≤ f i := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, le_rfl, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨r0, hr0, hr01, hle⟩ := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    refine ⟨min r0 (f (Fin.last m)), lt_min hr0 (hf _), (min_le_left _ _).trans hr01, fun i => ?_⟩
    exact Fin.lastCases (min_le_right _ _) (fun j => (min_le_left _ _).trans (hle j)) i

/-- Transversality is invariant under local `C^∞` reparametrizations with surjective differential. -/
private lemma directV4_transverse_reparam
    {α β : Euc 2 → M} {φ ψ : Euc 2 → Euc 2} {s₀ u₀ : Euc 2}
    (hα_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α (φ s₀))
    (hβ_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β (ψ u₀))
    (hφ_diff : DifferentiableAt ℝ φ s₀) (hψ_diff : DifferentiableAt ℝ ψ u₀)
    (hφ_surj : Function.Surjective (fderiv ℝ φ s₀))
    (hψ_surj : Function.Surjective (fderiv ℝ ψ u₀))
    (htr : IsManifoldTransverseAt 4 α β (φ s₀) (ψ u₀)) :
    IsManifoldTransverseAt 4 (α ∘ φ) (β ∘ ψ) s₀ u₀ := by
  intro heq
  have hspan := htr heq
  let e := chartAt Euc4 (α (φ s₀))
  have hαe : DifferentiableAt ℝ (e ∘ α) (φ s₀) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 _)).comp (φ s₀) hα_cd)).differentiableAt (by simp)
  have hβe : DifferentiableAt ℝ (e ∘ β) (ψ u₀) :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 _)).comp (ψ u₀) (by rw [← heq]; exact hβ_cd))).differentiableAt (by simp)
  have hf1 : fderiv ℝ (e ∘ (α ∘ φ)) s₀ = (fderiv ℝ (e ∘ α) (φ s₀)).comp (fderiv ℝ φ s₀) :=
    fderiv_comp s₀ hαe hφ_diff
  have hf2 : fderiv ℝ (e ∘ (β ∘ ψ)) u₀ = (fderiv ℝ (e ∘ β) (ψ u₀)).comp (fderiv ℝ ψ u₀) :=
    fderiv_comp u₀ hβe hψ_diff
  have hr1 : LinearMap.range (fderiv ℝ (e ∘ (α ∘ φ)) s₀).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ α) (φ s₀)).toLinearMap := by
    rw [hf1]; ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ φ s₀ w, rfl⟩
    · rintro ⟨w, rfl⟩; obtain ⟨w', rfl⟩ := hφ_surj w; exact ⟨w', rfl⟩
  have hr2 : LinearMap.range (fderiv ℝ (e ∘ (β ∘ ψ)) u₀).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β) (ψ u₀)).toLinearMap := by
    rw [hf2]; ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ ψ u₀ w, rfl⟩
    · rintro ⟨w, rfl⟩; obtain ⟨w', rfl⟩ := hψ_surj w; exact ⟨w', rfl⟩
  change LinearMap.range (fderiv ℝ (e ∘ (α ∘ φ)) s₀).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ (β ∘ ψ)) u₀).toLinearMap = ⊤
  rw [hr1, hr2]; exact hspan

private lemma directV4_diffeo2D_surj_fderiv (Φ : Euc 2 ≃ₜ Euc 2)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦinv : ContDiff ℝ ∞ Φ.symm) (s : Euc 2) :
    Function.Surjective (fderiv ℝ Φ s) := by
  have hcomp : (fderiv ℝ Φ.symm (Φ s)).comp (fderiv ℝ Φ s) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp s (hΦinv.differentiable (by simp) _) (hΦ.differentiable (by simp) _),
      show (⇑Φ.symm) ∘ (⇑Φ) = id from funext Φ.symm_apply_apply, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ Φ s) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hv]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj

/-- Global union of all original transverse cap framings `Set.range (Qv.capSmooth m j_c).disc.framing`. -/
def directV4AllCapsUnion (Qv : P1APreparedStage3Output_v4 η P) : Set M :=
  ⋃ m : Qv.Q.S.κ, ⋃ j_c : PreparedCapIndex (Qv.Q.transverseSurface m),
    Set.range (Qv.capSmooth m j_c).disc.framing

lemma isClosed_directV4AllCapsUnion (Qv : P1APreparedStage3Output_v4 η P) :
    IsClosed (directV4AllCapsUnion Qv) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have hlf : LocallyFinite (fun m : Qv.Q.S.κ =>
      ⋃ j_c : PreparedCapIndex (Qv.Q.transverseSurface m),
        Set.range (Qv.capSmooth m j_c).disc.framing) :=
    Qv.Q.transverse_lf.subset fun m => iUnion_subset fun j_c => Qv.swarm_cap_range_sub_carrier m j_c
  exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun j_c =>
    (isCompact_range (Qv.capSmooth m j_c).disc.framing.continuous).isClosed

lemma directV4_allCaps_disjoint_whitney_core (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.whitney l).core) (directV4AllCapsUnion Qv) := by
  refine disjoint_iUnion_right.mpr fun m => disjoint_iUnion_right.mpr fun j_c => ?_
  rw [Qv.capSmooth_eq m j_c]
  exact ((Qv.Q.final_cap_whitney_clear m j_c).mono_right
    (subset_iUnion (fun k => Set.range (Qv.Q.S.whitney k).core) l)).symm

lemma directV4_allCaps_disjoint_outerCollar (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) (directV4AllCapsUnion Qv) := by
  refine disjoint_iUnion_right.mpr fun m => disjoint_iUnion_right.mpr fun j_c => ?_
  exact ((Qv.Q.transverse_full_collar_clear m l).mono_left (Qv.swarm_cap_range_sub_carrier m j_c)).symm

lemma isClosed_directV4AllCollars (Qv : P1APreparedStage3Output_v4 η P) :
    IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
    (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed

lemma directV4_openCap_disjoint_closedTorusCarrier (Qv : P1APreparedStage3Output_v4 η P)
    (l m : Qv.Q.S.κ) (j_c : PreparedCapIndex (Qv.Q.transverseSurface m)) :
    Disjoint
      ((Qv.capSmooth m j_c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.swarmClosedTorusCarrier l) := by
  refine Disjoint.union_right ?_ ?_
  · by_cases hml : m = l
    · subst hml
      rw [Qv.capSmooth_eq m j_c]
      rcases j_c with i | i
      · exact (Qv.Q.transverseSurface m).capA_disjoint_body i
      · exact (Qv.Q.transverseSurface m).capB_disjoint_body i
    · rw [Qv.capSmooth_eq m j_c]
      exact (Qv.cap_foreign_body_clear m l hml j_c).mono_left (Set.image_subset_range _ _)
  · rw [Qv.capSmooth_eq m j_c]
    exact (Qv.cap_puncture_clear m l j_c).mono_left (Set.image_subset_range _ _)

/-- Helper: extract a finite upper bound `R < 1 / 2` over finitely many compact sets inside `ball 0 (1/2)`. -/
private lemma directV4_fin_compact_norm_lt_half {n : ℕ} (D : Fin n → Set (Euc 2))
    (hD_cpt : ∀ i, IsCompact (D i)) (hD_sub : ∀ i, D i ⊆ Metric.ball (0 : Euc 2) (1 / 2)) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 / 2 ∧ ∀ i, ∀ x ∈ D i, ‖x‖ ≤ R := by
  induction n with
  | zero => exact ⟨0, le_rfl, by norm_num, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨R0, hR0_nn, hR0_lt, hR0⟩ := ih (fun i => D i.castSucc)
      (fun i => hD_cpt i.castSucc) (fun i => hD_sub i.castSucc)
    by_cases hne : (D (Fin.last m)).Nonempty
    · obtain ⟨x0, hx0_mem, hx0_max⟩ := (hD_cpt (Fin.last m)).exists_isMaxOn hne continuous_norm.continuousOn
      have hx0_lt : ‖x0‖ < 1 / 2 := mem_ball_zero_iff.mp (hD_sub (Fin.last m) hx0_mem)
      refine ⟨max R0 ‖x0‖, le_max_of_le_left hR0_nn, max_lt hR0_lt hx0_lt, fun i x hx => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · exact (hx0_max hx).trans (le_max_right _ _)
      · intro j; exact (hR0 j x hx).trans (le_max_left _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨R0, hR0_nn, hR0_lt, fun i x hx => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · rw [hne] at hx; exact hx.elim
      · intro j; exact hR0 j x hx

/-- Helper: choose a common `(a', ρ₀)` for finitely many closed sets `K_dom i` / `Z i`. -/
private lemma directV4_fin_normal_thin_avoid
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    {n : ℕ} (K_dom : Fin n → Set ClosedD2) (Z : Fin n → Set M)
    (hK_cl : ∀ i, IsClosed (K_dom i)) (hZ_cl : ∀ i, IsClosed (Z i))
    (hCore : ∀ i, Disjoint ((Qv.Q.S.whitney k).core '' K_dom i) (Z i))
    (hBand : ∀ i, Disjoint ((Qv.Q.S.whitney k).framing ''
      {p : StandardHandle | p.1 ∈ K_dom i ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (Z i))
    {a_lo : ℝ} (ha_lo : a_lo < 1 / 2) :
    ∃ (a' ρ₀ : ℝ), a_lo < a' ∧ a' < 1 / 2 ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ (a : ℝ), a' ≤ a → a < 1 / 2 → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ → ∀ i : Fin n,
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) ''
            (handleToEuc4 '' {p : StandardHandle | p.1 ∈ K_dom i})) (Z i) := by
  induction n with
  | zero => exact ⟨(a_lo + 1 / 2) / 2, 1, by linarith, by linarith, zero_lt_one, le_rfl,
      fun _ _ _ _ _ _ i => i.elim0⟩
  | succ m ih =>
    obtain ⟨a0, ρ0, ha0_gt, ha0_lt, hρ0_pos, hρ0_le, h0⟩ :=
      ih (fun i => K_dom i.castSucc) (fun i => Z i.castSucc)
        (fun i => hK_cl i.castSucc) (fun i => hZ_cl i.castSucc)
        (fun i => hCore i.castSucc) (fun i => hBand i.castSucc)
    obtain ⟨a1, ρ1, ha1_gt, ha1_lt, hρ1_pos, hρ1_le, h1⟩ :=
      directV4_normal_thin_subset_avoids_closed Qv k (hK_cl (Fin.last m)) (hZ_cl (Fin.last m))
        (hCore (Fin.last m)) (hBand (Fin.last m)) ha0_lt
    refine ⟨a1, min ρ0 ρ1, ha0_gt.trans ha1_gt, ha1_lt, lt_min hρ0_pos hρ1_pos,
      (min_le_left _ _).trans hρ0_le, fun a ha_ge ha_lt ρ hρ_pos hρ_le i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · exact h1 a ha_ge ha_lt ρ hρ_pos (hρ_le.trans (min_le_right _ _))
    · intro j; exact h0 a (ha1_gt.le.trans ha_ge) ha_lt ρ hρ_pos (hρ_le.trans (min_le_left _ _)) j

end Stage1Aux

/-! ## Section 2: Enriched Stage-1 Package & Unconditional Global Assembly -/

section Stage1Global

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- **Enriched Unconditional Stage-1 Neck Insertion Package**:
Bundles `S1 : SwarmTorusStage1NeckHandoff Qv hLift` with every downstream clearance needed by
Stage-2 surgery (both embedded and general two-round) and fresh-dual closure! -/
structure DirectV4Stage1Package
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (a_cap : Qv.Q.S.κ → ℝ)
    (Z_extra : Set M) where
  S1 : SwarmTorusStage1NeckHandoff Qv hLift
  plan : SwarmDirectV4PuncturePlan Qv
  par_bounds : ∀ k j, match S1.kind k j with
    | .localFill .. => plan.isKept ⟨k, j⟩
    | .parallelTorus l _ α ρ_par _ _ _ _ _ =>
        ∃ h : plan.isTubed ⟨k, j⟩,
          l = (plan.partner ⟨k, j⟩ (plan.tubed_isBad _ h)).1 ∧
          0 < α ∧ α ≤ a_cap l ∧ α ≤ 1 / 200 ∧ ρ_par ≤ α / 8
  par_sep_same_label : ∀ k₁ j₁ k₂ j₂,
    (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
    match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l₁ _ α₁ ρ₁ _ _ _ _ _, .parallelTorus l₂ _ α₂ ρ₂ _ _ _ _ _ =>
        l₁ = l₂ → (α₁ + 2 * ρ₁ < α₂ - 2 * ρ₂ ∨ α₂ + 2 * ρ₂ < α₁ - 2 * ρ₁)
    | _, _ => True
  base_disj_allCaps : ∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) (directV4AllCapsUnion Qv)
  localFill_disj_allCaps_and_extra : ∀ k j, match S1.kind k j with
    | .localFill .. =>
        let LB := (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint LB (directV4AllCapsUnion Qv) ∧ Disjoint LB Z_extra
    | .parallelTorus .. => True
  torus_decomp_clear : ∀ k j, match S1.kind k j with
    | .localFill .. =>
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (directV4AllCapsUnion Qv) ∧
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_extra
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        ∃ Tube : Set M,
          Disjoint Tube (directV4AllCapsUnion Qv) ∧
          Disjoint Tube Z_extra ∧
          (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
            Tube ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D

/-- Every Stage-1 torus of a `DirectV4Stage1Package` avoids every open transverse cap. -/
theorem DirectV4Stage1Package.torus_disj_openCap
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {a_cap : Qv.Q.S.κ → ℝ} {Z_extra : Set M}
    (pkg : DirectV4Stage1Package Qv hLift a_cap Z_extra)
    (k : Qv.Q.S.κ) (j : Fin (pkg.S1.C k).g)
    (m : Qv.Q.S.κ) (j_c : PreparedCapIndex (Qv.Q.transverseSurface m)) :
    Disjoint ((pkg.S1.t k).torusMap j '' modelPuncturedTorus4D)
      ((Qv.capSmooth m j_c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  have hd := pkg.torus_decomp_clear k j
  cases hkj : pkg.S1.kind k j with
  | localFill .. =>
    rw [hkj] at hd
    exact hd.1.mono_right ((Set.image_subset_range _ _).trans
      ((subset_iUnion _ j_c).trans (subset_iUnion _ m)))
  | parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
    rw [hkj] at hd
    rcases hd with ⟨Tube, hTC, _, hsub⟩
    refine Disjoint.mono_left hsub (Disjoint.union_left ?_ ?_)
    · exact hTC.mono_right ((Set.image_subset_range _ _).trans
        ((subset_iUnion _ j_c).trans (subset_iUnion _ m)))
    · exact ((directV4_openCap_disjoint_closedTorusCarrier Qv l m j_c).mono_right
        (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture).symm

/-- Every Stage-1 torus of a `DirectV4Stage1Package` avoids any shifted contraction neck core on `m`
provided `Z_extra` contains that contraction neck core! -/
theorem DirectV4Stage1Package.torus_disj_contraction_neck_of_subset
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {a_cap : Qv.Q.S.κ → ℝ} {Z_extra : Set M}
    (pkg : DirectV4Stage1Package Qv hLift a_cap Z_extra)
    (k : Qv.Q.S.κ) (j : Fin (pkg.S1.C k).g) (m : Qv.Q.S.κ) (η_n : ℝ)
    (hNeck_sub : (fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck ⊆ Z_extra)
    (hNeck_in_bp : (fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck ⊆ Qv.swarmClosedTorusCarrier m) :
    Disjoint ((pkg.S1.t k).torusMap j '' modelPuncturedTorus4D)
      ((fun u : SphereS2 => (Qv.Q.cornerChart m).chart.scaledEmbed
        (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck) := by
  have hd := pkg.torus_decomp_clear k j
  have hb := pkg.par_bounds k j
  cases hkj : pkg.S1.kind k j with
  | localFill .. =>
    rw [hkj] at hd; exact hd.2.mono_right hNeck_sub
  | parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
    rw [hkj] at hd hb
    rcases hd with ⟨Tube, _, hTZ, hsub⟩
    rcases hb with ⟨_, _, hα0, _, hα200, hρα⟩
    refine Disjoint.mono_left hsub (Disjoint.union_left (hTZ.mono_right hNeck_sub) ?_)
    by_cases hlm : l = m
    · subst hlm
      exact swarmLiftParTorus_disjoint_lifted_contraction_neck Qv hLift l sgn hα0 hα200 hρ0 hρα η_n
    · exact (Qv.swarm_closed_torus_carrier_pairwise hlm).mono
        (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture hNeck_in_bp

set_option maxHeartbeats 2400000 in
/-- **UNCONDITIONAL GLOBAL STAGE-1 AMBIENT NECK INSERTION (`exists_swarm_directV4_stage1Package`)**:
For **EVERY** `Qv : P1APreparedStage3Output_v4 η P` (arbitrary self- and cross-intersections of
Whitney discs, arbitrary non-embedded transverse caps), **EVERY** `hLift : SwarmCliffordModelLiftEq Qv`,
**EVERY** per-label offset cap `a_cap : Qv.Q.S.κ → ℝ` (`0 < a_cap l`), and **EVERY** closed ambient
obstacle `Z_extra : Set M` avoiding all central non-`q` Whitney core points, builds a complete
`DirectV4Stage1Package Qv hLift a_cap Z_extra`! -/
theorem exists_swarm_directV4_stage1Package
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv)
    (a_cap : Qv.Q.S.κ → ℝ) (ha_cap : ∀ l, 0 < a_cap l)
    (Z_extra : Set M) (hZext_cl : IsClosed Z_extra)
    (hZext_disj : ∀ (l : Qv.Q.S.κ) (x : ClosedD2),
      ‖(x : Euc 2)‖ < 1 / 2 → (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l →
      (Qv.Q.S.whitney l).core x ∉ Z_extra) :
    Nonempty (DirectV4Stage1Package Qv hLift a_cap Z_extra) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let Idx := Σ k : Qv.Q.S.κ, Fin (C k).g
  -- =========================================================================
  -- STEP 1: Global Puncture Plan + Parallel Torus Offsets per Target Label `l`
  -- =========================================================================
  obtain ⟨plan⟩ := exists_swarmDirectV4PuncturePlan Qv
  let Fiber (l : Qv.Q.S.κ) : Set Idx :=
    {a : Idx | ∃ ha : plan.isTubed a, (plan.partner a (plan.tubed_isBad a ha)).1 = l}
  have hFib_fin (l : Qv.Q.S.κ) : (Fiber l).Finite := plan.tubed_fiber_finite l
  have hEnum (l : Qv.Q.S.κ) : ∃ (n : ℕ) (e : Fin n ≃ Fiber l), True := by
    haveI : Fintype (Fiber l) := (hFib_fin l).fintype
    exact ⟨Fintype.card (Fiber l), (Fintype.equivFin (Fiber l)).symm, trivial⟩
  choose n_fib e_fib _ using hEnum
  -- Source puncture & kept-partner index for `(l, i) : Σ l, Fin (n_fib l)`:
  let src (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : Idx := (e_fib l i).1
  have hsrc_tubed (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : plan.isTubed (src l i) :=
    (e_fib l i).2.choose
  have hsrc_tgt (l : Qv.Q.S.κ) (i : Fin (n_fib l)) :
      (plan.partner (src l i) (plan.tubed_isBad _ (hsrc_tubed l i))).1 = l :=
    (e_fib l i).2.choose_spec
  let partnerJ (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : Fin (C l).g :=
    (hsrc_tgt l i) ▸ (plan.partner (src l i) (plan.tubed_isBad _ (hsrc_tubed l i))).2
  have hpartner_eq (l : Qv.Q.S.κ) (i : Fin (n_fib l)) :
      plan.partner (src l i) (plan.tubed_isBad _ (hsrc_tubed l i)) = ⟨l, partnerJ l i⟩ := by
    have hhl := hsrc_tgt l i
    cases hp : plan.partner (src l i) (plan.tubed_isBad _ (hsrc_tubed l i)) with
    | mk m jm =>
      dsimp only [partnerJ]
      simp only [hp] at hhl ⊢; subst hhl; rfl
  have hpartner_kept (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : plan.isKept ⟨l, partnerJ l i⟩ := by
    rw [← hpartner_eq l i]; exact plan.tubed_partner_kept _ (hsrc_tubed l i)
  have hpartner_hit (l : Qv.Q.S.κ) (i : Fin (n_fib l)) :
      (Qv.Q.S.whitney (src l i).1).core (swarmDirectV4PuncPt Qv (src l i)) =
        (Qv.Q.S.whitney l).core (swarmDirectV4PuncPt Qv ⟨l, partnerJ l i⟩) := by
    rw [← hpartner_eq l i]; exact plan.partner_hit _ (plan.tubed_isBad _ (hsrc_tubed l i))
  have hpartnerJ_inj (l : Qv.Q.S.κ) : Function.Injective (partnerJ l) := by
    intro i₁ i₂ hEq
    have hpe : plan.partner (src l i₁) (plan.tubed_isBad _ (hsrc_tubed l i₁)) =
        plan.partner (src l i₂) (plan.tubed_isBad _ (hsrc_tubed l i₂)) := by
      rw [hpartner_eq l i₁, hpartner_eq l i₂, hEq]
    have hseq : src l i₁ = src l i₂ := by
      have hi1 := plan.partner_invol (src l i₁) (plan.tubed_isBad _ (hsrc_tubed l i₁))
      have hi2 := plan.partner_invol (src l i₂) (plan.tubed_isBad _ (hsrc_tubed l i₂))
      rw [← hi1, ← hi2]
      exact congrArg (fun p : {q // plan.isBad q} => plan.partner p.1 p.2) (Subtype.ext hpe)
    exact (e_fib l).injective (Subtype.ext hseq)
  have hTubed_lookup : ∀ (a : Idx), plan.isTubed a →
      ∃ (l : Qv.Q.S.κ) (i : Fin (n_fib l)), src l i = a := fun a ha => by
    let l := (plan.partner a (plan.tubed_isBad a ha)).1
    exact ⟨l, (e_fib l).symm ⟨a, ha, rfl⟩, congrArg Subtype.val ((e_fib l).apply_symm_apply _)⟩
  have hsrc_global_inj : Function.Injective (fun p : Σ l, Fin (n_fib l) => src p.1 p.2) := by
    rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hEq
    have hl : l₁ = l₂ := by
      have h1 := hsrc_tgt l₁ i₁
      have h2 := hsrc_tgt l₂ i₂
      rw [← h1, ← h2]
      exact congrArg (fun p : {q // plan.isBad q} => (plan.partner p.1 p.2).1) (Subtype.ext hEq)
    subst hl
    exact Sigma.ext rfl (heq_of_eq ((e_fib l₁).injective (Subtype.ext hEq)))
  -- Model-quarter hit curves `x_l, α_max, z_of`:
  choose x_l α_max z_of hx_eq hx_pos hx_band hαmax0 hαmax200 hz_props hz_inj using
    fun l => swarm_directV4_whitney_hits_parTorus Qv hLift l
  have hBands (l : Qv.Q.S.κ) :=
    swarm_exists_parallel_bands (n_fib l) (lt_min (hαmax0 l) (ha_cap l))
  choose α_of w_of hw_pos hα_bd hα_sep using hBands
  have hα_pos (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : 0 < α_of l i := (hα_bd l i).1
  have hα_le_max (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : α_of l i ≤ α_max l :=
    (hα_bd l i).2.1.trans (min_le_left _ _)
  have hα_le_cap (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : α_of l i ≤ a_cap l :=
    (hα_bd l i).2.1.trans (min_le_right _ _)
  have hα_le_200 (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : α_of l i ≤ 1 / 200 := (hα_bd l i).2.2.1
  have hw_le_α8 (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : w_of l ≤ α_of l i / 8 := (hα_bd l i).2.2.2
  have hα16 (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : |α_of l i| ≤ 1 / 16 := by
    rw [abs_of_pos (hα_pos l i)]; linarith [hα_le_200 l i]
  have hw32 (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : w_of l ≤ 1 / 32 := by
    linarith [hw_le_α8 l i, hα_le_200 l i]
  let T_base (l : Qv.Q.S.κ) (i : Fin (n_fib l)) :=
    swarmLiftParTorus Qv hLift l false (hα16 l i) (hw_pos l) (hw32 l i)
  have hTbase_pw : Pairwise (fun p q : Σ l, Fin (n_fib l) =>
      Disjoint ((T_base p.1 p.2).torusMap '' swarmFullThickTorus4D)
        ((T_base q.1 q.2).torusMap '' swarmFullThickTorus4D)) := by
    rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hne
    by_cases hl : l₁ = l₂
    · subst hl
      have hi : i₁ ≠ i₂ := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact swarmLiftParTorus_disjoint_same_label Qv hLift l₁ false false
          (hα_pos l₁ i₁) (hα_le_200 l₁ i₁) (hw_pos l₁) (hw_le_α8 l₁ i₁)
          (hα_pos l₁ i₂) (hα_le_200 l₁ i₂) (hw_pos l₁) (hw_le_α8 l₁ i₂) (hα_sep l₁ i₁ i₂ hlt)
      · exact (swarmLiftParTorus_disjoint_same_label Qv hLift l₁ false false
          (hα_pos l₁ i₂) (hα_le_200 l₁ i₂) (hw_pos l₁) (hw_le_α8 l₁ i₂)
          (hα_pos l₁ i₁) (hα_le_200 l₁ i₁) (hw_pos l₁) (hw_le_α8 l₁ i₁) (hα_sep l₁ i₂ i₁ hgt)).symm
    · exact swarmLiftParTorus_disjoint_diff_label Qv hLift hl false false
        (hα16 l₁ i₁) (hw_pos l₁) (hw32 l₁ i₁) (hα16 l₂ i₂) (hw_pos l₂) (hw32 l₂ i₂)
  have hTbase_lf : LocallyFinite (fun p : Σ l, Fin (n_fib l) =>
      (T_base p.1 p.2).torusMap '' swarmFullThickTorus4D) := by
    intro y
    obtain ⟨U, hU, hfin⟩ := Qv.swarm_corner_balls_lf y
    refine ⟨U, hU, (hfin.sigma (t := fun l => (Set.univ : Set (Fin (n_fib l))))
      (fun _ _ => Set.toFinite _)).subset fun p hp => ⟨?_, mem_univ _⟩⟩
    have hsub : (T_base p.1 p.2).torusMap '' swarmFullThickTorus4D ⊆ (Qv.Q.cornerChart p.1).chart.imgBall :=
      (T_base p.1 p.2).subset_body_union_puncture.trans
        ((union_subset (Qv.Q.body_chart p.1) (Qv.Q.puncture_chart p.1)).trans
          ((Qv.Q.clifford p.1).tubNhd_subset.trans
            ((Qv.Q.cornerChart p.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart p.1).scale_four.le)))
    exact hp.mono (inter_subset_inter_left U hsub)
  have hTbase_cpt (p : Σ l, Fin (n_fib l)) :
      IsCompact ((T_base p.1 p.2).torusMap '' swarmFullThickTorus4D) := by
    have heq : swarmFullThickTorus4D = directV4ThickTorusCut 0 := by
      ext z; constructor
      · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
        exact ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩, ⟨φ, mem_sphere_zero_iff_norm.mpr hφ⟩),
          ⟨v, mem_closedBall_zero_iff.mpr hv⟩), by positivity, rfl⟩
      · exact fun h => directV4ThickTorusCut_subset_full 0 h
    rw [heq]
    exact (isCompact_directV4ThickTorusCut 0).image_of_continuousOn
      ((T_base p.1 p.2).htor_cd.continuousOn.mono
        ((directV4ThickTorusCut_subset_full 0).trans (T_base p.1 p.2).htor_dom_full))
  -- =========================================================================
  -- STEP 2: Route Pairwise Disjoint 2D Smooth Strips in `ball (0 : Euc 2) (1/2)`
  -- =========================================================================
  have hu_inj (k : Qv.Q.S.κ) : Function.Injective (C k).u := by
    intro i j hij; by_contra hne
    have hg := (C k).gap hne
    rw [hij, sub_self, norm_zero] at hg
    linarith [(C k).radiusMax_pos i, (C k).radiusMax_pos j]
  let a_pt (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : Euc 2 := (C l).u (partnerJ l i)
  let b_pt (l : Qv.Q.S.κ) (i : Fin (n_fib l)) : Euc 2 := (z_of l (α_of l i)).1
  let Z_forb (l : Qv.Q.S.κ) : Set (Euc 2) :=
    {(x_l l).1} ∪ ((C l).u '' {j : Fin (C l).g | ∀ i : Fin (n_fib l), j ≠ partnerJ l i})
  have hStrips (l : Qv.Q.S.κ) :=
    directV4_exists_disjoint_2d_strips_in_ball (R := 1 / 2) (by norm_num) (n_fib l)
      (a_pt l) (b_pt l) (Z := Z_forb l)
      ((Set.finite_singleton _).union ((Set.toFinite _).image _))
      (fun i => ⟨mem_ball_zero_iff.mpr (by linarith [(C l).half (partnerJ l i), (C l).radiusMax_pos (partnerJ l i)]),
        mem_ball_zero_iff.mpr ((hz_props l (α_of l i) ⟨hα_pos l i, hα_le_max l i⟩).1.trans (Qv.Q.bandStart_lt_half l))⟩)
      (fun i => by
        have hzp := hz_props l (α_of l i) ⟨hα_pos l i, hα_le_max l i⟩
        constructor
        · rintro (hax | ⟨j, hj, hju⟩)
          · have hclr := (C l).private_hit_clear (x_l l) (hx_eq l) (partnerJ l i)
            change (C l).u (partnerJ l i) = (x_l l).1 at hax
            rw [← hax, sub_self, norm_zero] at hclr; linarith [(C l).radiusMax_pos (partnerJ l i)]
          · exact hj i (hu_inj l hju)
        · rintro (hbx | ⟨j, _, hju⟩)
          · exact hzp.2.1 (Subtype.ext hbx)
          · have hclr := hzp.2.2.1 j
            change (C l).u j = (z_of l (α_of l i)).1 at hju
            rw [← hju, sub_self, norm_zero] at hclr; linarith [(C l).radiusMax_pos j])
      (fun i j hEq => by
        have hclr := (hz_props l (α_of l j) ⟨hα_pos l j, hα_le_max l j⟩).2.2.1 (partnerJ l i)
        change (C l).u (partnerJ l i) = (z_of l (α_of l j)).1 at hEq
        rw [← hEq, sub_self, norm_zero] at hclr; linarith [(C l).radiusMax_pos (partnerJ l i)])
      (fun i j hij => ⟨fun h => hij (hpartnerJ_inj l (hu_inj l h)), fun h => by
        have hαeq := hz_inj l ⟨hα_pos l i, hα_le_max l i⟩ ⟨hα_pos l j, hα_le_max l j⟩ (Subtype.ext h)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · linarith [hα_sep l i j hlt, hw_pos l]
        · linarith [hα_sep l j i hgt, hw_pos l]⟩)
  choose Φ ε_s D_s hε_pos hε_le hΦ_cd hΦ_inv hΦ_a hΦ_b hD_cpt hD_sub hD_Z hD_pw hStrip_int using hStrips
  have hD_only_bad (l : Qv.Q.S.κ) (i : Fin (n_fib l)) (x : ClosedD2) (hxD : x.1 ∈ D_s l i)
      (hxBad : x ∈ Qv.Q.whitneyBad l) : x = swarmDirectV4PuncPt Qv ⟨l, partnerJ l i⟩ := by
    obtain ⟨j, hj⟩ := (C l).hits x hxBad
    have hjeq : j = partnerJ l i := by
      by_contra hne
      by_cases hex : ∃ i' : Fin (n_fib l), j = partnerJ l i'
      · rcases hex with ⟨i', rfl⟩
        have hii' : i ≠ i' := fun h => hne (by rw [h])
        have hmem_i' : x.1 ∈ D_s l i' := by
          rw [hj]; change a_pt l i' ∈ D_s l i'
          rw [← hΦ_a l i']
          exact interior_subset (hStrip_int l i' (WithLp.toLp 2 ![0, 0])
            ⟨by simp; linarith [hε_pos l], by simp; linarith [hε_pos l]⟩ (by simp; linarith [hε_pos l]))
        exact Set.disjoint_left.mp (hD_pw l hii') hxD hmem_i'
      · push Not at hex
        exact Set.disjoint_left.mp (hD_Z l i) hxD (Or.inr ⟨j, hex, hj.symm⟩)
    exact Subtype.ext (hj.trans (congrArg (C l).u hjeq))
  have hD_not_q (l : Qv.Q.S.κ) (i : Fin (n_fib l)) (x : ClosedD2) (hxD : x.1 ∈ D_s l i) :
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l := fun hq => by
    obtain ⟨x_u, hx_ueq, _, _, hx_uniq⟩ := Qv.Q.private_hit_room l
    have hx_eq_xl : x = x_l l := by
      have h1 := congrArg Prod.snd (hx_uniq l x hq)
      have h2 := congrArg Prod.snd (hx_uniq l (x_l l) (hx_eq l))
      exact h1.trans h2.symm
    exact Set.disjoint_left.mp (hD_Z l i) (hx_eq_xl ▸ hxD) (Or.inl rfl)
  have hD_inj (l : Qv.Q.S.κ) (i : Fin (n_fib l)) (x y : ClosedD2) (hx : x.1 ∈ D_s l i) (hy : y.1 ∈ D_s l i)
      (hEq : (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y) : x = y := by
    by_contra hne
    have hxb : x ∈ Qv.Q.whitneyBad l := ⟨l, y, fun h => hne (congrArg Prod.snd h), hEq⟩
    have hyb : y ∈ Qv.Q.whitneyBad l := ⟨l, x, fun h => hne (congrArg Prod.snd h).symm, hEq.symm⟩
    exact hne ((hD_only_bad l i x hx hxb).trans (hD_only_bad l i y hy hyb).symm)
  -- =========================================================================
  -- STEP 3: 4D Strip Charts + Globally Pairwise-Disjoint Strip Neighborhoods `N_strip`
  -- =========================================================================
  have hStripCharts (p : Σ l, Fin (n_fib l)) :=
    directV4_exists_strip_chart Qv p.1 (Φ p.1 p.2) (hΦ_cd p.1 p.2) (hΦ_inv p.1 p.2)
      (hε_pos p.1) (hD_cpt p.1 p.2)
      ((hD_sub p.1 p.2).trans (Metric.ball_subset_ball (by norm_num)))
      (fun s hs0 hs1 => interior_subset (hStrip_int p.1 p.2 s hs0 hs1))
      (hD_inj p.1 p.2)
  choose R_E E_inv hRE_pos hRE_le1 hΩ_open hV_open hE_cd hE_bij hE_inj hEinv_cd hE_left hE_right
    using hStripCharts
  let ArcCore (p : Σ l, Fin (n_fib l)) : Set M :=
    (Qv.Q.S.whitney p.1).core '' {x : ClosedD2 | x.1 ∈ D_s p.1 p.2}
  have hArc_cpt (p : Σ l, Fin (n_fib l)) : IsCompact (ArcCore p) :=
    ((hD_cpt p.1 p.2).isClosed.preimage continuous_subtype_val).isCompact.image
      (Qv.Q.S.whitney p.1).core.continuous
  have hArc_pw : Pairwise (Disjoint on ArcCore) := by
    rintro ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hpair_ne : (l₁, x₁) ≠ (l₂, x₂) := fun h => by
      have hl : l₁ = l₂ := congrArg Prod.fst h; subst hl
      have hx : x₁ = x₂ := congrArg Prod.snd h; subst hx
      exact Set.disjoint_left.mp (hD_pw l₁ (fun hi => hne (by rw [hi]))) hx₁ hx₂
    have hx1_eq := hD_only_bad l₁ i₁ x₁ hx₁ ⟨l₂, x₂, hpair_ne, hEq.symm⟩
    have hx2_eq := hD_only_bad l₂ i₂ x₂ hx₂ ⟨l₁, x₁, fun h => hpair_ne h.symm, hEq⟩
    subst hx1_eq; subst hx2_eq
    have hbad1 : plan.isBad ⟨l₁, partnerJ l₁ i₁⟩ :=
      plan.partner_isBad (src l₁ i₁) (plan.tubed_isBad _ (hsrc_tubed l₁ i₁)) |> fun hb => by
        rwa [hpartner_eq l₁ i₁] at hb
    have hp_eq := plan.partner_unique ⟨l₁, partnerJ l₁ i₁⟩ hbad1 l₂
      (swarmDirectV4PuncPt Qv ⟨l₂, partnerJ l₂ i₂⟩) hpair_ne hEq.symm
    have hsig : (⟨l₂, partnerJ l₂ i₂⟩ : Idx) = plan.partner ⟨l₁, partnerJ l₁ i₁⟩ hbad1 := by
      refine Sigma.ext (congrArg Prod.fst hp_eq) ?_
      have h2 : HEq (swarmDirectV4PuncPt Qv ⟨l₂, partnerJ l₂ i₂⟩)
          (swarmDirectV4PuncPt Qv (plan.partner ⟨l₁, partnerJ l₁ i₁⟩ hbad1)) :=
        heq_of_eq (congrArg Prod.snd hp_eq)
      cases hpm : plan.partner ⟨l₁, partnerJ l₁ i₁⟩ hbad1 with
      | mk m jm =>
        have hlm : l₂ = m := by have := congrArg Prod.fst hp_eq; rwa [hpm] at this
        subst hlm
        have hpt : swarmDirectV4PuncPt Qv ⟨l₂, partnerJ l₂ i₂⟩ = swarmDirectV4PuncPt Qv ⟨l₂, jm⟩ := by
          have := congrArg Prod.snd hp_eq; rwa [hpm] at this
        exact heq_of_eq (hu_inj l₂ (congrArg Subtype.val hpt))
    have htub2 : plan.isTubed ⟨l₂, partnerJ l₂ i₂⟩ := by
      rw [hsig]; exact plan.kept_partner_tubed _ hbad1 (hpartner_kept l₁ i₁)
    exact (plan.partition ⟨l₂, partnerJ l₂ i₂⟩).2 ⟨hpartner_kept l₂ i₂, htub2⟩
  have hArc_lf : LocallyFinite ArcCore := by
    intro y
    obtain ⟨U, hU, hfin⟩ := Qv.Q.S.whitney_lf y
    refine ⟨U, hU, (hfin.sigma (t := fun l => (Set.univ : Set (Fin (n_fib l))))
      (fun _ _ => Set.toFinite _)).subset fun p hp => ⟨?_, mem_univ _⟩⟩
    exact hp.mono (inter_subset_inter_left U ((Set.image_subset_range _ _).trans
      (Qv.Q.S.whitney p.1).range_core_subset))
  have hPiece_le_3 (t : HalfLine) :
      stage4PieceRadius_A3 η t ≤ chainControlRadius (stage4LoopFillRadius_A3 η) 3 (by omega) t :=
    chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η) (by omega) (by omega) (by omega) t
  obtain ⟨N_strip, hNs_cpt, hArc_int, _, hNs_pw, hNs_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r Qv.Q.S.isClosed_obstacleW
      hArc_cpt
      (fun p => (Qv.Q.S.whitney p.1).disjoint_K.mono_left
        ((Set.image_subset_range _ _).trans (Qv.Q.S.whitney p.1).range_core_subset))
      hArc_pw hArc_lf
      (fun p => (hasControlDiameter_mono_radius hPiece_le_3 (Qv.Q.S.whitney_small p.1)).mono
        ((Set.image_subset_range _ _).trans (Qv.Q.S.whitney p.1).range_core_subset))
  -- =========================================================================
  -- STEP 4: Choose `r_H p`, Build `Z_tube p`, Invoke `directV4_exists_single_tube_in_strip`
  -- =========================================================================
  let OpenStrip (p : Σ l, Fin (n_fib l)) : Set (Euc 2) :=
    Φ p.1 p.2 '' {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s p.1)) (1 + ε_s p.1) ∧ |s 1| < ε_s p.1}
  have hOpenStrip_open (p : Σ l, Fin (n_fib l)) : IsOpen (OpenStrip p) := by
    have ho : IsOpen {s : Euc 2 | s 0 ∈ Set.Ioo (-(ε_s p.1)) (1 + ε_s p.1) ∧ |s 1| < ε_s p.1} :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact (Φ p.1 p.2).isOpenMap _ ho
  have hOpenStrip_sub_D (p : Σ l, Fin (n_fib l)) : OpenStrip p ⊆ interior (D_s p.1 p.2) := by
    rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    exact hStrip_int p.1 p.2 s ⟨hs0.1.le, hs0.2.le⟩ hs1.le
  -- Per-torus normal-neck radius `μ_neck q ∈ (0, 1]` keeping `(T_base q) '' {θ=φ=e₀, ‖w‖ ≤ μ_neck q}`
  -- disjoint from every sibling strip core `ArcCore (q.1, i)` (`i ≠ q.2`)!
  have hμ_ex (q : Σ l, Fin (n_fib l)) :
      ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
        ∀ i : Fin (n_fib q.1), i ≠ q.2 → ∀ w : Euc 2, ‖w‖ ≤ μ →
          (T_base q.1 q.2).torusMap (torusThickMap torusBaseE0 torusBaseE0 w) ∉ ArcCore ⟨q.1, i⟩ := by
    let F_sib : Set M := ⋃ i : {i : Fin (n_fib q.1) // i ≠ q.2}, ArcCore ⟨q.1, i.1⟩
    have hFsib_cl : IsClosed F_sib := isClosed_iUnion_of_finite fun i => (hArc_cpt ⟨q.1, i.1⟩).isClosed
    have h0_not : (T_base q.1 q.2).torusMap (torusThickMap torusBaseE0 torusBaseE0 0) ∉ F_sib := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨i, hi⟩, hi_mem⟩
      have hzc : (T_base q.1 q.2).torusMap (torusThickMap torusBaseE0 torusBaseE0 0) =
          (Qv.Q.S.whitney q.1).core (z_of q.1 (α_of q.1 q.2)) :=
        (T_base q.1 q.2).puncture_center_eq.trans
          (hz_props q.1 (α_of q.1 q.2) ⟨hα_pos q.1 q.2, hα_le_max q.1 q.2⟩).2.2.2.symm
      have hz_arc : (Qv.Q.S.whitney q.1).core (z_of q.1 (α_of q.1 q.2)) ∈ ArcCore q := by
        refine ⟨z_of q.1 (α_of q.1 q.2), ?_, rfl⟩
        change b_pt q.1 q.2 ∈ D_s q.1 q.2
        rw [← hΦ_b q.1 q.2]
        exact interior_subset (hStrip_int q.1 q.2 (WithLp.toLp 2 ![1, 0])
          ⟨by simp; linarith [hε_pos q.1], by simp; linarith [hε_pos q.1]⟩
          (by simp; linarith [hε_pos q.1]))
      exact Set.disjoint_left.mp (hArc_pw (show (⟨q.1, i⟩ : Σ l, Fin (n_fib l)) ≠ q from
        fun h => hi (eq_of_heq (Sigma.mk.inj h).2))) hi_mem (hzc ▸ hz_arc)
    let g_v : Euc 2 → M := fun w => (T_base q.1 q.2).torusMap (torusThickMap torusBaseE0 torusBaseE0 w)
    have hch0 : chordS1 0 = torusBaseE0 := by ext j; fin_cases j <;> simp [chordS1, torusBaseE0]
    have hgv_cont : ContinuousAt g_v 0 := by
      have heq : g_v = fun w => (T_base q.1 q.2).torusMap (torusChordMap (euc2ProdToEuc4 (0, w))) := by
        funext w; simp [g_v, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]
      rw [heq]
      have hd1 : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ directV4ChordDom :=
        ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4],
         by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hd2 : torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), 0)) ∈ (T_base q.1 q.2).torusOpenDom :=
        (T_base q.1 q.2).htor_dom_full ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0,
          by simp, by simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]⟩
      exact ContinuousAt.comp (g := (T_base q.1 q.2).torusMap)
        ((T_base q.1 q.2).htor_cd.continuousOn.continuousAt ((T_base q.1 q.2).htor_open.mem_nhds hd2))
        ((directV4_contDiffOn_chordMap.continuousOn.continuousAt (isOpen_directV4ChordDom.mem_nhds hd1)).comp
          (contDiff_euc2ProdToEuc4.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
    obtain ⟨r_μ, hrμ0, hrμ_sub⟩ := Metric.mem_nhds_iff.mp
      (hgv_cont.preimage_mem_nhds (hFsib_cl.isOpen_compl.mem_nhds h0_not))
    refine ⟨min 1 (r_μ / 2), lt_min zero_lt_one (half_pos hrμ0), min_le_left _ _,
      fun i hi w hw hmem => hrμ_sub (mem_ball_zero_iff.mpr (by linarith [min_le_right 1 (r_μ / 2)]))
        (mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩)⟩
  choose μ_neck hμ_pos hμ_le1 hμ_disj using hμ_ex
  have hrH_ex (p : Σ l, Fin (n_fib l)) :
      ∃ r_H : ℝ, 0 < r_H ∧ r_H ≤ 1 / 2 ∧
        r_H ≤ (C (src p.1 p.2).1).radiusMax (src p.1 p.2).2 ∧
        (∀ hkl : (src p.1 p.2).1 = p.1,
          Disjoint (Metric.ball ((C (src p.1 p.2).1).u (src p.1 p.2).2) r_H) (D_s p.1 p.2)) ∧
        MapsTo (fun z : Euc4 => (Qv.Q.S.whitney (src p.1 p.2).1).extMap
          (euc2ProdToEuc4 ((C (src p.1 p.2).1).u (src p.1 p.2).2 + (euc4ToEuc2Prod z).1,
            (euc4ToEuc2Prod z).2)))
          (Metric.ball (0 : Euc4) r_H) (directV4StripMap Qv p.1 (Φ p.1 p.2) '' directV4StripDom (ε_s p.1) (R_E p)) ∧
        MapsTo (fun z : Euc4 => (T_base p.1 p.2).torusMap
          (torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2))))
          (Metric.ball (0 : Euc4) r_H) (directV4StripMap Qv p.1 (Φ p.1 p.2) '' directV4StripDom (ε_s p.1) (R_E p)) := by
    let k := (src p.1 p.2).1
    let js := (src p.1 p.2).2
    let gs : Euc4 → M := fun z => (Qv.Q.S.whitney k).extMap
      (euc2ProdToEuc4 ((C k).u js + (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
    let ge : Euc4 → M := fun z => (T_base p.1 p.2).torusMap
      (torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2)))
    have h0_sp : (euc4ToEuc2Prod 0).1 = 0 ∧ (euc4ToEuc2Prod 0).2 = 0 :=
      ⟨by ext i; fin_cases i <;> simp [euc4ToEuc2Prod], by ext i; fin_cases i <;> simp [euc4ToEuc2Prod]⟩
    have hgs0_mem : gs 0 ∈ directV4StripMap Qv p.1 (Φ p.1 p.2) '' directV4StripDom (ε_s p.1) (R_E p) := by
      refine ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0]),
        ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hRE_pos p],
         ⟨by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hε_pos p.1],
          by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hε_pos p.1]⟩,
         by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hε_pos p.1]⟩, ?_⟩
      change (Qv.Q.S.whitney p.1).extMap (euc2ProdToEuc4 (Φ p.1 p.2 (euc4SndCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0]))),
        euc4FstCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0])))) = gs 0
      simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_comp', Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply, LinearMap.fst_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_a p.1 p.2]
      dsimp only [gs]; rw [h0_sp.1, h0_sp.2, add_zero]
      have h1 := (Qv.Q.S.whitney p.1).extMap_eq (swarmDirectV4PuncPt Qv ⟨p.1, partnerJ p.1 p.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 := (Qv.Q.S.whitney k).extMap_eq (swarmDirectV4PuncPt Qv ⟨k, js⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)
      exact h1.trans ((hpartner_hit p.1 p.2).symm.trans h2.symm)
    have hge0_mem : ge 0 ∈ directV4StripMap Qv p.1 (Φ p.1 p.2) '' directV4StripDom (ε_s p.1) (R_E p) := by
      refine ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]),
        ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hRE_pos p],
         ⟨by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hε_pos p.1],
          by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hε_pos p.1]⟩,
         by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hε_pos p.1]⟩, ?_⟩
      change (Qv.Q.S.whitney p.1).extMap (euc2ProdToEuc4 (Φ p.1 p.2 (euc4SndCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]))),
        euc4FstCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])))) = ge 0
      simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_comp', Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply, LinearMap.fst_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_b p.1 p.2]
      have hch0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      dsimp only [ge]; rw [h0_sp.1, h0_sp.2, map_zero]
      have htc : torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), 0)) = torusThickMap torusBaseE0 torusBaseE0 0 := by
        simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]
      rw [htc, (T_base p.1 p.2).puncture_center_eq]
      exact ((Qv.Q.S.whitney p.1).extMap_eq (z_of p.1 (α_of p.1 p.2), ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        (hz_props p.1 (α_of p.1 p.2) ⟨hα_pos p.1 p.2, hα_le_max p.1 p.2⟩).2.2.2
    have hgs_cont : Continuous gs :=
      (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp
        (contDiff_euc2ProdToEuc4.continuous.comp ((continuous_const.add euc4FstCLM.continuous).prodMk euc4SndCLM.continuous))
    have hge_cont : ContinuousAt ge 0 := by
      let refl := fun z : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2)
      have hrefl_cont : Continuous refl :=
        contDiff_euc2ProdToEuc4.continuous.comp (euc4FstCLM.continuous.prodMk ((tgReflX2D false).continuous.comp euc4SndCLM.continuous))
      have hr0_dom : refl 0 ∈ directV4ChordDom := by
        dsimp only [refl]; rw [h0_sp.1, h0_sp.2, map_zero]
        exact ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4], by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hch0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
      have hcr0_dom : torusChordMap (refl 0) ∈ (T_base p.1 p.2).torusOpenDom := by
        apply (T_base p.1 p.2).htor_dom_full
        dsimp only [refl]; rw [h0_sp.1, h0_sp.2, map_zero]
        exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp,
          by simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]⟩
      exact ContinuousAt.comp (g := (T_base p.1 p.2).torusMap) (f := fun z => torusChordMap (refl z))
        ((T_base p.1 p.2).htor_cd.continuousOn.continuousAt ((T_base p.1 p.2).htor_open.mem_nhds hcr0_dom))
        ((directV4_contDiffOn_chordMap.continuousOn.continuousAt (isOpen_directV4ChordDom.mem_nhds hr0_dom)).comp
          hrefl_cont.continuousAt)
    obtain ⟨rs, hrs0, hrs_sub⟩ := Metric.mem_nhds_iff.mp
      (hgs_cont.continuousAt.preimage_mem_nhds ((hV_open p).mem_nhds hgs0_mem))
    obtain ⟨re, hre0, hre_sub⟩ := Metric.mem_nhds_iff.mp
      (hge_cont.preimage_mem_nhds ((hV_open p).mem_nhds hge0_mem))
    have hrself_ex : ∃ r_self : ℝ, 0 < r_self ∧
        (∀ hkl : k = p.1, Disjoint (Metric.ball ((C k).u js) r_self) (D_s p.1 p.2)) := by
      by_cases hkl : k = p.1
      · have hnot : (C k).u js ∉ D_s p.1 p.2 := by
          intro hmem
          have hjs_forb : (C k).u js ∈ Z_forb p.1 := by
            right
            refine ⟨hkl ▸ js, fun i' hi' => ?_, by cases hkl; rfl⟩
            have hkp := hpartner_kept p.1 i'
            have htb := hsrc_tubed p.1 p.2
            have hsame_idx : (⟨p.1, partnerJ p.1 i'⟩ : Idx) = ⟨k, js⟩ := by
              rw [← hi']; cases hkl; rfl
            rw [hsame_idx] at hkp
            exact (plan.partition ⟨k, js⟩).2 ⟨hkp, htb⟩
          exact Set.disjoint_left.mp (hD_Z p.1 p.2) hmem hjs_forb
        obtain ⟨rsf, hrsf0, hrsf_sub⟩ := Metric.mem_nhds_iff.mp
          ((hD_cpt p.1 p.2).isClosed.isOpen_compl.mem_nhds hnot)
        exact ⟨rsf, hrsf0, fun _ => Set.disjoint_left.mpr fun _ hx hD => hrsf_sub hx hD⟩
      · exact ⟨1, zero_lt_one, fun h => (hkl h).elim⟩
    obtain ⟨r_self, hrself0, hrself_disj⟩ := hrself_ex
    let r_H := min (min (1 / 2) ((C k).radiusMax js)) (min r_self (min rs re))
    refine ⟨r_H,
      lt_min (lt_min (by norm_num) ((C k).radiusMax_pos js)) (lt_min hrself0 (lt_min hrs0 hre0)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      fun hkl => (hrself_disj hkl).mono_left
        (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))),
      fun z hz => hrs_sub (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hz),
      fun z hz => hre_sub (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hz)⟩
  choose r_H hrH_pos hrH_half hrH_rmax hrH_self hrH_smaps hrH_emaps using hrH_ex
  -- Closed far-Whitney piece for tube `p` on label `m`:
  let PieceC (p : Σ l, Fin (n_fib l)) (m : Qv.Q.S.κ) : Set ClosedD2 :=
    {x : ClosedD2 |
      (m = (src p.1 p.2).1 → r_H p / 2 ≤ ‖(x : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖) ∧
      (m = p.1 → x.1 ∉ OpenStrip p)}
  have hPieceC_cl (p : Σ l, Fin (n_fib l)) (m : Qv.Q.S.κ) : IsClosed (PieceC p m) := by
    refine IsClosed.inter ?_ ?_
    · by_cases hm : m = (src p.1 p.2).1
      · have heq : {x : ClosedD2 | m = (src p.1 p.2).1 →
            r_H p / 2 ≤ ‖(x : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖} =
            {x : ClosedD2 | r_H p / 2 ≤ ‖(x : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖} := by
          ext x; simp [hm]
        rw [heq]; exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      · have heq : {x : ClosedD2 | m = (src p.1 p.2).1 →
            r_H p / 2 ≤ ‖(x : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖} = Set.univ := by
          ext x; simp [hm]
        rw [heq]; exact isClosed_univ
    · by_cases hm : m = p.1
      · have heq : {x : ClosedD2 | m = p.1 → x.1 ∉ OpenStrip p} =
            Subtype.val ⁻¹' (OpenStrip p)ᶜ := by ext x; simp [hm]
        rw [heq]; exact (hOpenStrip_open p).isClosed_compl.preimage continuous_subtype_val
      · have heq : {x : ClosedD2 | m = p.1 → x.1 ∉ OpenStrip p} = Set.univ := by ext x; simp [hm]
        rw [heq]; exact isClosed_univ
  -- Closed ambient obstacle `Z_tube p` for tube `p`:
  let Z_tube (p : Σ l, Fin (n_fib l)) : Set M :=
    (interior (N_strip p))ᶜ ∪
    stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
    directV4AllCapsUnion Qv ∪
    Z_extra ∪
    (⋃ q : {q : Σ l, Fin (n_fib l) // q ≠ p},
      (T_base q.1.1 q.1.2).torusMap '' directV4ThickTorusThinNeck (μ_neck q.1)) ∪
    ((T_base p.1 p.2).torusMap '' directV4ThickTorusCut (r_H p / 2)) ∪
    (⋃ m : Qv.Q.S.κ, (Qv.Q.S.whitney m).core '' PieceC p m)
  have hZtube_cl (p : Σ l, Fin (n_fib l)) : IsClosed (Z_tube p) := by
    refine (((((((isOpen_interior.isClosed_compl.union Qv.Q.S.isClosed_obstacleW).union
      (isClosed_directV4AllCollars Qv)).union (isClosed_directV4AllCapsUnion Qv)).union
      hZext_cl).union ?_).union ?_).union ?_)
    · exact ((hTbase_lf.subset fun q =>
          Set.image_mono (directV4ThickTorusThinNeck_subset_full (hμ_le1 q))).comp_injective
          Subtype.val_injective).isClosed_iUnion
        fun q => ((isCompact_directV4ThickTorusThinNeck (hμ_le1 q.1)).image_of_continuousOn
          ((T_base q.1.1 q.1.2).htor_cd.continuousOn.mono
            ((directV4ThickTorusThinNeck_subset_full (hμ_le1 q.1)).trans
              (T_base q.1.1 q.1.2).htor_dom_full))).isClosed
    · exact ((isCompact_directV4ThickTorusCut (r_H p / 2)).image_of_continuousOn
        ((T_base p.1 p.2).htor_cd.continuousOn.mono
          ((directV4ThickTorusCut_subset_full _).trans (T_base p.1 p.2).htor_dom_full))).isClosed
    · exact (Qv.Q.S.whitney_lf.subset fun m => (Set.image_subset_range _ _).trans
        (Qv.Q.S.whitney m).range_core_subset).isClosed_iUnion
        fun m => ((hPieceC_cl p m).isCompact.image (Qv.Q.S.whitney m).core.continuous).isClosed
  have hBuildTube (p : Σ l, Fin (n_fib l)) :
      Nonempty (DirectV4SingleTubeData Qv hLift p.1 (src p.1 p.2).1 (src p.1 p.2).2
        (α_of p.1 p.2) (w_of p.1) (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2)
        (Φ p.1 p.2) (ε_s p.1) (R_E p) (r_H p) (Z_tube p)) := by
    let l := p.1; let i := p.2
    let k := (src l i).1; let js := (src l i).2
    have hStrip_in_d2 : ∀ s : Euc 2, s 0 ∈ Set.Icc (-(ε_s l)) (1 + ε_s l) → |s 1| ≤ ε_s l →
        ‖Φ l i s‖ < 1 / 2 := fun s hs0 hs1 =>
      mem_ball_zero_iff.mp (hD_sub l i (interior_subset (hStrip_int l i s hs0 hs1)))
    have hStart_hit : (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((C k).u js, 0)) =
        directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0])) := by
      change _ = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ l i (euc4SndCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0]))),
        euc4FstCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0]))))
      simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_comp', Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply, LinearMap.fst_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_a l i]
      exact ((Qv.Q.S.whitney k).extMap_eq (swarmDirectV4PuncPt Qv ⟨k, js⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
        ((hpartner_hit l i).trans
          ((Qv.Q.S.whitney l).extMap_eq (swarmDirectV4PuncPt Qv ⟨l, partnerJ l i⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
    have hEnd_hit : (T_base l i).torusMap (torusThickMap torusBaseE0 torusBaseE0 0) =
        directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])) := by
      change _ = (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ l i (euc4SndCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]))),
        euc4FstCLM (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0]))))
      simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_comp', Function.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply, LinearMap.fst_apply,
        euc4ToEuc2Prod_euc2ProdToEuc4, hΦ_b l i]
      rw [(T_base l i).puncture_center_eq]
      exact ((hz_props l (α_of l i) ⟨hα_pos l i, hα_le_max l i⟩).2.2.2.symm).trans
        ((Qv.Q.S.whitney l).extMap_eq (z_of l (α_of l i), ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hE0_eq : (fun s : Euc 2 => directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, s))) =
        discCoreMap4D (Qv.Q.S.whitney l) ∘ (Φ l i) := by
      funext s; simp [directV4StripMap, discCoreMap4D, euc4SndCLM, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hCore_cd (m : Qv.Q.S.κ) : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney m)) :=
      (Qv.Q.S.whitney m).contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hStart_tr : IsManifoldTransverseAt 4
        (fun s : Euc 2 => directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, s)))
        (fun u : Euc 2 => (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((C k).u js + u, 0)))
        (WithLp.toLp 2 ![0, 0]) 0 := by
      rw [hE0_eq]
      have hsh_eq : (fun u : Euc 2 => (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((C k).u js + u, 0))) =
          discCoreMap4D (Qv.Q.S.whitney k) ∘ (fun u => (C k).u js + u) := rfl
      rw [hsh_eq]
      have hne_pt : (l, swarmDirectV4PuncPt Qv ⟨l, partnerJ l i⟩) ≠ (k, swarmDirectV4PuncPt Qv ⟨k, js⟩) := by
        intro heq
        have hlk : l = k := congrArg Prod.fst heq; subst hlk
        have hj : partnerJ l i = js := hu_inj l (congrArg Subtype.val (congrArg Prod.snd heq))
        have hke := hpartner_kept l i; rw [hj] at hke
        exact (plan.partition ⟨l, js⟩).2 ⟨hke, hsrc_tubed l i⟩
      have htr0 := Qv.crossGeneric_v4.1 l k (swarmDirectV4PuncPt Qv ⟨l, partnerJ l i⟩)
        (swarmDirectV4PuncPt Qv ⟨k, js⟩) hne_pt
      have hsh_fd : fderiv ℝ (fun u : Euc 2 => (C k).u js + u) 0 = ContinuousLinearMap.id ℝ (Euc 2) :=
        ((hasFDerivAt_id (0 : Euc 2)).const_add ((C k).u js)).fderiv
      exact directV4_transverse_reparam (hCore_cd l).contMDiffAt (hCore_cd k).contMDiffAt
        ((hΦ_cd l i).differentiable (by simp) _) (differentiableAt_id.const_add _)
        (directV4_diffeo2D_surj_fderiv (Φ l i) (hΦ_cd l i) (hΦ_inv l i) _)
        (by rw [hsh_fd]; exact Function.surjective_id)
        (by rw [hΦ_a l i, add_zero]; exact htr0)
    have hEnd_tr : IsManifoldTransverseAt 4
        (fun s : Euc 2 => directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, s)))
        (fun u : Euc 2 => (T_base l i).torusMap (torusChordMap (euc2ProdToEuc4 (u, 0))))
        (WithLp.toLp 2 ![1, 0]) 0 := by
      rw [hE0_eq]
      have htr0 := directV4_parTorus_transverse_own_whitney Qv hLift l false (hα16 l i) (hw_pos l) (hw32 l i)
        (z_of l (α_of l i))
        (((hz_props l (α_of l i) ⟨hα_pos l i, hα_le_max l i⟩).1.trans (Qv.Q.bandStart_lt_half l)).trans (by norm_num))
        ((hz_props l (α_of l i) ⟨hα_pos l i, hα_le_max l i⟩).2.2.2.trans (T_base l i).puncture_center_eq.symm)
      have hβ_cd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun u : Euc 2 => (T_base l i).torusMap (torusChordMap (euc2ProdToEuc4 (u, 0)))) 0 := by
        have hch0 : chordS1 0 = torusBaseE0 := by ext j; fin_cases j <;> simp [chordS1, torusBaseE0]
        have hd1 : euc2ProdToEuc4 ((0 : Euc 2), 0) ∈ directV4ChordDom :=
          ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4], by simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
        have hd2 : torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), 0)) ∈ (T_base l i).torusOpenDom :=
          (T_base l i).htor_dom_full ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0,
            by simp, by simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]⟩
        exact ((T_base l i).htor_cd.contMDiffAt ((T_base l i).htor_open.mem_nhds hd2)).comp (0 : Euc 2)
          ((directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds hd1)).comp (0 : Euc 2)
            (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt).contMDiffAt
      exact directV4_transverse_reparam (ψ := id) (hCore_cd l).contMDiffAt hβ_cd
        ((hΦ_cd l i).differentiable (by simp) _) differentiableAt_id
        (directV4_diffeo2D_surj_fderiv (Φ l i) (hΦ_cd l i) (hΦ_inv l i) _)
        (by rw [fderiv_id]; exact Function.surjective_id)
        (by rw [hΦ_b l i]; exact htr0)
    have hStart_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H p →
        ∀ s : Euc 2, s 0 ∈ Set.Ioo (-(ε_s l)) (1 + ε_s l) → |s 1| < ε_s l →
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 ((C k).u js + u, 0)) ≠
          directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, s)) := fun u hu0 hur s hs0 hs1 hy => by
      have hxn : ‖(C k).u js + u‖ < 1 / 2 := by
        have ht := norm_add_le ((C k).u js) u
        linarith [hrH_rmax p, (C k).half js]
      let xd : ClosedD2 := ⟨(C k).u js + u, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hyn : ‖Φ l i s‖ < 1 / 2 := hStrip_in_d2 s ⟨hs0.1.le, hs0.2.le⟩ hs1.le
      let y : ClosedD2 := ⟨Φ l i s, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hy_D : y.1 ∈ D_s l i := interior_subset (hStrip_int l i s ⟨hs0.1.le, hs0.2.le⟩ hs1.le)
      have hstrip_core : directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, s)) =
          (Qv.Q.S.whitney l).core y := by
        change (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ l i (euc4SndCLM (euc2ProdToEuc4 (0, s))),
          euc4FstCLM (euc2ProdToEuc4 (0, s)))) = _
        simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_comp', Function.comp_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply, LinearMap.fst_apply,
          euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (Qv.Q.S.whitney l).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hcore_x : (Qv.Q.S.whitney k).core xd = (Qv.Q.S.whitney l).core y :=
        ((Qv.Q.S.whitney k).extMap_eq (xd, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans
          (hy.trans hstrip_core)
      by_cases hsame : (k, xd) = (l, y)
      · have hkl : k = l := congrArg Prod.fst hsame
        have hxy : xd.1 = y.1 := congrArg Subtype.val (congrArg Prod.snd hsame)
        have hball : xd.1 ∈ Metric.ball ((C k).u js) (r_H p) := by
          rw [Metric.mem_ball, dist_eq_norm]
          simpa [xd] using hur
        exact Set.disjoint_left.mp (hrH_self p hkl) hball (hxy ▸ hy_D)
      · have hxb : xd ∈ Qv.Q.whitneyBad k := ⟨l, y, hsame, hcore_x⟩
        obtain ⟨j', hj'⟩ := (C k).hits xd hxb
        by_cases hjj : j' = js
        · subst hjj
          have hu_eq : u = 0 := by
            have : (C k).u j' + u = (C k).u j' := hj'
            simpa using this
          rw [hu_eq, norm_zero] at hu0; exact lt_irrefl _ hu0
        · have hg := (C k).gap hjj
          have hsub : (C k).u j' - (C k).u js = u := by
            change (C k).u js + u = (C k).u j' at hj'; rw [← hj']; abel
          rw [hsub] at hg; linarith [hrH_rmax p, (C k).radiusMax_pos j']
    exact directV4_exists_single_tube_in_strip Qv hLift l k js (hα16 l i) (hw_pos l) (hw32 l i)
      (Φ l i) (hε_pos l) (hRE_pos p) (hΩ_open p) (hV_open p) (hE_cd p) (hEinv_cd p)
      (hE_left p) (hE_right p) (hrH_pos p) (hrH_half p) hStart_hit hEnd_hit hStart_tr hEnd_tr
      (hrH_smaps p) (hrH_emaps p) hStart_axis
      (fun s hs0 hs1 => (hStrip_in_d2 s hs0 hs1).le.trans (by norm_num))
      (hZtube_cl p)
      (fun s hs0 hs1 hz => by
        have hsn := hStrip_in_d2 s ⟨by linarith [hs0.1, hε_pos l], by linarith [hs0.2, hε_pos l]⟩
          (by linarith [hs1, hε_pos l])
        let xd : ClosedD2 := ⟨Φ l i s, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have hxd_D : xd.1 ∈ D_s l i := interior_subset (hStrip_int l i s
          ⟨by linarith [hs0.1, hε_pos l], by linarith [hs0.2, hε_pos l]⟩ (by linarith [hs1, hε_pos l]))
        have hxd_OS : xd.1 ∈ OpenStrip p := ⟨s, ⟨⟨by linarith [hs0.1, hε_pos l],
          by linarith [hs0.2, hε_pos l]⟩, by linarith [hs1, hε_pos l]⟩, rfl⟩
        have heq : directV4StripMap Qv l (Φ l i) (euc2ProdToEuc4 (0, s)) = (Qv.Q.S.whitney l).core xd := by
          change (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ l i (euc4SndCLM (euc2ProdToEuc4 (0, s))),
            euc4FstCLM (euc2ProdToEuc4 (0, s)))) = _
          simp only [euc4SndCLM, euc4FstCLM, ContinuousLinearMap.coe_comp', Function.comp_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.snd_apply, LinearMap.fst_apply,
            euc4ToEuc2Prod_euc2ProdToEuc4]
          exact (Qv.Q.S.whitney l).extMap_eq (xd, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [heq] at hz
        rcases hz with (((((((hN | hK) | hCol) | hCap) | hExt) | hOthT) | hOwnT) | hFarW)
        · exact hN (hArc_int p ⟨xd, hxd_D, rfl⟩)
        · exact Set.disjoint_left.mp (Qv.Q.S.whitney l).disjoint_K
            ((Qv.Q.S.whitney l).range_core_subset ⟨xd, rfl⟩) hK
        · rcases mem_iUnion.mp hCol with ⟨m, hm⟩
          exact directV4_whitney_central_avoids_all_collars Qv l xd hsn m hm
        · exact Set.disjoint_left.mp (directV4_allCaps_disjoint_whitney_core Qv l) ⟨xd, rfl⟩ hCap
        · exact hZext_disj l xd hsn (hD_not_q l i xd hxd_D) hExt
        · rcases mem_iUnion.mp hOthT with ⟨⟨⟨l', i'⟩, hqp⟩, z, hz_thin, hEqT⟩
          rcases hz_thin with hz_cut | ⟨⟨q', w'⟩, ⟨hq', hw'⟩, rfl⟩
          · exact Set.disjoint_left.mp (directV4_parTorus_cut_disjoint_whitney Qv hLift l' false
              (hα16 l' i') (hw_pos l') (hw32 l' i') (by norm_num) l) ⟨z, hz_cut, hEqT⟩ ⟨xd, rfl⟩
          · have hqn' : ‖q'‖ ≤ 7 / 16 := mem_closedBall_zero_iff.mp hq'
            have hwn' : ‖w'‖ ≤ μ_neck ⟨l', i'⟩ := mem_closedBall_zero_iff.mp hw'
            have hq0' : |q' 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 0).trans hqn').trans (by norm_num)
            have hq1' : |q' 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q' 1).trans hqn').trans (by norm_num)
            by_cases hq0 : q' = 0
            · subst hq0
              have hch0 : chordS1 0 = torusBaseE0 := by ext m; fin_cases m <;> simp [chordS1, torusBaseE0]
              have htc : torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), w')) =
                  torusThickMap torusBaseE0 torusBaseE0 w' := by
                simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]
              rw [htc] at hEqT
              by_cases hll' : l' = l
              · subst hll'
                have hii' : i ≠ i' := fun h => hqp (by rw [h])
                exact hμ_disj ⟨l', i'⟩ i hii' w' hwn' (hEqT ▸ ⟨xd, hxd_D, rfl⟩)
              · exact Set.disjoint_left.mp ((T_base l' i').disjoint_foreign_whitney l (Ne.symm hll'))
                  ⟨_, ⟨torusBaseE0, torusBaseE0, w', norm_torusBaseE0, norm_torusBaseE0,
                    hwn'.trans (hμ_le1 ⟨l', i'⟩), rfl⟩, rfl⟩
                  (hEqT ▸ ⟨xd, rfl⟩)
            · have hne : chordS1 (q' 0) ≠ torusBaseE0 ∨ chordS1 (q' 1) ≠ torusBaseE0 := by
                by_contra hall; push Not at hall
                have h0sq := norm_sq_chordS1_sub_e0 hq0'
                have h1sq := norm_sq_chordS1_sub_e0 hq1'
                rw [hall.1, sub_self, norm_zero, zero_pow two_ne_zero] at h0sq
                rw [hall.2, sub_self, norm_zero, zero_pow two_ne_zero] at h1sq
                have hqsq : ‖q'‖ ^ 2 = 0 := by
                  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                  simp only [Real.norm_eq_abs, sq_abs]; linarith
                exact hq0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hqsq))
              exact directV4_parTorus_punctured_disjoint_all_whitney Qv hLift l' false
                (hα16 l' i') (hw_pos l') (hw32 l' i') (norm_chordS1 hq0') (norm_chordS1 hq1')
                (hwn'.trans (hμ_le1 ⟨l', i'⟩)) hne l
                (by rw [← hEqT]; simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4])
        · exact Set.disjoint_left.mp (directV4_parTorus_cut_disjoint_whitney Qv hLift l false
            (hα16 l i) (hw_pos l) (hw32 l i) (half_pos (hrH_pos p)) l) hOwnT ⟨xd, rfl⟩
        · rcases mem_iUnion.mp hFarW with ⟨m, y, hyP, hEqW⟩
          by_cases hml : m = l ∧ y = xd
          · exact hyP.2 hml.1 (hml.2 ▸ hxd_OS)
          · have hpair_ne : (l, xd) ≠ (m, y) := fun h => hml ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
            have hxd_eq := hD_only_bad l i xd hxd_D ⟨m, y, hpair_ne, hEqW.symm⟩
            have hbad_p : plan.isBad ⟨l, partnerJ l i⟩ := by
              have := plan.partner_isBad (src l i) (plan.tubed_isBad _ (hsrc_tubed l i))
              rwa [hpartner_eq l i] at this
            have hmy := plan.partner_unique ⟨l, partnerJ l i⟩ hbad_p m y
              (by rwa [← hxd_eq]) (by rwa [← hxd_eq]; exact hEqW.symm)
            have hpinv : plan.partner ⟨l, partnerJ l i⟩ hbad_p = src l i := by
              have := plan.partner_invol (src l i) (plan.tubed_isBad _ (hsrc_tubed l i))
              rw [← this]
              exact congrArg (fun q : {a // plan.isBad a} => plan.partner q.1 q.2)
                (Subtype.ext (hpartner_eq l i).symm)
            rw [hpinv] at hmy
            have hmk : m = k := congrArg Prod.fst hmy
            have hy_eq : y = swarmDirectV4PuncPt Qv ⟨k, js⟩ := congrArg Prod.snd hmy
            have hge := hyP.1 hmk
            rw [hy_eq] at hge
            change r_H p / 2 ≤ ‖(C k).u js - (C k).u js‖ at hge
            rw [sub_self, norm_zero] at hge; linarith [hrH_pos p])
  -- Extract single-tube data `td p` and decompose `htd_disj_Z p`:
  let td (p : Σ l, Fin (n_fib l)) := Classical.choice (hBuildTube p)
  have htd_disj_Z (p : Σ l, Fin (n_fib l)) : Disjoint (td p).tubeCompact (Z_tube p) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩ hz
    exact (td p).hBox_disj_Z z (by linarith) (by linarith) (by linarith) hz
  have htd_in_Ns (p : Σ l, Fin (n_fib l)) : (td p).tubeCompact ⊆ interior (N_strip p) :=
    Set.disjoint_compl_right_iff_subset.mp
      ((htd_disj_Z p).mono_right (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left)))))))
  have htd_pw : Pairwise (Disjoint on fun p => (td p).tubeCompact) := fun p q hpq =>
    (hNs_pw hpq).mono ((htd_in_Ns p).trans interior_subset) ((htd_in_Ns q).trans interior_subset)
  have htd_lf : LocallyFinite (fun p => (td p).tubeCompact) :=
    hNs_lf.subset fun p => (htd_in_Ns p).trans interior_subset
  have htd_disj_K (p : Σ l, Fin (n_fib l)) :
      Disjoint (td p).tubeCompact (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (htd_disj_Z p).mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left))))))
  have htd_disj_collar (p : Σ l, Fin (n_fib l)) (m : Qv.Q.S.κ) :
      Disjoint (td p).tubeCompact (Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    (htd_disj_Z p).mono_right ((subset_iUnion _ m).trans (subset_union_right.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left))))))
  have htd_disj_caps (p : Σ l, Fin (n_fib l)) :
      Disjoint (td p).tubeCompact (directV4AllCapsUnion Qv) :=
    (htd_disj_Z p).mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  have htd_disj_extra (p : Σ l, Fin (n_fib l)) : Disjoint (td p).tubeCompact Z_extra :=
    (htd_disj_Z p).mono_right (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans subset_union_left)))
  have htd_disj_othT {p q : Σ l, Fin (n_fib l)} (hqp : q ≠ p) :
      Disjoint (td p).tubeCompact
        ((T_base q.1 q.2).torusMap '' directV4ThickTorusThinNeck (μ_neck q)) :=
    (htd_disj_Z p).mono_right ((subset_iUnion
      (fun q' : {q' : Σ l, Fin (n_fib l) // q' ≠ p} =>
        (T_base q'.1.1 q'.1.2).torusMap '' directV4ThickTorusThinNeck (μ_neck q'.1))
      ⟨q, hqp⟩).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  have htd_disj_piece (p : Σ l, Fin (n_fib l)) (m : Qv.Q.S.κ) :
      Disjoint (td p).tubeCompact ((Qv.Q.S.whitney m).core '' PieceC p m) :=
    (htd_disj_Z p).mono_right ((subset_iUnion _ m).trans subset_union_right)
  -- Canonical inverse of `src : (Σ l, Fin (n_fib l)) → Idx` on `plan.isTubed`:
  let tubedIdx (a : Idx) (ha : plan.isTubed a) : Σ l, Fin (n_fib l) :=
    ⟨(plan.partner a (plan.tubed_isBad a ha)).1, (e_fib _).symm ⟨a, ha, rfl⟩⟩
  have htubedIdx_src (a : Idx) (ha : plan.isTubed a) :
      src (tubedIdx a ha).1 (tubedIdx a ha).2 = a :=
    congrArg Subtype.val ((e_fib _).apply_symm_apply ⟨a, ha, rfl⟩)
  have htubedIdx_eq (p : Σ l, Fin (n_fib l)) :
      tubedIdx (src p.1 p.2) (hsrc_tubed p.1 p.2) = p :=
    hsrc_global_inj (htubedIdx_src _ _)
  -- =========================================================================
  -- STEP 5: Choose Puncture Radii `δ k : (C k).Sizes`
  -- =========================================================================
  have hkpRad_ex (k : Qv.Q.S.κ) (i : Fin (n_fib k)) :
      ∃ r_kp : ℝ, 0 < r_kp ∧ r_kp ≤ (C k).radiusMax (partnerJ k i) ∧
        Metric.closedBall ((C k).u (partnerJ k i)) r_kp ⊆ OpenStrip ⟨k, i⟩ := by
    have hmem : (C k).u (partnerJ k i) ∈ OpenStrip ⟨k, i⟩ :=
      ⟨WithLp.toLp 2 ![0, 0],
        ⟨⟨by simp; linarith [hε_pos k], by simp; linarith [hε_pos k]⟩,
         by simp; linarith [hε_pos k]⟩, hΦ_a k i⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.mem_nhds_iff.mp ((hOpenStrip_open ⟨k, i⟩).mem_nhds hmem)
    exact ⟨min ((C k).radiusMax (partnerJ k i)) (r0 / 2),
      lt_min ((C k).radiusMax_pos _) (half_pos hr0), min_le_left _ _,
      (Metric.closedBall_subset_ball (by linarith [min_le_right ((C k).radiusMax (partnerJ k i)) (r0 / 2)])).trans hr0_sub⟩
  choose r_kp hrkp_pos hrkp_le hrkp_sub using hkpRad_ex
  let δ_val (k : Qv.Q.S.κ) (j : Fin (C k).g) : ℝ :=
    if ht : plan.isTubed ⟨k, j⟩ then (td (tubedIdx ⟨k, j⟩ ht)).r_i
    else if hk : ∃ i : Fin (n_fib k), partnerJ k i = j then r_kp k hk.choose
    else (C k).radiusMax j
  have hδ_ok (k : Qv.Q.S.κ) (j : Fin (C k).g) : 0 < δ_val k j ∧ δ_val k j ≤ (C k).radiusMax j := by
    dsimp only [δ_val]
    split_ifs with ht hk
    · let p := tubedIdx ⟨k, j⟩ ht
      have hsr : src p.1 p.2 = ⟨k, j⟩ := htubedIdx_src ⟨k, j⟩ ht
      have hrm : (C (src p.1 p.2).1).radiusMax (src p.1 p.2).2 = (C k).radiusMax j := by
        cases hsrc_eq : src p.1 p.2 with
        | mk k0 j0 => rw [hsrc_eq] at hsr; cases hsr; rfl
      refine ⟨(td p).hr0, ?_⟩
      linarith [(td p).hr_rH, hrH_rmax p, hrm]
    · have := hrkp_le k hk.choose; rw [hk.choose_spec] at this
      exact ⟨hrkp_pos k hk.choose, this⟩
    · exact ⟨(C k).radiusMax_pos j, le_rfl⟩
  let δ (k : Qv.Q.S.κ) : (C k).Sizes := ⟨δ_val k, hδ_ok k⟩
  have hδ_tubed (p : Σ l, Fin (n_fib l)) :
      (δ (src p.1 p.2).1).1 (src p.1 p.2).2 = (td p).r_i := by
    change δ_val (src p.1 p.2).1 (src p.1 p.2).2 = (td p).r_i
    dsimp only [δ_val]
    rw [dif_pos (hsrc_tubed p.1 p.2)]
    exact congrArg (fun q => (td q).r_i) (htubedIdx_eq p)
  have hδ_tubed_at {k : Qv.Q.S.κ} {j : Fin (C k).g} (ht : plan.isTubed ⟨k, j⟩) :
      (δ k).1 j = (td (tubedIdx ⟨k, j⟩ ht)).r_i := by
    change δ_val k j = _; dsimp only [δ_val]; rw [dif_pos ht]
  -- =========================================================================
  -- STEP 6: Kept Whitney Domains, Separated Neighborhoods `N_kept`, `a'`, `ρ`, `B`
  -- =========================================================================
  let KeptDom (k : Qv.Q.S.κ) : Set ClosedD2 :=
    {x : ClosedD2 | ∀ j : Fin (C k).g, plan.isTubed ⟨k, j⟩ → (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖}
  have hKeptDom_cl (k : Qv.Q.S.κ) : IsClosed (KeptDom k) := by
    have heq : KeptDom k = ⋂ j : {j : Fin (C k).g // plan.isTubed ⟨k, j⟩},
        {x : ClosedD2 | (δ k).1 j.1 ≤ ‖(x : Euc 2) - (C k).u j.1‖} := by
      ext x; simp [KeptDom]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hRet_sub_Kept (k : Qv.Q.S.κ) :
      {x : ClosedD2 | ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖} ⊆ KeptDom k :=
    fun _ hx j _ => hx j
  have hKeptBall_sub_Kept (k : Qv.Q.S.κ) {j : Fin (C k).g} (hk : plan.isKept ⟨k, j⟩) :
      {x : ClosedD2 | ‖(x : Euc 2) - (C k).u j‖ ≤ (δ k).1 j} ⊆ KeptDom k := by
    intro x hx j' hj'
    have hne : j' ≠ j := fun h => (plan.partition ⟨k, j⟩).2 ⟨hk, h ▸ hj'⟩
    have hgap := (C k).size_gap (δ k) hne
    have htri := norm_sub_le ((x : Euc 2) - (C k).u j') ((x : Euc 2) - (C k).u j)
    rw [show ((x : Euc 2) - (C k).u j') - ((x : Euc 2) - (C k).u j) = (C k).u j - (C k).u j' by abel,
      norm_sub_rev ((C k).u j) ((C k).u j')] at htri
    linarith [show ‖(x : Euc 2) - (C k).u j‖ ≤ (δ k).1 j from hx]
  have hKept_no_double : ∀ (k₁ k₂ : Qv.Q.S.κ) (x₁ x₂ : ClosedD2),
      x₁ ∈ KeptDom k₁ → x₂ ∈ KeptDom k₂ → (k₁, x₁) ≠ (k₂, x₂) →
      (Qv.Q.S.whitney k₁).core x₁ ≠ (Qv.Q.S.whitney k₂).core x₂ := by
    intro k₁ k₂ x₁ x₂ hx₁ hx₂ hne hEq
    obtain ⟨j₁, hj₁⟩ := (C k₁).hits x₁ ⟨k₂, x₂, hne, hEq⟩
    obtain ⟨j₂, hj₂⟩ := (C k₂).hits x₂ ⟨k₁, x₁, fun h => hne h.symm, hEq.symm⟩
    have hnt1 : ¬ plan.isTubed ⟨k₁, j₁⟩ := fun ht => by
      have := hx₁ j₁ ht; rw [hj₁, sub_self, norm_zero] at this
      linarith [(C k₁).size_pos (δ k₁) j₁]
    have hnt2 : ¬ plan.isTubed ⟨k₂, j₂⟩ := fun ht => by
      have := hx₂ j₂ ht; rw [hj₂, sub_self, norm_zero] at this
      linarith [(C k₂).size_pos (δ k₂) j₂]
    have hk1 : plan.isKept ⟨k₁, j₁⟩ := ((plan.partition ⟨k₁, j₁⟩).1).resolve_right hnt1
    have hbad1 : plan.isBad ⟨k₁, j₁⟩ := by
      have : x₁ = swarmDirectV4PuncPt Qv ⟨k₁, j₁⟩ := Subtype.ext hj₁
      exact this ▸ ⟨k₂, x₂, hne, hEq⟩
    have hpu := plan.partner_unique ⟨k₁, j₁⟩ hbad1 k₂ x₂
      (by rwa [show swarmDirectV4PuncPt Qv ⟨k₁, j₁⟩ = x₁ from (Subtype.ext hj₁).symm])
      (by rwa [show swarmDirectV4PuncPt Qv ⟨k₁, j₁⟩ = x₁ from (Subtype.ext hj₁).symm])
    have hsig : (⟨k₂, j₂⟩ : Idx) = plan.partner ⟨k₁, j₁⟩ hbad1 := by
      cases hp : plan.partner ⟨k₁, j₁⟩ hbad1 with
      | mk m jm =>
        have hkm : k₂ = m := by have := congrArg Prod.fst hpu; rwa [hp] at this
        subst hkm
        have hpt : x₂ = swarmDirectV4PuncPt Qv ⟨k₂, jm⟩ := by
          have := congrArg Prod.snd hpu; rwa [hp] at this
        exact Sigma.ext rfl (heq_of_eq (hu_inj k₂ (hj₂.symm.trans (congrArg Subtype.val hpt))))
    exact hnt2 (hsig ▸ plan.kept_partner_tubed _ hbad1 hk1)
  have hKeptDom_inj (k : Qv.Q.S.κ) : Set.InjOn (Qv.Q.S.whitney k).core (KeptDom k) :=
    fun x₁ hx₁ x₂ hx₂ hEq => by
      by_contra hne
      exact hKept_no_double k k x₁ x₂ hx₁ hx₂ (fun h => hne (congrArg Prod.snd h)) hEq
  let Band (k : Qv.Q.S.κ) : Set M :=
    (Qv.Q.S.whitney k).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
  let KeptSkel (k : Qv.Q.S.κ) : Set M := (Qv.Q.S.whitney k).core '' KeptDom k ∪ Band k
  have hKeptSkel_sub_fr (k : Qv.Q.S.κ) : KeptSkel k ⊆ Set.range (Qv.Q.S.whitney k).framing :=
    union_subset ((Set.image_subset_range _ _).trans (Qv.Q.S.whitney k).range_core_subset)
      (Set.image_subset_range _ _)
  have hKeptSkel_cpt (k : Qv.Q.S.κ) : IsCompact (KeptSkel k) :=
    ((hKeptDom_cl k).isCompact.image (Qv.Q.S.whitney k).core.continuous).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (Qv.Q.S.whitney k).framing.continuous)
  have hKeptSkel_pw : Pairwise (Disjoint on KeptSkel) := fun k l hkl => by
    have hCC : Disjoint ((Qv.Q.S.whitney k).core '' KeptDom k) ((Qv.Q.S.whitney l).core '' KeptDom l) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      exact hKept_no_double k l x y hx hy (fun h => hkl (congrArg Prod.fst h)) hEq.symm
    have hCB : Disjoint ((Qv.Q.S.whitney k).core '' KeptDom k) (Band l) :=
      ((Qv.Q.foreign_core_clear k l hkl).mono (Set.image_subset_range _ _)
        (Qv.Q.protected_band_subset_collar l))
    have hBC : Disjoint (Band k) ((Qv.Q.S.whitney l).core '' KeptDom l) :=
      ((Qv.Q.foreign_core_clear l k hkl.symm).mono (Set.image_subset_range _ _)
        (Qv.Q.protected_band_subset_collar k)).symm
    have hBB : Disjoint (Band k) (Band l) :=
      (Qv.Q.S.outerCollar_pw hkl).mono (Qv.Q.protected_band_subset_collar k)
        (Qv.Q.protected_band_subset_collar l)
    exact (hCC.union_right hCB).union_left (hBC.union_right hBB)
  obtain ⟨N_kept, hNk_cpt, hKept_int, hNk_clear, hNk_pw, hNk_lf, hNk_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r Qv.Q.S.isClosed_obstacleW
      hKeptSkel_cpt
      (fun k => (Qv.Q.S.whitney k).disjoint_K.mono_left (hKeptSkel_sub_fr k))
      hKeptSkel_pw
      (Qv.Q.S.whitney_lf.subset hKeptSkel_sub_fr)
      (fun k => (hasControlDiameter_mono_radius hPiece_le_3 (Qv.Q.S.whitney_small k)).mono
        (hKeptSkel_sub_fr k))
  -- Lower bound `a₀ k < 1 / 2` above `bandStart k`, all puncture discs `‖u_j‖ + radiusMax j`, and all `D_s k i`:
  have ha0_ex (k : Qv.Q.S.κ) :
      ∃ a₀ : ℝ, Qv.Q.bandStart k ≤ a₀ ∧ a₀ < 1 / 2 ∧
        (∀ j : Fin (C k).g, ‖(C k).u j‖ + (C k).radiusMax j ≤ a₀) ∧
        (∀ i : Fin (n_fib k), ∀ x ∈ D_s k i, ‖x‖ ≤ a₀) := by
    let s : Finset (Fin (C k).g) := Finset.univ
    have hne : s.Nonempty := ⟨⟨0, (C k).hg⟩, Finset.mem_univ _⟩
    let Mp : ℝ := s.sup' hne fun j => ‖(C k).u j‖ + (C k).radiusMax j
    have hMp_lt : Mp < 1 / 2 := (Finset.sup'_lt_iff hne).mpr fun j _ => (C k).half j
    obtain ⟨Rd, _, hRd_lt, hRd⟩ := directV4_fin_compact_norm_lt_half (D_s k) (hD_cpt k) (hD_sub k)
    refine ⟨max (Qv.Q.bandStart k) (max Mp Rd), le_max_left _ _,
      max_lt (Qv.Q.bandStart_lt_half k) (max_lt hMp_lt hRd_lt),
      fun j => (Finset.le_sup' (fun j => ‖(C k).u j‖ + (C k).radiusMax j) (Finset.mem_univ j)).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      fun i x hx => (hRd i x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose a₀ ha0_band ha0_lt ha0_punc ha0_strip using ha0_ex
  -- Closed global union of punctured parallel tori `⋃ p, T_base p '' directV4ThickTorusCut (td p).r_i`:
  let AllParCut : Set M :=
    ⋃ p : Σ l, Fin (n_fib l), (T_base p.1 p.2).torusMap '' directV4ThickTorusCut (td p).r_i
  have hAllParCut_cl : IsClosed AllParCut :=
    (hTbase_lf.subset fun p => Set.image_mono (directV4ThickTorusCut_subset_full _)).isClosed_iUnion
      fun p => ((isCompact_directV4ThickTorusCut (td p).r_i).image_of_continuousOn
        ((T_base p.1 p.2).htor_cd.continuousOn.mono
          ((directV4ThickTorusCut_subset_full _).trans (T_base p.1 p.2).htor_dom_full))).isClosed
  -- Per-label main obstacle `Z_main k` avoided on ALL of `KeptDom k`:
  let FarTubes (k : Qv.Q.S.κ) : Set M :=
    ⋃ p : {p : Σ l, Fin (n_fib l) // p.1 ≠ k ∧ (src p.1 p.2).1 ≠ k}, (td p.1).tubeCompact
  have hFarTubes_cl (k : Qv.Q.S.κ) : IsClosed (FarTubes k) :=
    (htd_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p => (td p.1).isCompact_tubeCompact.isClosed
  let Z_main (k : Qv.Q.S.κ) : Set M :=
    (interior (N_kept k))ᶜ ∪ directV4AllCapsUnion Qv ∪ AllParCut ∪ FarTubes k
  have hZmain_cl (k : Qv.Q.S.κ) : IsClosed (Z_main k) :=
    ((isOpen_interior.isClosed_compl.union (isClosed_directV4AllCapsUnion Qv)).union hAllParCut_cl).union
      (hFarTubes_cl k)
  -- Per-label `(a' k, ρ_avoid k)` clearing `Z_main k`, all incoming/outgoing `(PieceC p k, tubeCompact)`,
  -- and all `isKept` puncture balls vs `Z_extra`!
  have hAvoid_ex (k : Qv.Q.S.κ) :
      ∃ (a' ρ_av : ℝ), a₀ k < a' ∧ a' < 1 / 2 ∧ 0 < ρ_av ∧ ρ_av ≤ 1 ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_av →
          let F := (Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a'
          Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ KeptDom k})) (Z_main k) ∧
          (∀ p : Σ l, Fin (n_fib l), p.1 = k ∨ (src p.1 p.2).1 = k →
            Disjoint (F '' (handleToEuc4 '' {q : StandardHandle | q.1 ∈ PieceC p k})) (td p).tubeCompact) ∧
          (∀ j : Fin (C k).g, plan.isKept ⟨k, j⟩ →
            Disjoint (F '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j}))
              Z_extra) := by
    have hMain_core : Disjoint ((Qv.Q.S.whitney k).core '' KeptDom k) (Z_main k) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
      · exact Set.disjoint_compl_right_iff_subset.mpr (subset_union_left.trans (hKept_int k))
      · exact (directV4_allCaps_disjoint_whitney_core Qv k).mono_left (Set.image_subset_range _ _)
      · refine disjoint_iUnion_right.mpr fun p => ?_
        exact ((directV4_parTorus_cut_disjoint_whitney Qv hLift p.1 false
          (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2) (td p).hr0 k).symm).mono_left
          (Set.image_subset_range _ _)
      · refine disjoint_iUnion_right.mpr fun ⟨p, hp1, hp2⟩ => ?_
        have hsub : KeptDom k ⊆ PieceC p k := fun x _ =>
          ⟨fun h => (hp2 h.symm).elim, fun h => (hp1 h.symm).elim⟩
        exact (htd_disj_piece p k).symm.mono_left (Set.image_mono hsub)
    have hMain_band : Disjoint ((Qv.Q.S.whitney k).framing ''
        {p : StandardHandle | p.1 ∈ KeptDom k ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) (Z_main k) := by
      have hb_sub : (Qv.Q.S.whitney k).framing ''
          {p : StandardHandle | p.1 ∈ KeptDom k ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} ⊆ Band k :=
        Set.image_mono fun _ hp => hp.2
      have hc_sub : Band k ⊆ Set.range (Qv.Q.S.outerCollar k).collarMap :=
        Qv.Q.protected_band_subset_collar k
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
      · exact Set.disjoint_compl_right_iff_subset.mpr (hb_sub.trans (subset_union_right.trans (hKept_int k)))
      · exact (directV4_allCaps_disjoint_outerCollar Qv k).mono_left (hb_sub.trans hc_sub)
      · refine disjoint_iUnion_right.mpr fun p => ?_
        exact ((T_base p.1 p.2).disjoint_collars k).symm.mono (hb_sub.trans hc_sub)
          (Set.image_mono (directV4ThickTorusCut_subset_full _))
      · refine disjoint_iUnion_right.mpr fun p => ?_
        exact (htd_disj_collar p.1 k).symm.mono_left (hb_sub.trans hc_sub)
    obtain ⟨a1, ρ1, ha1_gt, ha1_lt, hρ1_pos, hρ1_le, h1⟩ :=
      directV4_normal_thin_subset_avoids_closed Qv k (hKeptDom_cl k) (hZmain_cl k)
        hMain_core hMain_band (ha0_lt k)
    -- Incoming tubes `p = ⟨k, i⟩` (`i : Fin (n_fib k)`):
    obtain ⟨a2, ρ2, ha2_gt, ha2_lt, hρ2_pos, hρ2_le, h2⟩ :=
      directV4_fin_normal_thin_avoid Qv k
        (fun i : Fin (n_fib k) => PieceC ⟨k, i⟩ k)
        (fun i : Fin (n_fib k) => (td ⟨k, i⟩).tubeCompact)
        (fun i => hPieceC_cl ⟨k, i⟩ k)
        (fun i => (td ⟨k, i⟩).isCompact_tubeCompact.isClosed)
        (fun i => (htd_disj_piece ⟨k, i⟩ k).symm)
        (fun i => (htd_disj_collar ⟨k, i⟩ k).symm.mono_left
          ((Set.image_mono fun _ hp => hp.2).trans (Qv.Q.protected_band_subset_collar k)))
        ha1_lt
    -- Outgoing tubes indexed by `j : Fin (C k).g` (dummy empty `Z` on `isKept`):
    let OutK (j : Fin (C k).g) : Set ClosedD2 :=
      if ht : plan.isTubed ⟨k, j⟩ then PieceC (tubedIdx ⟨k, j⟩ ht) k else ∅
    let OutZ (j : Fin (C k).g) : Set M :=
      if ht : plan.isTubed ⟨k, j⟩ then (td (tubedIdx ⟨k, j⟩ ht)).tubeCompact else ∅
    obtain ⟨a3, ρ3, ha3_gt, ha3_lt, hρ3_pos, hρ3_le, h3⟩ :=
      directV4_fin_normal_thin_avoid Qv k OutK OutZ
        (fun j => by dsimp only [OutK]; split_ifs with ht; exact hPieceC_cl _ k; exact isClosed_empty)
        (fun j => by dsimp only [OutZ]; split_ifs with ht; exact (td _).isCompact_tubeCompact.isClosed; exact isClosed_empty)
        (fun j => by dsimp only [OutK, OutZ]; split_ifs with ht; exact (htd_disj_piece _ k).symm; simp)
        (fun j => by
          dsimp only [OutK, OutZ]; split_ifs with ht
          · exact (htd_disj_collar _ k).symm.mono_left
              ((Set.image_mono fun _ hp => hp.2).trans (Qv.Q.protected_band_subset_collar k))
          · simp)
        ha2_lt
    -- Kept puncture balls avoiding `Z_extra`:
    let KpK (j : Fin (C k).g) : Set ClosedD2 :=
      if plan.isKept ⟨k, j⟩ then {x : ClosedD2 | ‖(x : Euc 2) - (C k).u j‖ ≤ (δ k).1 j} else ∅
    obtain ⟨a4, ρ4, ha4_gt, ha4_lt, hρ4_pos, hρ4_le, h4⟩ :=
      directV4_fin_normal_thin_avoid Qv k KpK (fun _ => Z_extra)
        (fun j => by
          dsimp only [KpK]; split_ifs
          · exact isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
          · exact isClosed_empty)
        (fun _ => hZext_cl)
        (fun j => by
          dsimp only [KpK]; split_ifs
          · rw [Set.disjoint_left]
            rintro _ ⟨x, hx, rfl⟩ hxZ
            have hxn : ‖(x : Euc 2)‖ < 1 / 2 := by
              have ht := norm_add_le ((C k).u j) ((x : Euc 2) - (C k).u j)
              rw [add_sub_cancel] at ht
              linarith [show ‖(x : Euc 2) - (C k).u j‖ ≤ (δ k).1 j from hx, (C k).size_half (δ k) j]
            have hnq : (Qv.Q.S.whitney k).core x ≠ Qv.Q.q k := fun hq => by
              have hclr := (C k).private_hit_clear x hq j
              linarith [show ‖(x : Euc 2) - (C k).u j‖ ≤ (δ k).1 j from hx, ((δ k).2 j).2]
            exact hZext_disj k x hxn hnq hxZ
          · simp)
        (fun j => by
          dsimp only [KpK]; split_ifs
          · rw [Set.disjoint_left]
            rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ _
            have ht := norm_add_le ((C k).u j) ((p.1 : Euc 2) - (C k).u j)
            rw [add_sub_cancel] at ht
            linarith [show ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j from hp1, (C k).size_half (δ k) j]
          · simp)
        ha3_lt
    refine ⟨a4, min (min ρ1 ρ2) (min ρ3 ρ4),
      ha1_gt.trans (ha2_gt.trans (ha3_gt.trans ha4_gt)), ha4_lt,
      lt_min (lt_min hρ1_pos hρ2_pos) (lt_min hρ3_pos hρ4_pos),
      ((min_le_left _ _).trans (min_le_left _ _)).trans hρ1_le,
      fun ρ hρ0 hρle => ⟨?_, ?_, ?_⟩⟩
    · exact h1 a4 (ha2_gt.trans (ha3_gt.trans ha4_gt)).le ha4_lt ρ hρ0
        (hρle.trans ((min_le_left _ _).trans (min_le_left _ _)))
    · rintro p (hpk | hsk)
      · rcases p with ⟨l, i⟩; dsimp only at hpk; subst hpk
        exact h2 a4 (ha3_gt.trans ha4_gt).le ha4_lt ρ hρ0
          (hρle.trans ((min_le_left _ _).trans (min_le_right _ _))) i
      · let j : Fin (C k).g := hsk ▸ (src p.1 p.2).2
        have hsr : src p.1 p.2 = ⟨k, j⟩ := by
          cases hs : src p.1 p.2 with
          | mk k0 j0 => simp only [hs] at hsk; dsimp only [j]; simp only [hs]; subst hsk; rfl
        have ht : plan.isTubed ⟨k, j⟩ := hsr ▸ hsrc_tubed p.1 p.2
        have hpeq : tubedIdx ⟨k, j⟩ ht = p := hsrc_global_inj ((htubedIdx_src _ ht).trans hsr.symm)
        have h3j := h3 a4 ha4_gt.le ha4_lt ρ hρ0
          (hρle.trans ((min_le_right _ _).trans (min_le_left _ _))) j
        dsimp only [OutK, OutZ] at h3j
        rwa [dif_pos ht, dif_pos ht, hpeq] at h3j
    · intro j hkj
      have h4j := h4 a4 le_rfl ha4_lt ρ hρ0
        (hρle.trans ((min_le_right _ _).trans (min_le_right _ _))) j
      dsimp only [KpK] at h4j
      rwa [if_pos hkj] at h4j
  choose a' ρ_av ha'_gt ha'_lt hρav_pos hρav_le hAvoid using hAvoid_ex
  -- Local regularity & global injectivity on `V k ⊇ KeptDom k × D²`:
  have hInjStep (k : Qv.Q.S.κ) :=
    directV4_kept_handle_inj_and_regular Qv k (hKeptDom_cl k) (hKeptDom_inj k)
      ((ha0_band k).trans_lt (ha'_gt k)) (ha'_lt k)
  choose ρ_inj hρinj_pos hρinj_le hInjOpen using hInjStep
  -- Scalar thinning bounds for outgoing (`ρ_i / 2`, `μ_neck`) and incoming (`r_min / 2`, `R_E / 2`) tubes:
  have hρout_ex (k : Qv.Q.S.κ) :=
    directV4_fin_pos_min
      (fun j : Fin (C k).g =>
        if ht : plan.isTubed ⟨k, j⟩ then
          min ((td (tubedIdx ⟨k, j⟩ ht)).ρ_i / 2) (μ_neck (tubedIdx ⟨k, j⟩ ht))
        else 1)
      (fun j => by
        split_ifs with ht
        · exact lt_min (half_pos (td _).hρ0) (hμ_pos _)
        · exact zero_lt_one)
  choose ρ_out hρout_pos _ hρout_le using hρout_ex
  have hρin_ex (k : Qv.Q.S.κ) :=
    directV4_fin_pos_min
      (fun i : Fin (n_fib k) => min ((td ⟨k, i⟩).r_min / 2) (R_E ⟨k, i⟩ / 2))
      (fun i => lt_min (half_pos (td ⟨k, i⟩).hrmin0) (half_pos (hRE_pos ⟨k, i⟩)))
  choose ρ_in hρin_pos _ hρin_le using hρin_ex
  let R_thin (k : Qv.Q.S.κ) : ℝ := min (min (ρ_av k) (ρ_inj k)) (min (ρ_out k) (ρ_in k))
  have hRthin_pos (k : Qv.Q.S.κ) : 0 < R_thin k :=
    lt_min (lt_min (hρav_pos k) (hρinj_pos k)) (lt_min (hρout_pos k) (hρin_pos k))
  let base' (k : Qv.Q.S.κ) :=
    (C k).baseFamilyBoundedAt_v3 (δ k) (a' k) ((ha0_band k).trans (ha'_gt k).le) (ha'_lt k)
      (R_thin k) (hRthin_pos k)
  let B : P1ASeparatedBaseFamilies_piece Qv.Q C δ := {
    a := a'
    a_room := fun k => ⟨(ha0_band k).trans_lt (ha'_gt k), ha'_lt k⟩
    base := fun k => (base' k).1
    N := N_kept
    N_compact := hNk_cpt
    N_separated := hNk_pw
    N_lf := hNk_lf
    N_clear := hNk_clear
    N_small := hNk_small
    base_sub := fun k ρ0 => by
      have hρ0_av : ρ0.1 ≤ ρ_av k :=
        (ρ0.2.2.trans (base' k).2).trans ((min_le_left _ _).trans (min_le_left _ _))
      have hD := (hAvoid k ρ0.1 ρ0.2.1 hρ0_av).1
      exact Set.disjoint_compl_right_iff_subset.mp
        (hD.mono (Set.image_mono (Set.image_mono fun _ hp => hRet_sub_Kept k hp))
          (subset_union_left.trans (subset_union_left.trans subset_union_left))) }
  let ρ (k : Qv.Q.S.κ) : (B.base k).Thinning := ⟨(B.base k).ρmax, (B.base k).ρmax_pos, le_rfl⟩
  have hρ_av_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_av k :=
    (base' k).2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_inj_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_inj k :=
    (base' k).2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_out_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_out k :=
    (base' k).2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_in_k (k : Qv.Q.S.κ) : (ρ k).1 ≤ ρ_in k :=
    (base' k).2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_out_p (p : Σ l, Fin (n_fib l)) :
      (ρ (src p.1 p.2).1).1 ≤ (td p).ρ_i / 2 ∧ (ρ (src p.1 p.2).1).1 ≤ μ_neck p := by
    have h := (hρ_out_k (src p.1 p.2).1).trans (hρout_le (src p.1 p.2).1 (src p.1 p.2).2)
    rw [dif_pos (hsrc_tubed p.1 p.2), htubedIdx_eq p] at h
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have hρ_in_p (p : Σ l, Fin (n_fib l)) : (ρ p.1).1 < (td p).r_min ∧ (ρ p.1).1 < R_E p := by
    have h := (hρ_in_k p.1).trans (hρin_le p.1 p.2)
    exact ⟨by linarith [h.trans (min_le_left _ _), (td p).hrmin0],
      by linarith [h.trans (min_le_right _ _), hRE_pos p]⟩
  choose V hV_open hKept_V hF_cd hF_bij hV_inj using fun k => hInjOpen k (ρ k).1 (ρ k).2.1 (hρ_inj_k k)
  have hKept_avoid (k : Qv.Q.S.κ) := hAvoid k (ρ k).1 (ρ k).2.1 (hρ_av_k k)
  have hKept_sub_N (k : Qv.Q.S.κ) :
      (B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ KeptDom k}) ⊆
        interior (N_kept k) :=
    Set.disjoint_compl_right_iff_subset.mp
      ((hKept_avoid k).1.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hKept_disj_caps (k : Qv.Q.S.κ) :
      Disjoint ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ KeptDom k}))
        (directV4AllCapsUnion Qv) :=
    (hKept_avoid k).1.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hKept_disj_parCut (k : Qv.Q.S.κ) (p : Σ l, Fin (n_fib l)) :
      Disjoint ((B.base k).F (ρ k) '' (handleToEuc4 '' {q : StandardHandle | q.1 ∈ KeptDom k}))
        ((T_base p.1 p.2).torusMap '' directV4ThickTorusCut (td p).r_i) :=
    (hKept_avoid k).1.mono_right ((subset_iUnion _ p).trans (subset_union_right.trans subset_union_left))
  have hKept_K (k : Qv.Q.S.κ) :
      Disjoint ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | p.1 ∈ KeptDom k}))
        (stage3WhitneyObstacle P Qv.Q.S.F') :=
    (hNk_clear k).mono_left ((hKept_sub_N k).trans interior_subset)
  -- =========================================================================
  -- STEP 7: Glue All Tubes, Build Local Fills, Verify `t`, `S1`, `DirectV4Stage1Package`
  -- =========================================================================
  let T_glue (p : Σ l, Fin (n_fib l)) :=
    swarmLiftParTorus Qv hLift p.1 (!(td p).sgnV1) (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2)
  have hGlue_ex (p : Σ l, Fin (n_fib l)) :=
    directV4_scale_and_glue_tube Qv hLift (hε_pos p.1) (hrH_half p)
      (hΩ_open p) (hE_cd p) (hE_bij p) (hE_inj p) (td p) (ha'_lt (src p.1 p.2).1)
      ((ha0_punc (src p.1 p.2).1 (src p.1 p.2).2).trans (ha'_gt (src p.1 p.2).1).le)
      (ρ (src p.1 p.2).1).2.1 (hρ_out_p p).1
      (by
        have h1 := Set.image_mono (f := (T_glue p).torusMap)
          (directV4_far_subset_thickTorusCut (half_pos (hrH_pos p)) (by linarith [hrH_half p]))
        rw [show (T_glue p).torusMap '' directV4ThickTorusCut (r_H p / 2) =
            (T_base p.1 p.2).torusMap '' directV4ThickTorusCut (r_H p / 2) from
          directV4_parTorus_cut_img_eq_false Qv hLift p.1 (!(td p).sgnV1)
            (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2) (r_H p / 2)] at h1
        exact h1.trans (subset_union_right.trans subset_union_left))
  choose gMap gDom gSeam hg_open hg_cd hg_bij hg_dom hg_inj hg_glue hg_bA hg_bB
    hg_sub_cpt hg_mem_cpt hg_sub_sc hg_col using hGlue_ex
  -- Outer glued torus image lies inside BOTH `T_base '' cut(r_i)` AND `T_base '' thinNeck(μ_neck)`:
  have hg_sub_base_cut (p : Σ l, Fin (n_fib l)) :
      gMap p '' modelPuncturedTorus4D ⊆
        (td p).tubeCompact ∪ ((T_base p.1 p.2).torusMap '' directV4ThickTorusCut (td p).r_i) := by
    refine (hg_sub_cpt p).trans (union_subset_union_right _ ?_)
    have h1 : {z ∈ swarmFullThickTorus4D |
        (∀ q w : Euc 2, ‖q‖ < (td p).r_i → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) ∧
        (∀ q w : Euc 2, ‖q‖ < 7 / 16 → ‖w‖ ≤ 1 → z = torusChordMap (euc2ProdToEuc4 (q, w)) →
          ‖w‖ ≤ (ρ (src p.1 p.2).1).1)} ⊆ directV4ThickTorusCut (td p).r_i :=
      fun z hz => directV4_far_subset_thickTorusCut (td p).hr0 (by linarith [(td p).hr8]) ⟨hz.1, hz.2.1⟩
    calc (T_glue p).torusMap '' _ ⊆ (T_glue p).torusMap '' directV4ThickTorusCut (td p).r_i :=
          Set.image_mono h1
      _ = (T_base p.1 p.2).torusMap '' directV4ThickTorusCut (td p).r_i :=
          directV4_parTorus_cut_img_eq_false Qv hLift p.1 (!(td p).sgnV1)
            (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2) (td p).r_i
  have hg_sub_base_thin (p : Σ l, Fin (n_fib l)) :
      gMap p '' modelPuncturedTorus4D ⊆
        (td p).tubeCompact ∪ ((T_base p.1 p.2).torusMap '' directV4ThickTorusThinNeck (μ_neck p)) := by
    refine (hg_sub_cpt p).trans (union_subset_union_right _ ?_)
    calc (T_glue p).torusMap '' _ ⊆ (T_glue p).torusMap '' directV4ThickTorusThinNeck (μ_neck p) :=
          Set.image_mono (directV4_outer_subset_thinNeck (hρ_out_p p).2)
      _ = (T_base p.1 p.2).torusMap '' directV4ThickTorusThinNeck (μ_neck p) :=
          directV4_parTorus_thinNeck_img_eq_false Qv hLift p.1 (!(td p).sgnV1)
            (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2) (hμ_le1 p)
  -- Pairwise disjointness of ALL glued parallel-torus necks `gMap p` (`p ≠ q`)!
  have hg_pw : Pairwise fun p q : Σ l, Fin (n_fib l) =>
      Disjoint (gMap p '' modelPuncturedTorus4D) (gMap q '' modelPuncturedTorus4D) := fun p q hpq =>
    Disjoint.mono (hg_sub_base_thin p) (hg_sub_base_thin q)
      (Disjoint.union_left
        (Disjoint.union_right (htd_pw hpq) (htd_disj_othT hpq.symm))
        (Disjoint.union_right (htd_disj_othT hpq).symm
          ((hTbase_pw hpq).mono
            (Set.image_mono (directV4ThickTorusThinNeck_subset_full (hμ_le1 p)))
            (Set.image_mono (directV4ThickTorusThinNeck_subset_full (hμ_le1 q))))))
  -- MASTER INTERSECTION LEMMA: any hit between `F_k '' (KeptDom k × D²)` and `gMap p '' modelPuncturedTorus4D`
  -- can ONLY occur on `k = (src p).1` at the EXACT seam `‖q.1 - u_{(src p).2}‖ = (td p).r_i`!
  have hKept_hit_glued (k : Qv.Q.S.κ) (p : Σ l, Fin (n_fib l)) (q : StandardHandle)
      (hq : q.1 ∈ KeptDom k) (hmem : (B.base k).F (ρ k) (handleToEuc4 q) ∈ gMap p '' modelPuncturedTorus4D) :
      ∃ hk : (src p.1 p.2).1 = k, ‖(q.1 : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖ = (td p).r_i := by
    rcases hg_sub_sc p hmem with ⟨w, ⟨hw1, hw2, hw3⟩, hEq_w⟩ | ⟨z, hz_out, hEq_z⟩
    · have hyt : (B.base k).F (ρ k) (handleToEuc4 q) ∈ (td p).tubeCompact := by
        rw [← hEq_w]
        exact hg_mem_cpt p (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2 hw1 hw2 hw3
      by_cases hfar : p.1 ≠ k ∧ (src p.1 p.2).1 ≠ k
      · exact ((Set.disjoint_left.mp ((hKept_avoid k).1.mono_right
          ((subset_iUnion (fun q' : {q' : Σ l, Fin (n_fib l) // q'.1 ≠ k ∧ (src q'.1 q'.2).1 ≠ k} =>
            (td q'.1).tubeCompact) ⟨p, hfar⟩).trans subset_union_right)))
          ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, rfl⟩ hyt).elim
      · have hnear : p.1 = k ∨ (src p.1 p.2).1 = k := by tauto
        by_cases hpc : q.1 ∈ PieceC p k
        · exact (Set.disjoint_left.mp ((hKept_avoid k).2.1 p hnear)
            ⟨handleToEuc4 q, ⟨q, hpc, rfl⟩, rfl⟩ hyt).elim
        · have hnot : ¬ ((k = (src p.1 p.2).1 → r_H p / 2 ≤ ‖(q.1 : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖) ∧
              (k = p.1 → q.1.1 ∉ OpenStrip p)) := hpc
          push Not at hnot
          by_cases hC1 : k = (src p.1 p.2).1 ∧ ‖(q.1 : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖ < r_H p / 2
          · rcases hC1 with ⟨hks, hlt_rH⟩
            refine ⟨hks.symm, ?_⟩
            subst hks
            let ks := (src p.1 p.2).1
            let js := (src p.1 p.2).2
            have hge_ri : (td p).r_i ≤ ‖(q.1 : Euc 2) - (C ks).u js‖ := by
              have := hq js (hsrc_tubed p.1 p.2); rwa [hδ_tubed p] at this
            have hqn_le : ‖(q.1 : Euc 2)‖ ≤ a' ks := by
              have ht := norm_add_le ((C ks).u js) ((q.1 : Euc 2) - (C ks).u js)
              rw [add_sub_cancel] at ht
              linarith [hrH_rmax p, ha0_punc ks js, ha'_gt ks]
            have hFq_eq : (B.base ks).F (ρ ks) (handleToEuc4 q) =
                (Qv.Q.S.whitney ks).extMap (euc2ProdToEuc4 (q.1.1, (ρ ks).1 • q.2.1)) := by
              change (Qv.Q.S.whitney ks).extMap (preparedThinMap (ρ ks).1 (a' ks) (euc2ProdToEuc4 (q.1.1, q.2.1))) = _
              rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho hqn_le (ha'_lt ks)]
            let u := (euc4ToEuc2Prod w).1
            let v' := (euc4ToEuc2Prod w).2
            let v_sc := ((ρ ks).1 / (td p).ρ_i) • v'
            have hlam_nn : 0 ≤ (ρ ks).1 / (td p).ρ_i := div_nonneg (ρ ks).2.1.le (td p).hρ0.le
            have hlam_half : (ρ ks).1 / (td p).ρ_i ≤ 1 / 2 :=
              (div_le_iff₀ (td p).hρ0).mpr (by linarith [(hρ_out_p p).1])
            have hvsc_le : ‖v_sc‖ ≤ 1 := by
              dsimp only [v_sc]; rw [norm_smul, Real.norm_of_nonneg hlam_nn]; nlinarith
            by_cases hu1 : ‖u‖ < 1
            · exfalso
              have hws_le : ‖(ρ ks).1 • q.2.1‖ ≤ (td p).ρ_i := by
                rw [norm_smul, Real.norm_of_nonneg (ρ ks).2.1.le]
                nlinarith [mem_closedBall_zero_iff.mp q.2.2, (hρ_out_p p).1, (td p).hρ0]
              refine (td p).hDisj_start_near u v_sc ((q.1 : Euc 2) - (C ks).u js) ((ρ ks).1 • q.2.1)
                hw1 hu1 hvsc_le hge_ri hlt_rH.le hws_le ?_
              rw [add_sub_cancel, ← hFq_eq]
              exact hEq_w
            · have hu_eq1 : ‖u‖ = 1 := le_antisymm hw2 (not_lt.mp hu1)
              have hst := (td p).hStart_eq u v_sc (by linarith) (by linarith) (by linarith)
              have hrv : (td p).ρ_i • v_sc = (ρ ks).1 • v' := by
                dsimp only [v_sc]; rw [smul_smul, mul_div_cancel₀ _ (td p).hρ0.ne']
              rw [hrv] at hst
              have hxs_le_a : ‖(C ks).u js + (td p).r_i • u‖ ≤ a' ks := by
                have ht := norm_add_le ((C ks).u js) ((td p).r_i • u)
                rw [norm_smul, Real.norm_of_nonneg (td p).hr0.le, hu_eq1, mul_one] at ht
                linarith [(td p).hr_rH, hrH_rmax p, ha0_punc ks js, ha'_gt ks]
              let qs : StandardHandle :=
                (⟨(C ks).u js + (td p).r_i • u, mem_closedBall_zero_iff.mpr (by linarith [ha'_lt ks])⟩,
                 ⟨v', mem_closedBall_zero_iff.mpr hw3⟩)
              have hqs_kept : qs.1 ∈ KeptDom ks := fun j' _ => by
                by_cases hjj : j' = js
                · subst hjj
                  rw [hδ_tubed p]
                  change (td p).r_i ≤ ‖((C ks).u j' + (td p).r_i • u) - (C ks).u j'‖
                  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (td p).hr0.le, hu_eq1, mul_one]
                · have hgap := (C ks).size_gap (δ ks) hjj
                  have htri := norm_sub_le (qs.1.1 - (C ks).u j') (qs.1.1 - (C ks).u js)
                  rw [show (qs.1.1 - (C ks).u j') - (qs.1.1 - (C ks).u js) = (C ks).u js - (C ks).u j' by abel,
                    norm_sub_rev ((C ks).u js) ((C ks).u j')] at htri
                  have hdn : ‖qs.1.1 - (C ks).u js‖ = (δ ks).1 js := by
                    rw [hδ_tubed p]
                    change ‖((C ks).u js + (td p).r_i • u) - (C ks).u js‖ = _
                    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (td p).hr0.le, hu_eq1, mul_one]
                  linarith
              have hFqs : (B.base ks).F (ρ ks) (handleToEuc4 qs) = (B.base ks).F (ρ ks) (handleToEuc4 q) := by
                change (Qv.Q.S.whitney ks).extMap (preparedThinMap (ρ ks).1 (a' ks)
                  (euc2ProdToEuc4 ((C ks).u js + (td p).r_i • u, v'))) = _
                rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho hxs_le_a (ha'_lt ks), ← hst]
                exact hEq_w
              have hqqs : qs = q := isEmbedding_handleToEuc4.injective
                ((hV_inj ks) (hKept_V ks ⟨qs, hqs_kept, rfl⟩) (hKept_V ks ⟨q, hq, rfl⟩) hFqs)
              rw [← hqqs]
              change ‖((C ks).u js + (td p).r_i • u) - (C ks).u js‖ = _
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (td p).hr0.le, hu_eq1, mul_one]
          · exfalso
            have hC2 : k = p.1 ∧ q.1.1 ∈ OpenStrip p := by
              by_cases h1 : k = (src p.1 p.2).1
              · have hge : r_H p / 2 ≤ ‖(q.1 : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2‖ :=
                  not_lt.mp fun h => hC1 ⟨h1, h⟩
                exact hnot (fun _ => hge)
              · exact hnot (fun h => (h1 h).elim)
            rcases hC2 with ⟨hkp, hq_OS⟩
            rcases hq_OS with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
            subst hkp
            have hqn_le : ‖(q.1 : Euc 2)‖ ≤ a' p.1 :=
              (ha0_strip p.1 p.2 q.1.1 (interior_subset (hOpenStrip_sub_D p ⟨s, ⟨hs0, hs1⟩, hs_eq⟩))).trans
                (ha'_gt p.1).le
            have hFq_strip : (B.base p.1).F (ρ p.1) (handleToEuc4 q) =
                directV4StripMap Qv p.1 (Φ p.1 p.2) (euc2ProdToEuc4 ((ρ p.1).1 • q.2.1, s)) := by
              change (Qv.Q.S.whitney p.1).extMap (preparedThinMap (ρ p.1).1 (a' p.1)
                (euc2ProdToEuc4 (q.1.1, q.2.1))) = _
              rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho hqn_le (ha'_lt p.1), ← hs_eq]
              simp [directV4StripMap, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
            have hdom_q : euc2ProdToEuc4 ((ρ p.1).1 • q.2.1, s) ∈ directV4StripDom (ε_s p.1) (R_E p) := by
              refine ⟨?_, ?_, ?_⟩
              · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((ρ p.1).1 • q.2.1, s))).1‖ < R_E p
                rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (ρ p.1).2.1.le]
                have hq2 := mem_closedBall_zero_iff.mp q.2.2
                nlinarith [(hρ_in_p p).2, (ρ p.1).2.1]
              · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hs0
              · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hs1
            rcases hyt with ⟨zt, ⟨hzt1, hzt2, hzt3⟩, hzt_eq⟩
            let pt := (td p).φ_euc (tubeNeck4D 1 1 (td p).wScale zt)
            have hbm := (td p).hBox_mem zt (by linarith) (by linarith) (by linarith)
            have hdom_t : pt ∈ directV4StripDom (ε_s p.1) (R_E p) :=
              ⟨hbm.2.1,
                ⟨by linarith [hε_pos p.1, hbm.2.2.1.1], by linarith [hε_pos p.1, hbm.2.2.1.2]⟩,
                by linarith [hε_pos p.1, hbm.2.2.2]⟩
            have hpt_eq : pt = euc2ProdToEuc4 ((ρ p.1).1 • q.2.1, s) :=
              (hE_inj p) hdom_t hdom_q (hzt_eq.trans hFq_strip)
            have hmin := (td p).hrmin_le zt hzt1 hzt2 hzt3
            change (td p).r_min ≤ ‖(euc4ToEuc2Prod pt).1‖ at hmin
            rw [hpt_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
              Real.norm_of_nonneg (ρ p.1).2.1.le] at hmin
            nlinarith [mem_closedBall_zero_iff.mp q.2.2, (hρ_in_p p).1, (ρ p.1).2.1]
    · exfalso
      have hcut_mem : (B.base k).F (ρ k) (handleToEuc4 q) ∈
          (T_base p.1 p.2).torusMap '' directV4ThickTorusCut (td p).r_i := by
        rw [← directV4_parTorus_cut_img_eq_false Qv hLift p.1 (!(td p).sgnV1)
            (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2) (td p).r_i]
        exact ⟨z, directV4_far_subset_thickTorusCut (td p).hr0 (by linarith [(td p).hr8])
          ⟨hz_out.1, hz_out.2.1⟩, hEq_z⟩
      exact Set.disjoint_left.mp (hKept_disj_parCut k p) ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, rfl⟩ hcut_mem
  -- Local fills on all `isKept` punctures `(k, j)`:
  have hFill (k : Qv.Q.S.κ) (j : Fin (C k).g) (hk : plan.isKept ⟨k, j⟩) :
      Nonempty (SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F') ((B.base k).F (ρ k))
        (V k) ((C k).u j) ((δ k).1 j) ((C k).size_pos (δ k) j) ((C k).size_in (δ k) j)) :=
    exists_swarm_local_puncture_fill (hV_open k) (hF_cd k) (hF_bij k) (hV_inj k)
      ((C k).size_pos (δ k) j) ((C k).size_in (δ k) j)
      ((Set.image_mono fun _ hp => hKeptBall_sub_Kept k hk hp).trans (hKept_V k))
      ((hKept_K k).mono_left (Set.image_mono (Set.image_mono fun _ hp => hKeptBall_sub_Kept k hk hp)))
  let L_fill (k : Qv.Q.S.κ) (j : Fin (C k).g) (hk : plan.isKept ⟨k, j⟩) :=
    Classical.choice (hFill k j hk)
  have hKeptBall_pw (k : Qv.Q.S.κ) {i j : Fin (C k).g}
      (hi : plan.isKept ⟨k, i⟩) (hj : plan.isKept ⟨k, j⟩) (hij : i ≠ j) :
      Disjoint
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u i‖ ≤ (δ k).1 i}))
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
    have hpq : p = q := isEmbedding_handleToEuc4.injective
      ((hV_inj k) (hKept_V k ⟨q, hKeptBall_sub_Kept k hj hq, rfl⟩)
        (hKept_V k ⟨p, hKeptBall_sub_Kept k hi hp, rfl⟩) hEq).symm
    subst hpq
    have hgap := (C k).size_gap (δ k) hij
    have htri := norm_sub_le ((C k).u i - (p.1 : Euc 2)) ((C k).u j - (p.1 : Euc 2))
    rw [show ((C k).u i - (p.1 : Euc 2)) - ((C k).u j - (p.1 : Euc 2)) = (C k).u i - (C k).u j by abel,
      norm_sub_rev ((C k).u i) (p.1 : Euc 2), norm_sub_rev ((C k).u j) (p.1 : Euc 2)] at htri
    linarith [show ‖(p.1 : Euc 2) - (C k).u i‖ ≤ (δ k).1 i from hp,
      show ‖(p.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j from hq]
  have hKeptBall_disj_glued (k : Qv.Q.S.κ) {j : Fin (C k).g} (hk : plan.isKept ⟨k, j⟩)
      (p : Σ l, Fin (n_fib l)) :
      Disjoint
        ((B.base k).F (ρ k) '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j}))
        (gMap p '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hmem
    obtain ⟨hks, hdn⟩ := hKept_hit_glued k p q (hKeptBall_sub_Kept k hk hq) hmem
    subst hks
    have hne : (src p.1 p.2).2 ≠ j := fun h =>
      (plan.partition ⟨(src p.1 p.2).1, j⟩).2 ⟨hk, h ▸ hsrc_tubed p.1 p.2⟩
    have hgap := (C (src p.1 p.2).1).size_gap (δ (src p.1 p.2).1) hne
    rw [hδ_tubed p] at hgap
    have htri := norm_sub_le ((q.1 : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2)
      ((q.1 : Euc 2) - (C (src p.1 p.2).1).u j)
    rw [show ((q.1 : Euc 2) - (C (src p.1 p.2).1).u (src p.1 p.2).2) -
        ((q.1 : Euc 2) - (C (src p.1 p.2).1).u j) =
        (C (src p.1 p.2).1).u j - (C (src p.1 p.2).1).u (src p.1 p.2).2 by abel,
      norm_sub_rev] at htri
    linarith [show ‖(q.1 : Euc 2) - (C (src p.1 p.2).1).u j‖ ≤ (δ (src p.1 p.2).1).1 j from hq]
  have hNotTubed_kept {k : Qv.Q.S.κ} {j : Fin (C k).g} (h : ¬ plan.isTubed ⟨k, j⟩) :
      plan.isKept ⟨k, j⟩ := ((plan.partition ⟨k, j⟩).1).resolve_right h
  -- Assemble `t k : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))`!
  let tMap (k : Qv.Q.S.κ) (j : Fin (C k).g) : Euc4 → M :=
    if ht : plan.isTubed ⟨k, j⟩ then gMap (tubedIdx ⟨k, j⟩ ht)
    else (L_fill k j (hNotTubed_kept ht)).torusMap
  let tDom (k : Qv.Q.S.κ) (j : Fin (C k).g) : Set Euc4 :=
    if ht : plan.isTubed ⟨k, j⟩ then gDom (tubedIdx ⟨k, j⟩ ht)
    else (L_fill k j (hNotTubed_kept ht)).torusOpenDom
  let tSeam (k : Qv.Q.S.κ) (j : Fin (C k).g) : BoundaryS1 ≃ₜ torusPuncturedBdry :=
    if ht : plan.isTubed ⟨k, j⟩ then gSeam (tubedIdx ⟨k, j⟩ ht)
    else (L_fill k j (hNotTubed_kept ht)).seamParam
  have ht_glue_tubed (k : Qv.Q.S.κ) (j : Fin (C k).g) (ht : plan.isTubed ⟨k, j⟩)
      (q : attachingRegion) :
      (B.base k).F (ρ k) (handleToEuc4 (⟨(C k).u j + (δ k).1 j • (q.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff]
        calc ‖(C k).u j + (δ k).1 j • (q.1.1 : Euc 2)‖
            ≤ ‖(C k).u j‖ + ‖(δ k).1 j • (q.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖(C k).u j‖ + (δ k).1 j := by
              rw [norm_smul, Real.norm_of_nonneg ((C k).size_pos (δ k) j).le,
                mem_sphere_zero_iff_norm.mp q.2, mul_one]
          _ ≤ 1 := ((C k).size_in (δ k) j).le⟩, q.1.2)) =
      gMap (tubedIdx ⟨k, j⟩ ht) (torusThickMap
        (gSeam (tubedIdx ⟨k, j⟩ ht) ⟨q.1.1.1, q.2⟩).1.1.1
        (gSeam (tubedIdx ⟨k, j⟩ ht) ⟨q.1.1.1, q.2⟩).1.2.1 q.1.2.1) := by
    let p := tubedIdx ⟨k, j⟩ ht
    have hsr : src p.1 p.2 = ⟨k, j⟩ := htubedIdx_src ⟨k, j⟩ ht
    have h0 := hg_glue p q
    have hδp : (δ k).1 j = (td p).r_i := hδ_tubed_at ht
    rw [← h0]
    cases hs : src p.1 p.2 with
    | mk k0 j0 =>
      rw [hs] at hsr; cases hsr
      congr 1; apply congrArg handleToEuc4; ext i <;>
        simp [hs, hδp]
  have ht_col_tubed (k : Qv.Q.S.κ) (j : Fin (C k).g) (ht : plan.isTubed ⟨k, j⟩)
      (u v : Euc 2) (h1 : 127 / 512 < ‖u‖) (h2 : ‖u‖ < 65 / 256) (h3 : ‖v‖ < 9 / 8) :
      torusChordMap (euc2ProdToEuc4 (u, v)) ∈ gDom (tubedIdx ⟨k, j⟩ ht) ∧
      gMap (tubedIdx ⟨k, j⟩ ht) (torusChordMap (euc2ProdToEuc4 (u, v))) =
        (B.base k).F (ρ k) (euc2ProdToEuc4
          ((C k).u j + (δ k).1 j • directV4InnerRadial (td (tubedIdx ⟨k, j⟩ ht)).b_q u, v)) := by
    let p := tubedIdx ⟨k, j⟩ ht
    have hsr : src p.1 p.2 = ⟨k, j⟩ := htubedIdx_src ⟨k, j⟩ ht
    have h0 := hg_col p u v h1 h2 h3
    refine ⟨h0.1, h0.2.trans ?_⟩
    have hδp : (δ k).1 j = (td p).r_i := hδ_tubed_at ht
    cases hs : src p.1 p.2 with
    | mk k0 j0 =>
      rw [hs] at hsr; cases hsr
      congr 1; simp [hs, hδp]
  have ht_pw_all : ∀ (k₁ : Qv.Q.S.κ) (j₁ : Fin (C k₁).g) (k₂ : Qv.Q.S.κ) (j₂ : Fin (C k₂).g),
      (⟨k₁, j₁⟩ : Idx) ≠ ⟨k₂, j₂⟩ →
      Disjoint (tMap k₁ j₁ '' modelPuncturedTorus4D) (tMap k₂ j₂ '' modelPuncturedTorus4D) := by
    intro k₁ j₁ k₂ j₂ hne
    dsimp only [tMap]
    split_ifs with h1 h2 h2
    · exact hg_pw fun heq => hne (by
        rw [← htubedIdx_src ⟨k₁, j₁⟩ h1, ← htubedIdx_src ⟨k₂, j₂⟩ h2, heq])
    · exact (hKeptBall_disj_glued k₂ (hNotTubed_kept h2) (tubedIdx ⟨k₁, j₁⟩ h1)).symm.mono_right
        (L_fill k₂ j₂ (hNotTubed_kept h2)).htor_sub
    · exact (hKeptBall_disj_glued k₁ (hNotTubed_kept h1) (tubedIdx ⟨k₂, j₂⟩ h2)).mono_left
        (L_fill k₁ j₁ (hNotTubed_kept h1)).htor_sub
    · by_cases hk : k₁ = k₂
      · subst hk
        exact (hKeptBall_pw k₁ (hNotTubed_kept h1) (hNotTubed_kept h2)
          (fun hj => hne (by rw [hj]))).mono
            (L_fill k₁ j₁ _).htor_sub (L_fill k₁ j₂ _).htor_sub
      · exact (hNk_pw hk).mono
          (((L_fill k₁ j₁ _).htor_sub.trans (Set.image_mono (Set.image_mono fun _ hp =>
            hKeptBall_sub_Kept k₁ (hNotTubed_kept h1) hp))).trans ((hKept_sub_N k₁).trans interior_subset))
          (((L_fill k₂ j₂ _).htor_sub.trans (Set.image_mono (Set.image_mono fun _ hp =>
            hKeptBall_sub_Kept k₂ (hNotTubed_kept h2) hp))).trans ((hKept_sub_N k₂).trans interior_subset))
  let t (k : Qv.Q.S.κ) : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)) := {
    torusMap := tMap k
    torusOpenDom := tDom k
    htor_open := fun j => by dsimp only [tDom]; split_ifs; exact hg_open _; exact (L_fill k j _).htor_open
    htor_cd := fun j => by dsimp only [tMap, tDom]; split_ifs; exact hg_cd _; exact (L_fill k j _).htor_cd
    htor_bij := fun j => by dsimp only [tMap, tDom]; split_ifs; exact hg_bij _; exact (L_fill k j _).htor_bij
    htor_dom := fun j => by dsimp only [tDom]; split_ifs; exact hg_dom _; exact (L_fill k j _).htor_dom
    htor_inj := fun j => by dsimp only [tMap]; split_ifs; exact hg_inj _; exact (L_fill k j _).htor_inj
    htor_pw := fun i j hij => ht_pw_all k i k j (fun h => hij (eq_of_heq (Sigma.mk.inj h).2))
    htor_K := fun j => by
      dsimp only [tMap]; split_ifs with ht
      · exact Disjoint.mono_left (hg_sub_base_cut (tubedIdx ⟨k, j⟩ ht))
          (Disjoint.union_left (htd_disj_K _)
            ((T_base _ _).disjoint_obstacle.mono_left (Set.image_mono (directV4ThickTorusCut_subset_full _))))
      · exact (L_fill k j _).htor_K
    seamParam := tSeam k
    hseam_glue := fun j q => by
      dsimp only [tMap, tSeam]; split_ifs with ht
      · exact ht_glue_tubed k j ht q
      · exact (L_fill k j _).hseam_glue q
    hbase_inter_torus := fun j => by
      dsimp only [tMap]; split_ifs with ht
      · refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨_, ⟨q, hq, rfl⟩, rfl⟩, hmem⟩
          let p := tubedIdx ⟨k, j⟩ ht
          have hsr : src p.1 p.2 = ⟨k, j⟩ := htubedIdx_src ⟨k, j⟩ ht
          obtain ⟨_, hdn⟩ := hKept_hit_glued k p q (hRet_sub_Kept k hq) hmem
          refine ⟨handleToEuc4 q, ⟨q, ?_, rfl⟩, rfl⟩
          rw [hδ_tubed_at ht]
          cases hs : src p.1 p.2 with
          | mk k0 j0 => rw [hs] at hsr; cases hsr; simpa [hs] using hdn
        · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          have hmem_other : ∀ l : Fin (C k).g, (δ k).1 l ≤ ‖(q.1 : Euc 2) - (C k).u l‖ := fun l => by
            by_cases hlj : l = j
            · subst hlj; exact hq.ge
            · have hgap := (C k).size_gap (δ k) hlj
              have htri := norm_sub_le ((q.1 : Euc 2) - (C k).u l) ((q.1 : Euc 2) - (C k).u j)
              rw [show ((q.1 : Euc 2) - (C k).u l) - ((q.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
                norm_sub_rev ((C k).u j) ((C k).u l)] at htri
              linarith [show ‖(q.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hq]
          refine ⟨⟨handleToEuc4 q, ⟨q, hmem_other, rfl⟩, rfl⟩, ?_⟩
          have hdp : 0 < (δ k).1 j := (C k).size_pos (δ k) j
          let u_dir : Euc 2 := ((δ k).1 j)⁻¹ • ((q.1 : Euc 2) - (C k).u j)
          have hu_s1 : u_dir ∈ Metric.sphere (0 : Euc 2) 1 := by
            rw [mem_sphere_zero_iff_norm]; dsimp only [u_dir]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdp.le),
              show ‖(q.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hq, inv_mul_cancel₀ hdp.ne']
          have hu_add : (C k).u j + (δ k).1 j • u_dir = (q.1 : Euc 2) := by
            dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hdp.ne', one_smul, add_sub_cancel]
          let qa : attachingRegion := ((⟨u_dir, mem_closedBall_zero_iff.mpr
            (mem_sphere_zero_iff_norm.mp hu_s1).le⟩, q.2), hu_s1)
          have hgq := ht_glue_tubed k j ht qa
          have hq_eq : (⟨(C k).u j + (δ k).1 j • u_dir, by
              rw [mem_closedBall_zero_iff, hu_add]; exact mem_closedBall_zero_iff.mp q.1.2⟩, q.2) = q :=
            Prod.ext (Subtype.ext hu_add) rfl
          let sp := gSeam (tubedIdx ⟨k, j⟩ ht) ⟨u_dir, hu_s1⟩
          refine ⟨torusThickMap sp.1.1.1 sp.1.2.1 q.2.1, ⟨((sp.1.1, sp.1.2), q.2), ⟨?_, trivial⟩, rfl⟩, ?_⟩
          · exact sp.2.ge
          · rw [← hgq]; congr 1; apply congrArg handleToEuc4; exact hq_eq
      · have hsub : handleToEuc4 '' {p : StandardHandle | ∀ l, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖} ⊆
            V k ∩ {z : Euc4 | (δ k).1 j ≤ ‖(euc4ToEuc2Prod z).1 - (C k).u j‖} := by
          rintro _ ⟨p, hp, rfl⟩
          refine ⟨hKept_V k ⟨p, hRet_sub_Kept k hp, rfl⟩, ?_⟩
          change (δ k).1 j ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - (C k).u j‖
          rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp j
        refine subset_antisymm ?_ ?_
        · exact (Set.inter_subset_inter_left _ (Set.image_mono hsub)).trans (L_fill k j _).hinter_local.subset
        · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hmem_other : ∀ l : Fin (C k).g, (δ k).1 l ≤ ‖(p.1 : Euc 2) - (C k).u l‖ := fun l => by
            by_cases hlj : l = j
            · subst hlj; exact hp.ge
            · have hgap := (C k).size_gap (δ k) hlj
              have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
              rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
                norm_sub_rev ((C k).u j) ((C k).u l)] at htri
              linarith [show ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hp]
          refine ⟨⟨handleToEuc4 p, ⟨p, hmem_other, rfl⟩, rfl⟩, ?_⟩
          have hmem : (B.base k).F (ρ k) (handleToEuc4 p) ∈
              (B.base k).F (ρ k) '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (C k).u j‖ = (δ k).1 j}) :=
            ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
          rw [← (L_fill k j _).hinter_local] at hmem
          exact hmem.2
    hseam_open := fun j p hp hpv => by
      dsimp only [tMap]; split_ifs with ht
      · exact directV4_seam_open_of_collar_match (C k).u (δ k).1
          ((C k).size_pos (δ k)) ((C k).size_in (δ k)) ((C k).size_gap (δ k))
          (hV_open k) (hF_cd k) (hF_bij k)
          ((Set.image_mono fun _ hq => hRet_sub_Kept k hq).trans (hKept_V k))
          j (td (tubedIdx ⟨k, j⟩ ht)).b_q (ht_col_tubed k j ht) p hp hpv
      · obtain ⟨W, hW_open, hpW, hW_sub⟩ := (L_fill k j (hNotTubed_kept ht)).hseam_open_local p hp hpv
        have hp_norm : ‖(p.1 : Euc 2)‖ < 1 := by
          have htri := norm_add_le ((C k).u j) ((p.1 : Euc 2) - (C k).u j)
          rw [add_sub_cancel] at htri
          linarith [(C k).size_in (δ k) j, show ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hp]
        have hp_other : ∀ l : Fin (C k).g, l ≠ j → (δ k).1 l < ‖(p.1 : Euc 2) - (C k).u l‖ := fun l hlj => by
          have hgap := (C k).size_gap (δ k) hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - (C k).u l) ((p.1 : Euc 2) - (C k).u j)
          rw [show ((p.1 : Euc 2) - (C k).u l) - ((p.1 : Euc 2) - (C k).u j) = (C k).u j - (C k).u l by abel,
            norm_sub_rev ((C k).u j) ((C k).u l)] at htri
          linarith [show ‖(p.1 : Euc 2) - (C k).u j‖ = (δ k).1 j from hp]
        let Ugood : Set Euc4 :=
          V k ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
            ∀ l : Fin (C k).g, l ≠ j → (δ k).1 l < ‖(euc4ToEuc2Prod z).1 - (C k).u l‖}
        have hUgood_open : IsOpen Ugood := by
          have hEq : Ugood = V k ∩ ({z : Euc4 | ‖euc4FstCLM z‖ < 1} ∩
              ({z : Euc4 | ‖euc4SndCLM z‖ < 1} ∩
                ⋂ l : {l : Fin (C k).g // l ≠ j}, {z : Euc4 | (δ k).1 l.1 < ‖euc4FstCLM z - (C k).u l.1‖})) := by
            ext z; simp [Ugood, euc4FstCLM, euc4SndCLM]
          rw [hEq]
          exact (hV_open k).inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
            ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
              (isOpen_iInter_of_finite fun l =>
                isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))
        have hp_Ugood : handleToEuc4 p ∈ Ugood := by
          refine ⟨hKept_V k ⟨p, hKeptBall_sub_Kept k (hNotTubed_kept ht) hp.le, rfl⟩, ?_, ?_, fun l hlj => ?_⟩
          · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_norm
          · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_ball_zero_iff.mp hpv
          · rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp_other l hlj
        have hFUgood_open : IsOpen ((B.base k).F (ρ k) '' Ugood) :=
          isOpen_image_of_contMDiffOn_bijective_fderiv (hV_open k) (hF_cd k) (hF_bij k) hUgood_open
            inter_subset_left
        refine ⟨W ∩ ((B.base k).F (ρ k) '' Ugood), hW_open.inter hFUgood_open,
          ⟨hpW, ⟨handleToEuc4 p, hp_Ugood, rfl⟩⟩, ?_⟩
        rintro y ⟨hyW, ⟨z, hzGood, rfl⟩⟩
        rcases hW_sub hyW with (⟨z', ⟨hz'V, hz'gt, _⟩, hEq⟩ | hyTor) | hySeam
        · have hzz : z' = z := (hV_inj k) hz'V hzGood.1 hEq
          subst hzz
          left; left
          let q : StandardHandle :=
            (⟨(euc4ToEuc2Prod z').1, mem_closedBall_zero_iff.mpr hzGood.2.1.le⟩,
             ⟨(euc4ToEuc2Prod z').2, mem_closedBall_zero_iff.mpr hzGood.2.2.1.le⟩)
          refine ⟨handleToEuc4 q, ⟨q, ⟨⟨mem_ball_zero_iff.mpr hzGood.2.1,
            mem_ball_zero_iff.mpr hzGood.2.2.1⟩, fun l => ?_⟩, rfl⟩,
            congrArg ((B.base k).F (ρ k)) (euc2ProdToEuc4_euc4ToEuc2Prod z')⟩
          by_cases hlj : l = j
          · subst hlj; exact hz'gt
          · exact hzGood.2.2.2 l hlj
        · left; right; exact hyTor
        · right; exact hySeam }
  have hPunc_lt_one (k : Qv.Q.S.κ) (j : Fin (C k).g) (q : StandardHandle)
      (hq : ‖(q.1 : Euc 2) - (C k).u j‖ ≤ (δ k).1 j) : ‖(q.1 : Euc 2)‖ < 1 := by
    have htri := norm_add_le ((C k).u j) ((q.1 : Euc 2) - (C k).u j)
    rw [add_sub_cancel] at htri; linarith [(C k).size_in (δ k) j]
  have hLocBall_sub_N (k : Qv.Q.S.κ) (j : Fin (C k).g) (hk : plan.isKept ⟨k, j⟩) :
      (B.base k).F (ρ k) '' (handleToEuc4 '' {q : StandardHandle |
        ‖(q.1 : Euc 2) - (C k).u j‖ < (δ k).1 j ∧ (q.2 : Euc 2) ∈ OpenD2}) ⊆ N_kept k :=
    (Set.image_mono (Set.image_mono fun _ hq => hKeptBall_sub_Kept k hk hq.1.le)).trans
      ((hKept_sub_N k).trans interior_subset)
  let kind (k : Qv.Q.S.κ) (j : Fin (C k).g) :
      SwarmStage1PunctureKind Qv (C k) (δ k) ((B.base k).F (ρ k)) (t k) j :=
    if ht : plan.isTubed ⟨k, j⟩ then
      let p := tubedIdx ⟨k, j⟩ ht
      .parallelTorus p.1 (!(td p).sgnV1) (α_of p.1 p.2) (w_of p.1)
        (hα16 p.1 p.2) (hw_pos p.1) (hw32 p.1 p.2)
        (fun q => by
          change tMap k j (torusBasisAMap q) = _
          dsimp only [tMap]; rw [dif_pos ht]
          exact (hg_bA p q).trans ((T_glue p).basisA_eq q))
        (fun q => by
          change tMap k j (torusBasisBMap q) = _
          dsimp only [tMap]; rw [dif_pos ht]
          exact (hg_bB p q).trans ((T_glue p).basisB_eq q))
    else
      let hk := hNotTubed_kept ht
      .localFill (V k) (L_fill k j hk)
        (by change tMap k j = _; dsimp only [tMap]; rw [dif_neg ht])
        (by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
          have hpq : p = q := isEmbedding_handleToEuc4.injective
            ((hV_inj k) (hKept_V k ⟨q, hRet_sub_Kept k hq, rfl⟩)
              (hKept_V k ⟨p, hKeptBall_sub_Kept k hk hp.1.le, rfl⟩) hEq).symm
          subst hpq; linarith [hp.1, hq j])
        (fun j' hne => by
          change Disjoint _ (tMap k j' '' modelPuncturedTorus4D)
          dsimp only [tMap]; split_ifs with ht'
          · exact (hKeptBall_disj_glued k hk (tubedIdx ⟨k, j'⟩ ht')).mono_left
              (Set.image_mono (Set.image_mono fun _ hp => hp.1.le))
          · exact (hKeptBall_pw k hk (hNotTubed_kept ht') hne.symm).mono
              (Set.image_mono (Set.image_mono fun _ hp => hp.1.le)) (L_fill k j' _).htor_sub)
        (by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hCol
          exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p (hPunc_lt_one k j p hp.1.le) hCol)
        (fun m hmk => by
          rw [Set.disjoint_left]
          rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hCol
          exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).2 m hmk.symm p hCol)
        ((hNk_small k).mono (hLocBall_sub_N k j hk))
  let S1 : SwarmTorusStage1NeckHandoff Qv hLift := {
    δ := δ
    B := B
    ρ := ρ
    t := t
    torus_disj_foreign_base := fun k l hkl =>
      disjoint_iUnion_left.mpr fun j => by
        change Disjoint (tMap k j '' modelPuncturedTorus4D) (B.swarmRetainedBase ρ l)
        dsimp only [tMap]; split_ifs with ht
        · rw [Set.disjoint_left]
          rintro _ hmem ⟨_, ⟨q, hq, rfl⟩, hEq⟩
          obtain ⟨hks, _⟩ := hKept_hit_glued l (tubedIdx ⟨k, j⟩ ht) q (hRet_sub_Kept l hq) (hEq ▸ hmem)
          have hsk : (src (tubedIdx ⟨k, j⟩ ht).1 (tubedIdx ⟨k, j⟩ ht).2).1 = k :=
            congrArg Sigma.fst (htubedIdx_src ⟨k, j⟩ ht)
          exact hkl (hsk.symm.trans hks)
        · exact (hNk_pw hkl).mono
            (((L_fill k j _).htor_sub.trans (Set.image_mono (Set.image_mono fun _ hp =>
              hKeptBall_sub_Kept k (hNotTubed_kept ht) hp))).trans ((hKept_sub_N k).trans interior_subset))
            (B.swarmRetainedBase_sub ρ l)
    torus_pw_cross := fun k l hkl =>
      disjoint_iUnion_left.mpr fun j₁ => disjoint_iUnion_right.mpr fun j₂ =>
        ht_pw_all k j₁ l j₂ (fun h => hkl (congrArg Sigma.fst h))
    torus_own_collar := fun k j => by
      change Disjoint (tMap k j '' modelPuncturedTorus4D) _
      dsimp only [tMap]; split_ifs with ht
      · exact Disjoint.mono (hg_sub_base_cut (tubedIdx ⟨k, j⟩ ht)) (Set.image_subset_range _ _)
          (Disjoint.union_left (htd_disj_collar _ k)
            (((T_base _ _).disjoint_collars k).mono_left (Set.image_mono (directV4ThickTorusCut_subset_full _))))
      · rw [Set.disjoint_left]
        rintro y hy hCol
        rcases (L_fill k j _).htor_sub hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p (hPunc_lt_one k j p hp) hCol
    torus_foreign_collar := fun k l hkl j => by
      change Disjoint (tMap k j '' modelPuncturedTorus4D) _
      dsimp only [tMap]; split_ifs with ht
      · exact Disjoint.mono_left (hg_sub_base_cut (tubedIdx ⟨k, j⟩ ht))
          (Disjoint.union_left (htd_disj_collar _ l)
            (((T_base _ _).disjoint_collars l).mono_left (Set.image_mono (directV4ThickTorusCut_subset_full _))))
      · rw [Set.disjoint_left]
        rintro y hy hCol
        rcases (L_fill k j _).htor_sub hy with ⟨_, ⟨p, _, rfl⟩, rfl⟩
        exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).2 l hkl p hCol
    torus_small := fun k j => by
      change HasControlDiameter r (stage4LoopFillRadius_A3 η) (tMap k j '' modelPuncturedTorus4D)
      dsimp only [tMap]; split_ifs with ht
      · let p := tubedIdx ⟨k, j⟩ ht
        have hsub : gMap p '' modelPuncturedTorus4D ⊆
            (td p).tubeCompact ∪ ((T_glue p).torusMap '' swarmFullThickTorus4D) :=
          (hg_sub_cpt p).trans (union_subset_union_right _ (Set.image_mono fun _ hz => hz.1))
        refine (directV4_tube_union_parTorus_small Qv hLift (td p) ?_ ?_).mono hsub
        · intro s hs0 hs1
          have hlt := mem_ball_zero_iff.mp (hD_sub p.1 p.2 (interior_subset
            (hStrip_int p.1 p.2 s ⟨by linarith [hs0.1, hε_pos p.1], by linarith [hs0.2, hε_pos p.1]⟩
              (by linarith [hs1, hε_pos p.1]))))
          linarith
        · refine ⟨(Qv.Q.S.whitney p.1).core (z_of p.1 (α_of p.1 p.2)), ⟨_, rfl⟩,
            torusThickMap torusBaseE0 torusBaseE0 0,
            ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩, ?_⟩
          exact (T_glue p).puncture_center_eq.trans
            (hz_props p.1 (α_of p.1 p.2) ⟨hα_pos p.1 p.2, hα_le_max p.1 p.2⟩).2.2.2.symm
      · exact (hNk_small k).mono
          (((L_fill k j _).htor_sub.trans (Set.image_mono (Set.image_mono fun _ hp =>
            hKeptBall_sub_Kept k (hNotTubed_kept ht) hp))).trans ((hKept_sub_N k).trans interior_subset))
    kind := kind
    localFill_pw := fun k₁ j₁ k₂ j₂ hne => by
      dsimp only [kind]
      split_ifs with h1 h2 h2
      · trivial
      · trivial
      · trivial
      · by_cases hk : k₁ = k₂
        · subst hk
          exact (hKeptBall_pw k₁ (hNotTubed_kept h1) (hNotTubed_kept h2)
            (fun hj => hne (by rw [hj]))).mono
              (Set.image_mono (Set.image_mono fun _ hp => hp.1.le))
              (Set.image_mono (Set.image_mono fun _ hp => hp.1.le))
        · exact (hNk_pw hk).mono (hLocBall_sub_N k₁ j₁ (hNotTubed_kept h1))
            (hLocBall_sub_N k₂ j₂ (hNotTubed_kept h2))
    localFill_disj_foreign_stage1 := fun k l hkl j => by
      dsimp only [kind]; split_ifs with ht
      · trivial
      · refine Disjoint.union_right
          ((hNk_pw hkl).mono (hLocBall_sub_N k j (hNotTubed_kept ht)) (B.swarmRetainedBase_sub ρ l))
          (disjoint_iUnion_right.mpr fun j' => ?_)
        change Disjoint _ (tMap l j' '' modelPuncturedTorus4D)
        dsimp only [tMap]; split_ifs with ht'
        · exact (hKeptBall_disj_glued k (hNotTubed_kept ht) (tubedIdx ⟨l, j'⟩ ht')).mono_left
            (Set.image_mono (Set.image_mono fun _ hp => hp.1.le))
        · exact (hNk_pw hkl).mono (hLocBall_sub_N k j (hNotTubed_kept ht))
            (((L_fill l j' _).htor_sub.trans (Set.image_mono (Set.image_mono fun _ hp =>
              hKeptBall_sub_Kept l (hNotTubed_kept ht') hp))).trans ((hKept_sub_N l).trans interior_subset)) }
  exact ⟨{
    S1 := S1
    plan := plan
    par_bounds := fun k j => by
      change match kind k j with | .localFill .. => _ | .parallelTorus .. => _
      dsimp only [kind]; split_ifs with ht
      · exact ⟨ht, rfl, hα_pos _ _, hα_le_cap _ _, hα_le_200 _ _, hw_le_α8 _ _⟩
      · exact hNotTubed_kept ht
    par_sep_same_label := fun k₁ j₁ k₂ j₂ hne => by
      change match kind k₁ j₁, kind k₂ j₂ with
        | .parallelTorus .., .parallelTorus .. => _ | _, _ => True
      dsimp only [kind]; split_ifs with h1 h2 h2
      · intro hleq
        let p₁ := tubedIdx ⟨k₁, j₁⟩ h1
        let p₂ := tubedIdx ⟨k₂, j₂⟩ h2
        have hpne : p₁ ≠ p₂ := fun heq => hne (by
          rw [← htubedIdx_src ⟨k₁, j₁⟩ h1, ← htubedIdx_src ⟨k₂, j₂⟩ h2, heq])
        change p₁.1 = p₂.1 at hleq
        rcases p₁ with ⟨l₁, i₁⟩; rcases p₂ with ⟨l₂, i₂⟩
        dsimp only at hleq ⊢; subst hleq
        have hine : i₁ ≠ i₂ := fun hi => hpne (by rw [hi])
        rcases lt_or_gt_of_ne hine with hlt | hgt
        · exact Or.inl (hα_sep l₁ i₁ i₂ hlt)
        · exact Or.inr (hα_sep l₁ i₂ i₁ hgt)
      · trivial
      · trivial
      · trivial
    base_disj_allCaps := fun k =>
      (hKept_disj_caps k).mono_left (Set.image_mono (Set.image_mono fun _ hp => hRet_sub_Kept k hp))
    localFill_disj_allCaps_and_extra := fun k j => by
      change match kind k j with | .localFill .. => _ | .parallelTorus .. => True
      dsimp only [kind]; split_ifs with ht
      · trivial
      · exact ⟨(hKept_disj_caps k).mono_left (Set.image_mono (Set.image_mono fun _ hp =>
            hKeptBall_sub_Kept k (hNotTubed_kept ht) hp.1.le)),
          ((hKept_avoid k).2.2 j (hNotTubed_kept ht)).mono_left
            (Set.image_mono (Set.image_mono fun _ hp => hp.1.le))⟩
    torus_decomp_clear := fun k j => by
      change match kind k j with | .localFill .. => _ | .parallelTorus .. => _
      dsimp only [kind]; split_ifs with ht
      · let p := tubedIdx ⟨k, j⟩ ht
        refine ⟨(td p).tubeCompact, htd_disj_caps p, htd_disj_extra p, ?_⟩
        change tMap k j '' modelPuncturedTorus4D ⊆ _
        dsimp only [tMap]; rw [dif_pos ht]
        exact (hg_sub_cpt p).trans (union_subset_union_right _ (Set.image_mono fun _ hz => hz.1))
      · change Disjoint (tMap k j '' modelPuncturedTorus4D) _ ∧ Disjoint (tMap k j '' modelPuncturedTorus4D) _
        dsimp only [tMap]; rw [dif_neg ht]
        have hsub := (L_fill k j (hNotTubed_kept ht)).htor_sub
        exact ⟨(hKept_disj_caps k).mono_left (hsub.trans (Set.image_mono (Set.image_mono fun _ hp =>
            hKeptBall_sub_Kept k (hNotTubed_kept ht) hp))),
          ((hKept_avoid k).2.2 j (hNotTubed_kept ht)).mono_left hsub⟩ }⟩

/-- **UNCONDITIONAL OBLIGATION-1 CLOSER (`exists_swarm_directV4_stage1NeckHandoff`)**:
Every `Qv : P1APreparedStage3Output_v4 η P` with `hLift : SwarmCliffordModelLiftEq Qv` admits a
complete `SwarmTorusStage1NeckHandoff Qv hLift` (arbitrary Whitney self- and cross-intersections,
arbitrary non-embedded transverse caps, zero extra hypotheses!). -/
theorem exists_swarm_directV4_stage1NeckHandoff
    (Qv : P1APreparedStage3Output_v4 η P)
    (hLift : SwarmCliffordModelLiftEq Qv) :
    Nonempty (SwarmTorusStage1NeckHandoff Qv hLift) := by
  obtain ⟨pkg⟩ := exists_swarm_directV4_stage1Package Qv hLift
    (fun _ => 1 / 200) (fun _ => by norm_num) ∅ isClosed_empty (fun _ _ _ _ h => h)
  exact ⟨pkg.S1⟩

end Stage1Global

#print axioms exists_swarm_directV4_stage1Package
#print axioms exists_swarm_directV4_stage1NeckHandoff

end Poincare4DModern.Core
