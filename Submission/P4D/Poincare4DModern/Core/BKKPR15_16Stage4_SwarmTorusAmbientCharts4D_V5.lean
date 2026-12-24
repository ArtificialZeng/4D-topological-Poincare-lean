-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusAmbientCharts4D.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelLift4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusPreparation4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusCoreControl4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTubeGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Simultaneous separated parallel torus pieces before neck insertion

The canonical lift permits a simultaneous family of genuine ambient
parallel tori, one for each chosen puncture, with independently adjustable
positive normal widths. This file concerns the torus endpoints of the necks,
not a completed `P1ATorusChartPieces_piece_v5` (which requires the actual neck
and its seam with the retained base).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Positive separated offset bands, with room for arbitrarily smaller
widths in each band. The upper bound can be chosen before the finite
family, e.g. from a cap-intersection estimate. -/
theorem swarm_exists_parallel_bands (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ (α : Fin n → ℝ) (w : ℝ),
      0 < w ∧
      (∀ j, 0 < α j ∧ α j ≤ a ∧ α j ≤ 1 / 200 ∧ w ≤ α j / 8) ∧
      (∀ i j : Fin n, i < j → α i + 2 * w < α j - 2 * w) := by
  let s : ℝ := min a (1 / 200) / ((n : ℝ) + 1)
  have hs : 0 < s := div_pos (lt_min ha (by norm_num)) (by positivity)
  have hs_eq : ((n : ℝ) + 1) * s = min a (1 / 200) := by
    dsimp only [s]
    field_simp
  refine ⟨fun j => ((j.val : ℝ) + 1) * s, s / 16, by positivity, ?_, ?_⟩
  · intro j
    have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : j.val ≤ n := j.isLt.le
      have h : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hj1 : 1 ≤ (j.val : ℝ) + 1 := by
      have h : 0 ≤ (j.val : ℝ) := by positivity
      linarith
    have hle := mul_le_mul_of_nonneg_right hj hs.le
    rw [hs_eq] at hle
    refine ⟨by positivity, hle.trans (min_le_left _ _), hle.trans (min_le_right _ _), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hj1 hs.le]
  · intro i j hij
    have h : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    nlinarith [mul_le_mul_of_nonneg_right h hs.le]

section Ambient

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The actual torus endpoint chart family for all punctures, with
independently chosen signs and arbitrarily small positive widths.
Pairwise disjointness holds even for the filled torus thickenings, prior
to taking out the neck endpoint disks. -/
theorem swarm_exists_simultaneous_parallel_tori
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (n : Qv.Q.S.κ → ℕ) (a : Qv.Q.S.κ → ℝ) (ha : ∀ k, 0 < a k) :
    ∃ (α : ∀ k, Fin (n k) → ℝ) (w : Qv.Q.S.κ → ℝ),
      (∀ k, 0 < w k) ∧
      (∀ k j, 0 < α k j ∧ α k j ≤ a k ∧ α k j ≤ 1 / 200 ∧ w k ≤ α k j / 8) ∧
      ∀ (sgn : ∀ k, Fin (n k) → Bool) (ρ : ∀ k, Fin (n k) → ℝ)
        (hρ0 : ∀ k j, 0 < ρ k j) (_hρw : ∀ k j, ρ k j ≤ w k),
        ∃ (hα : ∀ k j, |α k j| ≤ 1 / 16) (hρ : ∀ k j, ρ k j ≤ 1 / 32)
          (t : ∀ k j, SwarmLiftedParallelTorus Qv k (sgn k j) (α k j) (ρ k j)
            (hα k j) (hρ0 k j) (hρ k j)),
          Pairwise (fun i j : Σ k, Fin (n k) =>
            Disjoint ((t i.1 i.2).torusMap '' swarmFullThickTorus4D)
              ((t j.1 j.2).torusMap '' swarmFullThickTorus4D)) := by
  classical
  choose α w hw hα hsep using fun k => swarm_exists_parallel_bands (n k) (ha k)
  refine ⟨α, w, hw, hα, ?_⟩
  intro sgn ρ hρ0 hρw
  have hα16 (k : Qv.Q.S.κ) (j : Fin (n k)) : |α k j| ≤ 1 / 16 := by
    rw [abs_of_pos (hα k j).1]
    linarith [(hα k j).2.2.1]
  have hρ8 (k : Qv.Q.S.κ) (j : Fin (n k)) : ρ k j ≤ α k j / 8 :=
    (hρw k j).trans (hα k j).2.2.2
  have hρ32 (k : Qv.Q.S.κ) (j : Fin (n k)) : ρ k j ≤ 1 / 32 := by
    linarith [hρ8 k j, (hα k j).2.2.1]
  refine ⟨hα16, hρ32, fun k j => swarmLiftParTorus Qv hLift k (sgn k j)
    (hα16 k j) (hρ0 k j) (hρ32 k j), ?_⟩
  rintro ⟨k,i⟩ ⟨l,j⟩ hne
  by_cases hkl : k = l
  · subst l
    have hij : i ≠ j := fun h => hne (by subst j; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact swarmLiftParTorus_disjoint_same_label Qv hLift k (sgn k i) (sgn k j)
        (hα k i).1 (hα k i).2.2.1 (hρ0 k i) (hρ8 k i)
        (hα k j).1 (hα k j).2.2.1 (hρ0 k j) (hρ8 k j)
        (by linarith [hsep k i j hlt, hρw k i, hρw k j])
    · exact (swarmLiftParTorus_disjoint_same_label Qv hLift k (sgn k j) (sgn k i)
        (hα k j).1 (hα k j).2.2.1 (hρ0 k j) (hρ8 k j)
        (hα k i).1 (hα k i).2.2.1 (hρ0 k i) (hρ8 k i)
        (by linarith [hsep k j i hgt, hρw k i, hρw k j])).symm
  · exact swarmLiftParTorus_disjoint_diff_label Qv hLift hkl (sgn k i) (sgn l j)
      (hα16 k i) (hρ0 k i) (hρ32 k i) (hα16 l j) (hρ0 l j) (hρ32 l j)


/-- Local finiteness of the actual corner chart balls, including their
closing disks. The anchors are the private hits on the locally finite
original transverse capped-surface family, not the new torus charts. -/
theorem _root_.Poincare4DModern.Core.P1APreparedStage3Output_v5.swarm_corner_balls_lf
    (Qv : P1APreparedStage3Output_v5 η P) :
    LocallyFinite (fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.imgBall) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hq (k : Qv.Q.S.κ) : Qv.Q.q k ∈ (Qv.Q.transverseSurface k).carrier := by
    have h : Qv.Q.q k ∈ (Qv.Q.transverseSurface k).body.coreSurface ∩
        Set.range (Qv.Q.S.whitney k).core := by
      rw [Qv.Q.body_hit k]
      exact Set.mem_singleton _
    exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.coreSurface_subset h.1))
  have hq_img (k : Qv.Q.S.κ) : Qv.Q.q k ∈ (Qv.Q.cornerChart k).chart.imgBall := by
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse k
    rw [hq_eq]
    have hcp : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall
      (Qv.Q.cornerChart k).scale_four.le ⟨_, hcp, rfl⟩
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
  intro R
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (stage4PieceRadius_A3 η) R
  refine ⟨R + C, ?_⟩
  intro k x hx hxr
  have hd := ((Qv.Q.cornerChart k).imgBall_small x hx (Qv.Q.q k) (hq_img k)).le.trans
    (hC _ hxr)
  have hd' : |(r x).1 - (r (Qv.Q.q k)).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd
  exact ⟨Qv.Q.q k, hq k, by linarith [(abs_le.mp hd').1]⟩

/-- The actual pre-surgery body obstacle including all closed torus
carriers is closed, even without canonical lift identifications. This
makes the controlled filling avoidance in Clause 6 a genuine closed-set
clearance hypothesis. -/
theorem _root_.Poincare4DModern.Core.P1APreparedStage3Output_v5.swarm_bodyObstacle_v4_closed
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed Qv.Q.bodyObstacle_v4 := by
  have hsub (k : Qv.Q.S.κ) :
      Qv.swarmClosedTorusCarrier k ⊆ (Qv.Q.cornerChart k).chart.imgBall :=
    (union_subset (Qv.Q.body_chart k) (Qv.Q.puncture_chart k)).trans
      ((Qv.Q.clifford k).tubNhd_subset.trans
        ((Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le))
  have hlf := Qv.swarm_corner_balls_lf.subset hsub
  exact (Qv.Q.S.isClosed_obstacleW.union
    ((Qv.Q.S.outerCollar_lf.subset (fun _ => Set.image_subset_range _ _)).isClosed_iUnion
      fun k => (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed)).union
    (hlf.isClosed_iUnion fun k => (Qv.swarm_closed_torus_carrier_compact k).isClosed)

/-- The actual punctured torus model is compact. -/
theorem swarm_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  exact (hcl.isCompact.prod isCompact_univ).image hcont

/-- All original Whitney cores and all protected outer collars, including
their full thicknesses, are closed together with the Stage 3 obstacle. -/
def _root_.Poincare4DModern.Core.P1APreparedStage3Output_v5.swarmPreTubeObstacle
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ k, Set.range (Qv.Q.S.whitney k).core) ∪
    (⋃ k, Set.range (Qv.Q.S.outerCollar k).collarMap)

theorem _root_.Poincare4DModern.Core.P1APreparedStage3Output_v5.swarm_preTubeObstacle_closed
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed Qv.swarmPreTubeObstacle := by
  have hWlf := Qv.Q.S.whitney_lf.subset fun k => (Qv.Q.S.whitney k).range_core_subset
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  exact (Qv.Q.S.isClosed_obstacleW.union (hWlf.isClosed_iUnion
    fun k => (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed)).union
    (Qv.Q.S.outerCollar_lf.isClosed_iUnion
      fun k => (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed)

/-- For the simultaneously selected torus endpoints, choose compact,
small ambient neighborhoods disjoint from *all* original Whitney cores,
all outer collars and the original obstacle, and from the neighborhoods
of every other endpoint. This is distinct from neck routing, which
must cross from the base to these neighborhoods. -/
theorem swarm_exists_parallel_torus_neighborhoods
    (Qv : P1APreparedStage3Output_v5 η P)
    {n : Qv.Q.S.κ → ℕ}
    {sgn : ∀ k, Fin (n k) → Bool} {α ρ : ∀ k, Fin (n k) → ℝ}
    {hα : ∀ k j, |α k j| ≤ 1 / 16} {hρ0 : ∀ k j, 0 < ρ k j}
    {hρ : ∀ k j, ρ k j ≤ 1 / 32}
    (t : ∀ k j, SwarmLiftedParallelTorus Qv k (sgn k j) (α k j) (ρ k j)
      (hα k j) (hρ0 k j) (hρ k j))
    (hpw : Pairwise (fun i j : Σ k, Fin (n k) =>
      Disjoint ((t i.1 i.2).torusMap '' swarmFullThickTorus4D)
        ((t j.1 j.2).torusMap '' swarmFullThickTorus4D))) :
    ∃ N : (Σ k, Fin (n k)) → Set M,
      (∀ i, IsCompact (N i)) ∧
      (∀ i, (t i.1 i.2).torusMap '' modelPuncturedTorus4D ⊆ interior (N i)) ∧
      (∀ i, Disjoint (N i) Qv.swarmPreTubeObstacle) ∧
      Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ i, HasControlDiameter r (stage4LoopFillRadius_A3 η) (N i)) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let A (i : Σ k, Fin (n k)) := (t i.1 i.2).torusMap '' modelPuncturedTorus4D
  have hsub (i : Σ k, Fin (n k)) :
      A i ⊆ (Qv.Q.cornerChart i.1).chart.imgBall :=
    (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D).trans
      ((t i.1 i.2).subset_body_union_puncture.trans
        ((union_subset (Qv.Q.body_chart i.1) (Qv.Q.puncture_chart i.1)).trans
          ((Qv.Q.clifford i.1).tubNhd_subset.trans
            ((Qv.Q.cornerChart i.1).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart i.1).scale_four.le))))
  have hlf : LocallyFinite A := by
    intro x
    obtain ⟨U, hU, hfin⟩ := Qv.swarm_corner_balls_lf x
    refine ⟨U, hU, (hfin.sigma (t := fun k => (Set.univ : Set (Fin (n k)))) (fun _ _ => Set.toFinite _)).subset ?_⟩
    intro i hi
    exact ⟨hi.mono (inter_subset_inter_left U (hsub i)), Set.mem_univ _⟩
  have hcpt (i : Σ k, Fin (n k)) : IsCompact (A i) :=
    swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      ((t i.1 i.2).htor_cd.continuousOn.mono (t i.1 i.2).htor_dom)
  have hclear (i : Σ k, Fin (n k)) : Disjoint (A i) Qv.swarmPreTubeObstacle := by
    have hs := Set.image_mono (f := (t i.1 i.2).torusMap) modelPuncturedTorus4D_subset_swarmFullThickTorus4D
    refine ((t i.1 i.2).disjoint_obstacle.mono_left hs |>.union_right ?_).union_right
      (disjoint_iUnion_right.mpr fun l => ((t i.1 i.2).disjoint_collars l).mono_left hs)
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases h : l = i.1
    · subst l
      exact (t i.1 i.2).punctured_disjoint_own_whitney
    · exact ((t i.1 i.2).disjoint_foreign_whitney l h).mono_left hs
  have hsmall (i : Σ k, Fin (n k)) :
      HasControlDiameter r (chainControlRadius (stage4LoopFillRadius_A3 η) 3 (by omega)) (A i) :=
    hasControlDiameter_mono_radius
      (fun x => chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η) (by omega) (by omega) (by omega) x)
      ((t i.1 i.2).small.mono (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))
  exact exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r
    Qv.swarm_preTubeObstacle_closed hcpt hclear
    (fun _ _ h => (hpw h).mono (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)
      (Set.image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D)) hlf hsmall

end Ambient



end SwarmV5

end Poincare4DModern.Core
