import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossPrepared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Separated retained-base control for the Stage 4 torus assembly

This isolates the estimates for the base from the construction of the tori,
higher stages and fresh dual. No additional geometric existence is assumed
for the retained bases.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section RetainedBase

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Q : P1APreparedStage3Output_piece η P}
  {C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k}
  {δ : ∀ k : Q.S.κ, (C k).Sizes}
  (B : P1ASeparatedBaseFamilies_piece Q C δ)
  (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)

/-- The retained base, including its puncture seams and outer boundary. -/
def P1ASeparatedBaseFamilies_piece.swarmRetainedBase (k : Q.S.κ) : Set M :=
  (B.base k).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle |
    ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc 2) - (C k).u j‖})

/-- The actual retained base lies in its own selected compact neighborhood. -/
theorem P1ASeparatedBaseFamilies_piece.swarmRetainedBase_sub (k : Q.S.κ) :
    B.swarmRetainedBase ρ k ⊆ B.N k :=
  (B.base_sub k (ρ k)).trans interior_subset

theorem P1ASeparatedBaseFamilies_piece.swarmRetainedBase_pw :
    Pairwise (Disjoint on B.swarmRetainedBase ρ) :=
  fun k l hkl => (B.N_separated hkl).mono
    (B.swarmRetainedBase_sub ρ k) (B.swarmRetainedBase_sub ρ l)

theorem P1ASeparatedBaseFamilies_piece.swarmRetainedBase_small (k : Q.S.κ) :
    HasControlDiameter r (stage4LoopFillRadius_A3 η) (B.swarmRetainedBase ρ k) :=
  (B.N_small k).mono (B.swarmRetainedBase_sub ρ k)

theorem P1ASeparatedBaseFamilies_piece.swarmRetainedBase_clear (k : Q.S.κ) :
    Disjoint (B.swarmRetainedBase ρ k) (stage3WhitneyObstacle P Q.S.F') :=
  (B.N_clear k).mono_left (B.swarmRetainedBase_sub ρ k)

/-- The existing collar-safe thinning excludes every foreign collar on
the entire retained base. -/
theorem P1ASeparatedBaseFamilies_piece.swarmRetainedBase_foreign
    (k l : Q.S.κ) (hkl : k ≠ l) :
    Disjoint (B.swarmRetainedBase ρ k) (Set.range (Q.S.outerCollar l).collarMap) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
  exact (B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2 |>.2 l hkl p

/-- The only part of the retained base allowed in its own closed outer
half collar is the prescribed attaching region. -/
theorem P1ASeparatedBaseFamilies_piece.swarmRetainedBase_own
    (k : Q.S.κ) :
    Disjoint (B.swarmRetainedBase ρ k \ Set.range (Q.S.b_W k).map)
      ((Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨_, ⟨p, _, rfl⟩, rfl⟩, hnot⟩
  have hle : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hlt : ‖(p.1 : Euc 2)‖ < 1 := by
    by_contra! hge
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)⟩
    apply hnot
    refine ⟨q, ?_⟩
    exact (B.base k).chartOK (ρ k) |>.2.2.2.2.2.2.1 q |>.symm
  exact (B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2 |>.1 p hlt

/-- Each puncture seam really belongs to the retained base and the
corresponding torus image. This derives the incidence needed for the
star-union estimate from the exact gluing field, not from a proximity
assumption. -/
theorem P1ASeparatedBaseFamilies_piece.swarmTorusMeetsBase
    (k : Q.S.κ) (t : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (j : Fin (C k).g) :
    (B.swarmRetainedBase ρ k ∩ t.torusMap j '' modelPuncturedTorus4D).Nonempty := by
  rw [P1ASeparatedBaseFamilies_piece.swarmRetainedBase, t.hbase_inter_torus]
  let u : Euc 2 := (C k).u j + (δ k).1 j • (basePointS1 : Euc 2)
  have hu : ‖u‖ ≤ 1 := by
    calc
      ‖u‖ ≤ ‖(C k).u j‖ + ‖(δ k).1 j • (basePointS1 : Euc 2)‖ := norm_add_le _ _
      _ = ‖(C k).u j‖ + (δ k).1 j := by
        rw [norm_smul, Real.norm_of_nonneg ((C k).size_pos (δ k) j).le,
          mem_sphere_zero_iff_norm.mp basePointS1.2, mul_one]
      _ ≤ 1 := ((C k).size_in (δ k) j).le
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨_, ⟨handleToEuc4 p, ⟨p, ?_, rfl⟩, rfl⟩⟩
  change ‖u - (C k).u j‖ = (δ k).1 j
  dsimp only [u]
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((C k).size_pos (δ k) j).le,
    mem_sphere_zero_iff_norm.mp basePointS1.2, mul_one]

/-- Every Stage 1 thickening is precisely its retained base union the
torus-chart images, enabling independent control of the two types of pieces. -/
theorem P1ASeparatedBaseFamilies_piece.swarmStage1_eq
    (k : Q.S.κ) (t : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))) :
    (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t).stage.toThickened.thickening =
      B.swarmRetainedBase ρ k ∪ ⋃ j, t.torusMap j '' modelPuncturedTorus4D := by
  exact (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t).stage_thickening_eq

/-- Stage 1 size is obtained from a single star-union around the retained
base. Torus pieces at the loop-fill scale suffice. -/
theorem P1ASeparatedBaseFamilies_piece.swarmStage1_small
    (k : Q.S.κ) (t : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (hTorSmall : ∀ j, HasControlDiameter r (stage4LoopFillRadius_A3 η)
      (t.torusMap j '' modelPuncturedTorus4D)) :
    HasControlDiameter r (stage4CapSepRadius_A3 η)
      (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t).stage.toThickened.thickening := by
  rw [B.swarmStage1_eq ρ k t]
  have hle : ∀ x, stage4LoopFillRadius_A3 η x ≤
      chainControlRadius (stage4CapSepRadius_A3 η) 3 (by omega) x := by
    intro x
    exact chainControlRadius_antitone_N _ (by omega) (by omega) (by omega) x
  exact hasControlDiameter_star_union
    (hasControlDiameter_mono_radius hle (B.swarmRetainedBase_small ρ k))
    (fun j => hasControlDiameter_mono_radius hle (hTorSmall j))
    (B.swarmTorusMeetsBase ρ k t)

/-- Only the newly attached torus pieces need fresh cross-index separation;
the retained-base pair is already disjoint by construction. -/
theorem P1ASeparatedBaseFamilies_piece.swarmStage1_pw
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (hTB : ∀ k l, k ≠ l → Disjoint (⋃ j, (t k).torusMap j '' modelPuncturedTorus4D)
      (B.swarmRetainedBase ρ l))
    (hTT : Pairwise fun k l => Disjoint (⋃ j, (t k).torusMap j '' modelPuncturedTorus4D)
      (⋃ j, (t l).torusMap j '' modelPuncturedTorus4D)) :
    Pairwise (Disjoint on fun k =>
      (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage.toThickened.thickening) := by
  intro k l hkl
  change Disjoint
    (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage.toThickened.thickening
    (P1ATorusChartPieces_piece.tubing (B.base l) (ρ l) (t l)).stage.toThickened.thickening
  rw [B.swarmStage1_eq ρ k (t k), B.swarmStage1_eq ρ l (t l)]
  exact (Disjoint.union_right (B.swarmRetainedBase_pw ρ hkl) (hTB l k hkl.symm).symm).union_left
    (Disjoint.union_right (hTB k l hkl) (hTT hkl))

/-- Own closed-half collar clearance for Stage 1 follows from the original
thinning and the torus-piece clearance. -/
theorem P1ASeparatedBaseFamilies_piece.swarmStage1_own
    (k : Q.S.κ) (t : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (hTor : ∀ j, Disjoint (t.torusMap j '' modelPuncturedTorus4D)
      ((Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)) :
    Disjoint ((P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t).stage.toThickened.thickening \
      Set.range (Q.S.b_W k).map) ((Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
  rw [B.swarmStage1_eq ρ k t]
  exact ((B.swarmRetainedBase_own ρ k).union_left (disjoint_iUnion_left.mpr hTor)).mono_left
    (fun _ h => h.1.elim (fun hB => Or.inl ⟨hB, h.2⟩) Or.inr)

/-- Foreign full-collar clearance for the assembled Stage 1 thickening. -/
theorem P1ASeparatedBaseFamilies_piece.swarmStage1_foreign
    (k l : Q.S.κ) (hkl : k ≠ l)
    (t : P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (hTor : ∀ j, Disjoint (t.torusMap j '' modelPuncturedTorus4D)
      (Set.range (Q.S.outerCollar l).collarMap)) :
    Disjoint (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) t).stage.toThickened.thickening
      (Set.range (Q.S.outerCollar l).collarMap) := by
  rw [B.swarmStage1_eq ρ k t]
  exact (B.swarmRetainedBase_foreign ρ k l hkl).union_left (disjoint_iUnion_left.mpr hTor)

end RetainedBase

/-- Even before identifying the final v4 input radius, the iterated piece
scale has enough room for four successive three-link star-union operations
below the target grope radius. -/
lemma swarmTorusTwoRoundChainBudget (η : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4PieceRadius_A3 (stage4PieceRadius_A3 η)) t ≤
      chainControlRadius
        (chainControlRadius
          (chainControlRadius
            (chainControlRadius (stage4GropeTargetRadius_A3 η) 3 (by omega))
            3 (by omega)) 3 (by omega)) 3 (by omega) t := by
  have hsmall (ε : ControlRadius) :
      stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  have hp := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η))
  have hpp := hsmall (stage4PieceRadius_A3 η)
  have hp₀ := stage4PieceRadius_eq_div_A3 η t
  repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
    (chainControlRadius_one_lipschitz _ (by omega))]
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (stage4GropeTargetRadius_one_lipschitz_A3 η)]
  norm_num at *
  linarith [(stage4GropeTargetRadius_A3 η).pos t]

#print axioms P1ASeparatedBaseFamilies_piece.swarmRetainedBase_sub
#print axioms P1ASeparatedBaseFamilies_piece.swarmRetainedBase_pw
#print axioms P1ASeparatedBaseFamilies_piece.swarmRetainedBase_small
#print axioms P1ASeparatedBaseFamilies_piece.swarmRetainedBase_clear
#print axioms P1ASeparatedBaseFamilies_piece.swarmRetainedBase_foreign
#print axioms P1ASeparatedBaseFamilies_piece.swarmRetainedBase_own
#print axioms P1ASeparatedBaseFamilies_piece.swarmTorusMeetsBase
#print axioms P1ASeparatedBaseFamilies_piece.swarmStage1_eq
#print axioms P1ASeparatedBaseFamilies_piece.swarmStage1_small
#print axioms P1ASeparatedBaseFamilies_piece.swarmStage1_pw
#print axioms P1ASeparatedBaseFamilies_piece.swarmStage1_own
#print axioms P1ASeparatedBaseFamilies_piece.swarmStage1_foreign
#print axioms swarmTorusTwoRoundChainBudget

end Poincare4DModern.Core
