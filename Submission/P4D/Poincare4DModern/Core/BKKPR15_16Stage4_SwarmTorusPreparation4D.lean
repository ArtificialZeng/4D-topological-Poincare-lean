import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Interface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusBaseControl4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Unconditional v4 preparation and local-fill applicability audit

The retained Whitney bases and the original cap clearance transfer are
available without identifying the abstract Clifford model with its canonical
Euclidean lift. The full-handle local-fill constructor, however, cannot be
applied to a Whitney handle with a self double point: normal thinning fixes
the whole core, including the removed puncture centres.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Preparation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The actual puncture sizes and separated base charts in the v4 target
are available unconditionally, at the original fine input scale. -/
theorem swarmV4_exists_separated_thinned_bases
    (Qv : P1APreparedStage3Output_v4 η P) :
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ),
      Nonempty (∀ k : Qv.Q.S.κ, (B.base k).Thinning) := by
  classical
  let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let δ (k : Qv.Q.S.κ) : (C k).Sizes :=
    ⟨(C k).radiusMax, fun j => ⟨(C k).radiusMax_pos j, le_rfl⟩⟩
  obtain ⟨B⟩ := Qv.Q.nonempty_separatedBaseFamilies Qv.crossGeneric Qv.badCentral δ
  exact ⟨δ, B, ⟨fun k => ⟨(B.base k).ρmax, (B.base k).ρmax_pos, le_rfl⟩⟩⟩

variable {Q : P1APreparedStage3Output_piece η P}
  {C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k}
  {δ : ∀ k : Q.S.κ, (C k).Sizes}
  (B : P1ASeparatedBaseFamilies_piece Q C δ)
  (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)

/-- Thinning preserves the actual whole Whitney core, not only its
retained portion. -/
theorem P1ASeparatedBaseFamilies_piece.swarmF_core_eq
    (k : Q.S.κ) (x : ClosedD2) :
    (B.base k).F (ρ k) (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      (Q.S.whitney k).core x := by
  unfold P1ABaseFamily_piece.F
  rw [Function.comp_apply, preparedThinMap_core_eq_A3, (Q.S.whitney k).extMap_eq]
  rfl

/-- A genuine Whitney self double point rules out the full-handle
injectivity required by `exists_all_local_torus_and_stage2`, for *all*
choices of puncture sizes, separated base families and thinnings. -/
theorem P1ASeparatedBaseFamilies_piece.swarm_not_full_inj_of_self_hit
    (k : Q.S.κ) {x y : ClosedD2} (hxy : x ≠ y)
    (hhit : (Q.S.whitney k).core x = (Q.S.whitney k).core y) :
    ¬ Set.InjOn ((B.base k).F (ρ k)) (Set.range handleToEuc4) := by
  intro hInj
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let q : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have heq : (B.base k).F (ρ k) (handleToEuc4 p) =
      (B.base k).F (ρ k) (handleToEuc4 q) :=
    (B.swarmF_core_eq ρ k x).trans (hhit.trans (B.swarmF_core_eq ρ k y).symm)
  exact hxy (congrArg Prod.fst (isEmbedding_handleToEuc4.injective
    (hInj ⟨p, rfl⟩ ⟨q, rfl⟩ heq)))

/-- Likewise, distinct Whitney handles with a core coincidence retain
intersecting full-handle images after every normal thinning. This does not
contradict retained-base separation, which removes the bad preimages. -/
theorem P1ASeparatedBaseFamilies_piece.swarm_full_images_meet_of_hit
    (k l : Q.S.κ) (x y : ClosedD2)
    (hhit : (Q.S.whitney k).core x = (Q.S.whitney l).core y) :
    (((B.base k).F (ρ k) '' Set.range handleToEuc4) ∩
      ((B.base l).F (ρ l) '' Set.range handleToEuc4)).Nonempty := by
  refine ⟨(Q.S.whitney k).core x, ?_, ?_⟩
  · exact ⟨_, ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
      B.swarmF_core_eq ρ k x⟩
  · exact ⟨_, ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
      (B.swarmF_core_eq ρ l y).trans hhit.symm⟩

/-- The private dual hit remains on the retained base for every admissible
puncture size and every thinning, and the hit preimage avoids the seams
strictly. -/
theorem P1ASeparatedBaseFamilies_piece.swarm_private_hit_retained
    (k : Q.S.κ) :
    ∃ x : ClosedD2, (Q.S.whitney k).core x = Q.q k ∧
      0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < Q.bandStart k ∧
      (∀ j, (δ k).1 j < ‖(x : Euc 2) - (C k).u j‖) ∧
      Q.q k ∈ B.swarmRetainedBase ρ k := by
  obtain ⟨x, hx, hpos, hroom, _⟩ := Q.private_hit_room k
  have hgap (j : Fin (C k).g) := ((δ k).2 j).2.trans_lt ((C k).private_hit_clear x hx j)
  refine ⟨x, hx, hpos, hroom, hgap, ?_⟩
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  exact ⟨handleToEuc4 p, ⟨p, fun j => (hgap j).le, rfl⟩,
    (B.swarmF_core_eq ρ k x).trans hx⟩

/-- Full framing of every selected original cap is in the transverse
carrier, with the actual v4 framing equality. -/
theorem P1APreparedStage3Output_v4.swarm_cap_range_sub_carrier
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k)) :
    Set.range (Qv.capSmooth k j).disc.framing ⊆ (Qv.Q.transverseSurface k).carrier := by
  rw [Qv.capSmooth_eq k j]
  rcases j with i | i
  · exact (subset_iUnion (fun i => Set.range ((Qv.Q.transverseSurface k).capA i).framing) i).trans
      (subset_union_right.trans subset_union_left)
  · exact (subset_iUnion (fun i => Set.range ((Qv.Q.transverseSurface k).capB i).framing) i).trans
      subset_union_right

/-- Every model parallel subcap inherits control and the full obstacle,
Whitney, collar, puncture, and foreign body clearances from v4, without
the canonical Clifford-lift identification. This does not assert
clearance from other parallel cap copies. -/
theorem P1APreparedStage3Output_v4.swarm_par_subcap_clearances
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    (j : PreparedCapIndex (Qv.Q.transverseSurface k))
    (sgn : Bool) {o w : ℝ} (ho : |o| ≤ 1 / 2) (hw : 0 < w) (hw' : w ≤ 1 / 32) :
    let R := Set.range ((Qv.capSmooth k j).swarmParSubCap sgn ho hw hw').disc.framing
    HasControlDiameter r (stage4PieceRadius_A3 η) R ∧
    Disjoint R (stage3WhitneyObstacle P Qv.Q.S.F') ∧
    Disjoint R (⋃ l, Set.range (Qv.Q.S.whitney l).core) ∧
    (∀ l, Disjoint R (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
    (∀ l, Disjoint R (Set.range (Qv.Q.torusPuncture l).framing)) ∧
    (∀ l, k ≠ l → Disjoint R (Qv.Q.transverseSurface l).body.thickening) := by
  dsimp only
  have hsub := (Qv.capSmooth k j).swarmParSubCap_range_subset sgn ho hw hw'
  have hcar := hsub.trans (Qv.swarm_cap_range_sub_carrier k j)
  have hprep : Set.range ((Qv.capSmooth k j).swarmParSubCap sgn ho hw hw').disc.framing ⊆
      Set.range (preparedCapFraming (Qv.Q.transverseSurface k) j) := by
    rw [← Qv.capSmooth_eq k j]
    exact hsub
  exact ⟨(Qv.Q.transverse_small k).mono hcar,
    (Qv.Q.transverseSurface k).disjoint_K.mono_left hcar,
    (Qv.Q.final_cap_whitney_clear k j).mono_left hprep,
    fun l => (Qv.Q.transverse_full_collar_clear k l).mono_left hcar,
    fun l => (Qv.cap_puncture_clear k l j).mono_left hprep,
    fun l hkl => (Qv.cap_foreign_body_clear k l hkl j).mono_left hprep⟩

end Preparation

#print axioms swarmV4_exists_separated_thinned_bases
#print axioms P1ASeparatedBaseFamilies_piece.swarmF_core_eq
#print axioms P1ASeparatedBaseFamilies_piece.swarm_not_full_inj_of_self_hit
#print axioms P1ASeparatedBaseFamilies_piece.swarm_full_images_meet_of_hit
#print axioms P1ASeparatedBaseFamilies_piece.swarm_private_hit_retained
#print axioms P1APreparedStage3Output_v4.swarm_cap_range_sub_carrier
#print axioms P1APreparedStage3Output_v4.swarm_par_subcap_clearances

end Poincare4DModern.Core
