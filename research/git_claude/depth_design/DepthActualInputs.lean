import ActualMultiChildPattern
import TargetActualFullProduct

/-!
# CL-ACTUAL-DEPTH-DESIGN, CP0 (part 1): the actual window product discharges `hPhi`

Root dispatch `8bac9e4f6`. Codex PROVED the original `FullProductExists s` at both signs:
`Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting.actualFullProductExists` (`adad090db`, module
`TargetActualFullProduct`). It is used here exactly as compiled. Every earlier conditional result of CL-ACTUAL-BOUNDARY-PSI
and CL-ACTUAL-MULTICHILD-FRAMED becomes unconditional, with no other change:

* `corrected_signed_framed_checkpoint`: the corrected one-child signed framed checkpoint (boundary-psi CP3);
* `multiChildFramed`, `correctedMultiChild`: the simultaneous multi-child comparison (CP2) for every finite signed parent;
* `multiChildFramed_counts_actual`, `tree_multiChildFramed_actual`: the comparison at every node of every level tree (MC3);
* `nodePattern`, `tree_nodePattern_actual`: the pattern form rel boundary (MC4);
* `framedFace_one`: the `n = 1` consistency (CP2 at one child).

It also records the basic actual-pattern facts that the depth recursion uses: `patternAct` is a continuous injection,
and `patternStd = P ∘ patternAct` for the node pattern `P`, so it is one too. Not claimed: Casson standardness, DET,
Poincaré, or anything beyond these finite statements.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualMultiChildFramed

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex childCount)

variable {n : ℕ}

/-- **Codex's actual window product** (`adad090db`), at both signs. -/
theorem fullProduct (s : Bool) : ActualBoundaryPsi.TargetWindowProduct.FullProductExists s :=
  ActualBoundaryPsi.TargetWindowSignedQuadrantPasting.actualFullProductExists s

/-- **The corrected one-child signed framed checkpoint**, now unconditional (CL-ACTUAL-BOUNDARY-PSI CP3). -/
theorem corrected_signed_framed_checkpoint : CorrectedSignedFramedCheckpoint true :=
  ActualBoundaryPsi.corrected_signed_framed_checkpoint_of_product fullProduct

/-- The one-child ψ data at either sign, unconditionally. -/
theorem nonempty_localPsi_actual (s : Bool) : Nonempty (LocalPsi s) :=
  nonempty_localPsi s (fullProduct s)

/-- The one-child framed face statement at gauge `rL = true`, `rN = s`, through the `n = 1` multi-child gluing. -/
theorem framedFace_one (s : Bool) : FramedFaceStatement (actualCoface s) (ActualBoundaryPsi.target s true s) :=
  framedFace_of_multiChild_one s (nonempty_localPsi_actual s).some

/-- **The simultaneous multi-child framed comparison (CP2), unconditionally.** -/
theorem multiChildFramed (sign : Fin n → Bool) : MultiChildFramedStatement sign (fun _ => true) sign :=
  multiChildFramed_of_product sign (fun _ => fullProduct _)

/-- The multi-child checkpoint for every finite signed parent, unconditionally. -/
theorem correctedMultiChild : CorrectedMultiChildCheckpoint :=
  correctedMultiChild_of_product fullProduct

/-- MC3 unconditionally: arbitrary child kink counts. -/
theorem multiChildFramed_counts_actual (sign : Fin n → Bool) (count : Fin n → ℕ) :
    ∃ H : BoundarySphere n ≃ₜ BoundarySphere n,
      (∀ p : FiniteKinkPorts.OuterTorus n, H (parentOuterN p) = parentOuterN p) ∧
      ∀ (k : Fin n) (a : Parameters),
        ∃ ha : CassonDesignRealization.ArbitraryTree.cap sign k (count k) (cofaceParam (count k) a) ∈ boundarySet n,
          (H ⟨_, ha⟩).val = multiTarget sign (fun _ => true) sign k a :=
  multiChildFramed_counts sign count (fun _ => fullProduct _)

/-- MC3 unconditionally: every node of every level tree. -/
theorem tree_multiChildFramed_actual (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    ∃ H : BoundarySphere (T.kinkCount d v) ≃ₜ BoundarySphere (T.kinkCount d v),
      (∀ p : FiniteKinkPorts.OuterTorus (T.kinkCount d v), H (parentOuterN p) = parentOuterN p) ∧
      ∀ (k : Fin (T.kinkCount d v)) (a : Parameters), ∃ ha : treeCoface T d v k a ∈ boundarySet _,
        (H ⟨treeCoface T d v k a, ha⟩).val = multiTarget (T.sign d v) (fun _ => true) (T.sign d v) k a :=
  tree_multiChildFramed fullProduct T d v

/-- **MC4 unconditionally**: the node pattern rel boundary. -/
theorem nodePattern (sign : Fin n → Bool) :
    ∃ P : Parameters ≃ₜ Parameters,
      (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → P a = a) ∧
      ∀ (k : Fin n) (a : Parameters), P (patternAct sign k a) = patternStd sign (fun _ => true) sign k a :=
  nodePattern_of_product sign (fun _ => fullProduct _)

/-- MC4 unconditionally, at every node of every level tree. -/
theorem tree_nodePattern_actual (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    ∃ P : Parameters ≃ₜ Parameters,
      (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → P a = a) ∧
      ∀ (k : Fin (T.kinkCount d v)) (a : Parameters),
        P (patternAct (T.sign d v) k a) = patternStd (T.sign d v) (fun _ => true) (T.sign d v) k a :=
  tree_nodePattern fullProduct T d v

/-! ### The actual and standard patterns are continuous injections -/

theorem continuous_multiCoface (sign : Fin n → Bool) (k : Fin n) : Continuous (multiCoface sign k) :=
  (CassonDesignRealization.ArbitraryTree.cap sign k 0).continuous.comp (continuous_cofaceParam 0)

theorem injective_multiCoface (sign : Fin n → Bool) (k : Fin n) : Function.Injective (multiCoface sign k) := by
  intro a b h
  apply injective_cofaceMap 0
  exact Subtype.ext (Subtype.ext ((CassonDesignRealization.ArbitraryTree.isClosedEmbedding_cap sign k 0).injective h))

theorem continuous_patternAct (sign : Fin n → Bool) (k : Fin n) : Continuous (patternAct sign k) :=
  (cofaceHomeomorph n).symm.continuous.comp (((continuous_multiCoface sign k).subtype_mk _).subtype_mk _)

theorem injective_patternAct (sign : Fin n → Bool) (k : Fin n) : Function.Injective (patternAct sign k) := by
  intro a b h
  have h' := congrArg (fun y => ((cofaceHomeomorph n y).1.1 : CompactHandle n)) h
  simp only [cofaceHomeomorph_apply, cofaceParam_patternAct] at h'
  exact injective_multiCoface sign k h'

/-- The standard pattern is the node pattern composed with the actual one. -/
theorem patternStd_eq_comp (sign : Fin n → Bool) :
    ∃ P : Parameters ≃ₜ Parameters, (∀ a : Parameters, ‖(a.2 : ℂ)‖ = 2 → P a = a) ∧
      ∀ k : Fin n, patternStd sign (fun _ => true) sign k = P ∘ patternAct sign k := by
  obtain ⟨P, hP, hk⟩ := nodePattern sign
  exact ⟨P, hP, fun k => funext fun a => (hk k a).symm⟩

theorem continuous_patternStd (sign : Fin n → Bool) (k : Fin n) :
    Continuous (patternStd sign (fun _ => true) sign k) := by
  obtain ⟨P, -, hk⟩ := patternStd_eq_comp sign
  rw [hk k]
  exact P.continuous.comp (continuous_patternAct sign k)

theorem injective_patternStd (sign : Fin n → Bool) (k : Fin n) :
    Function.Injective (patternStd sign (fun _ => true) sign k) := by
  obtain ⟨P, -, hk⟩ := patternStd_eq_comp sign
  rw [hk k]
  exact P.injective.comp (injective_patternAct sign k)

end Poincare4D.ActualMultiChildFramed
