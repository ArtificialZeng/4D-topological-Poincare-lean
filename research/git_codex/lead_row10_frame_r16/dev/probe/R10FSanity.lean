import R10FFrame
import R10FModelFrame
import R10FNormalization
import IdealStepThree

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F

open FiniteBranchingPlumbingTower ThreadingContract
open PlacementContractR3 PlacementContractR4
open JointAssociation JointAssociationR4 ActualBetaDesignR4 ActualAlphaDesign
open CoreCassonTarget (rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open IdealHandleModel (Handle protectedCollar AdmissibleDesign)
open R4NonVacuity (unary_nonterminal)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)

/-- The canonical source equality has an actual input, with nonempty regular
retained data and a nontrivial actual beta presentation. -/
theorem actualRetainedSeed (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) :
    DefinesActual (ActualStableStage.definingData T hT) ∧
    Nonempty (RetainedGeometryR4 (ActualStableStage.definingData T hT)) ∧
    Nonempty (BetaPresentationR4 (ActualStableStage.definingData T hT)) :=
  ⟨rfl, (R4NonVacuity.explicit_retained_and_beta T hT).1,
    (R4NonVacuity.explicit_retained_and_beta T hT).2.1⟩

/-- A selected admissible nonterminal design and its actual alpha quotient.
The witnesses use the real infinite unary tower and the proved ideal disk family. -/
theorem unaryAlphaInput :
    ∃ θ : List Bool → List IdealDesign.Step → ℝ × ℝ → ℝ,
      AdmissibleDesign (pathDesignOf unaryOrdered.readout) θ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (q : Handle → Y),
        IsAlphaQuotient unaryOrdered.readout θ q ∧ ∃ x y : Handle, x ≠ y ∧ q x = q y := by
  let ρ (e : List Bool) := (rightEndpoint e - leftEndpoint e) / 2
  have hρ (e : List Bool) : 0 < ρ e ∧ ρ e < rightEndpoint e - leftEndpoint e := by
    dsimp [ρ]
    constructor <;> linarith [leftEndpoint_lt_rightEndpoint e]
  obtain ⟨_, _, _, θ, _, _, hθ⟩ := ((treePathDesignOf_holds unary unary_nonterminal).2
    unaryOrdered.readout unaryOrdered.readout_valid).2.2.2 ρ hρ
  obtain ⟨Y, metric, q, hq⟩ := (actualAlphaRecognition_holds unary unary_nonterminal
    unaryOrdered.readout unaryOrdered.readout_valid θ hθ).1
  letI := metric
  let x : Handle := ⟨(0, 0), by change ‖(0 : ℂ)‖ ≤ 4 ∧ ‖(0 : ℂ)‖ < 4; norm_num⟩
  let y : Handle := ⟨(1, 0), by change ‖(1 : ℂ)‖ ≤ 4 ∧ ‖(0 : ℂ)‖ < 4; norm_num⟩
  refine ⟨θ, hθ, Y, metric, q, hq, x, y, ?_, ?_⟩
  · intro hxy
    have h := congrArg (fun z : Handle => z.val.1) hxy
    change (0 : ℂ) = 1 at h
    exact zero_ne_one h
  · apply (hq.2 x y).2
    apply Relation.EqvGen.rel
    exact Or.inr ⟨by norm_num [x, IdealHandleModel.typeIII], by norm_num [y, IdealHandleModel.typeIII]⟩

/-- A real input to the generic sphere shrinking machinery, independent of the
open claim that the selected beta sphere map meets the hypotheses. -/
def identityShrinkingDiagram : AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere :=
  AdmissibleDiagram.initial id continuous_id Function.surjective_id
    (by rw [AdmissibleDiagram.singularValues_id]; exact fun _ h => h.elim)
    (by simp [AdmissibleDiagram.singularValues_id])

theorem inhabitedShrinkingDiagram :
    Nonempty (AdmissibleDiagram DiagramSphere DiagramSphere DiagramSphere) :=
  ⟨identityShrinkingDiagram⟩


theorem frameCollar_nonempty {N : Type} [TopologicalSpace N] {Q : LevelTree}
    (F : FramedTower N Q) : Nonempty (OpenCollar Q F.cut) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let a : CoreCassonTarget.OpenAttachingRegion Q :=
    (⟨↑R, by rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]⟩,
      ⟨0, by simp⟩)
  exact ⟨PlacementContract.rootInCollar F a⟩

private def interiorCollarProbe (Q : LevelTree) (a : ℝ) (ha : 0 < a)
    (hwide : a < 7 * outerRadius (rootKinks Q) / 8) : OpenCollar Q a :=
  let R := outerRadius (rootKinks Q)
  let r := (a + 7 * R / 8) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  ⟨(⟨↑r, by rw [mem_closedBall_zero_iff, hn]; dsimp [r]; linarith [outerRadius_pos (rootKinks Q)]⟩,
    ⟨0, by simp⟩), by
    change a < ‖(r : ℂ)‖
    rw [hn]
    dsimp [r]
    linarith⟩

theorem linearNormalization_not_protected {Q : LevelTree} {a : ℝ} (ha : 0 < a)
    (hwide : a < 7 * outerRadius (rootKinks Q) / 8)
    (ν : OpenHandle Q → Handle)
    (hlinear : ∀ z, (ν z).val.1 = ↑(4 / outerRadius (rootKinks Q) : ℝ) * z.1.val) :
    ∃ u : OpenCollar Q a, ν u.val ∉ protectedCollar := by
  let R := outerRadius (rootKinks Q)
  let r := (a + 7 * R / 8) / 2
  have hR : 0 < R := outerRadius_pos _
  have hr : 0 < r := by dsimp [r]; linarith
  let u := interiorCollarProbe Q a ha hwide
  refine ⟨u, ?_⟩
  change ¬ (7 / 2 ≤ ‖(ν u.val).val.1‖)
  rw [hlinear, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) hR)]
  change ¬ (7 / 2 ≤ (4 / R) * ‖(r : ℂ)‖)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_mul_eq_mul_div,
    le_div_iff₀ hR]
  dsimp [r]
  linarith

/-- The stock R4 binding has no inhabitant at any wide cut, independently of
the rest of the selected meeting data. -/
theorem stockBinding_isEmpty_of_wideCut
    {N X : Type} [TopologicalSpace N] [TopologicalSpace X] {Q T : LevelTree}
    {F : FramedTower N Q} {D : SBDefiningData T} {O : OrderedAssociation T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)
    (P : OpenCassonPlacement F X) (m : X ≃ₜ D.Retained)
    (hwide : F.cut < 7 * outerRadius (rootKinks Q) / 8) :
    IsEmpty (M.ConsumerBinding P m) :=
  ⟨fun C => by
    obtain ⟨u, hu⟩ := linearNormalization_not_protected F.cut_pos hwide C.nu C.nu_base
    exact hu (MeetingR4.ConsumerBinding.protected_consumer M C u)⟩

/-- A genuine raw-stage framed tower with the wide cutoff, and a repaired
normalization of its entire collar. The root and the normal coordinates are exact. -/
theorem wideFrameNormalization_sanity :
    ∃ F : FramedTower (FiniteBranchingPlumbingTower.Stage unary 5 × ℝ) unary,
      F.cut < 7 * outerRadius (rootKinks unary) / 8 ∧
      ∃ ν : OpenHandle unary ≃ₜ Handle,
        (∀ a : CoreCassonTarget.OpenAttachingRegion unary,
          (ν (CoreCassonTarget.standardAttachingMap unary a)).val.1 =
            ↑(4 / outerRadius (rootKinks unary) : ℝ) * a.1.val) ∧
        (∀ z, (ν z).val.2 = ↑(4 / normalRadius : ℝ) * z.2.val) ∧
        ∀ u : OpenCollar unary F.cut, ν u.val ∈ protectedCollar := by
  have hR := outerRadius_pos (rootKinks unary)
  refine ⟨modelFrame unary (_ / 2) (by linarith) (by linarith), ?_,
    wideNormalization unary, wideNormalization_root unary, wideNormalization_normal unary,
    wideNormalization_protected unary⟩
  change outerRadius (rootKinks unary) / 2 < 7 * outerRadius (rootKinks unary) / 8
  linarith

section Anchored

open OriginalCountableMorseDecomposition Section10Skeleton
open H1.Handle.H1F

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X}

theorem actualAnchor_sanity (R : OriginalRealization U) :
    InitialExhaustionMeetsSides (anchoredOriginalRealization R) ∧
      H1.Handle.stagesMeetFrontier (anchoredOriginalRealization R) :=
  ⟨anchoredOriginalRealization_initialExhaustionMeetsSides R,
    anchoredOriginalRealization_stagesMeetFrontier R⟩

end Anchored
end Poincare4D.R10F
