import R10FJointR45
import Lean

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for pref in #["Poincare4D.FiniteChildOuterCollar.", "Poincare4D.FiniteKinkBoundary.",
      "Poincare4D.CoreFramedTubeBridge.", "Poincare4D.CassonDesignRealization.ArbitraryTree."] do
    let mut names : Array Name := #[]
    for (n, _) in env.constants.map₁ do
      if n.toString.startsWith pref then
        names := names.push n
    logInfo m!"=== {pref} ({names.size}) ==="
    for n in names.qsort (fun a b => a.toString < b.toString) do
      if let some ci := env.find? n then
        if !n.isInternal then
          logInfo m!"  {n} : {ci.type}"

namespace Poincare4D.R10X.CanonTest

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3
open R10F.Corrected (FramedTower ClosedFrame MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-- On EVERY tree `Q`, `closedFrameOnCorrectedStage` hits `blockBoundary Q 5`
at a point `z` with `‖z.1‖ = (3/4)*R < R` and `‖z.2‖ = normalRadius`,
and that image point is NOT in `range (rootMark Q 5)`. -/
theorem canonical_closedFrame_hits_blockBoundary_off_root (Q : LevelTree) :
    let R := outerRadius (rootKinks Q)
    have hR : 0 < R := outerRadius_pos _
    let CF := closedFrameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
    ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ blockBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5) := by
  intro R hR CF
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let r : ℝ := (3 / 4) * R
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < R := by dsimp [r]; linarith
  have hr_gt : (R / 2) / 2 ≤ r := by dsimp [r]; linarith
  let z : ClosedCollar Q CF.closedCut :=
    ⟨(⟨(r : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt.le)⟩,
      ⟨(normalRadius : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hnr.le])⟩),
     by change (R / 2) / 2 ≤ ‖(r : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_gt⟩
  refine ⟨z, ?_, ?_⟩
  · refine mem_iUnion.mpr ⟨⟨0, by decide⟩, mem_iUnion.mpr ⟨rootVertex Q, ?_⟩⟩
    refine ⟨_, Or.inr ⟨_, ?_, rfl⟩, rfl⟩
    intro hgood
    have hlt := (R10F.R42.solidTorus_open_disk_iff (outerRadius_pos _) (outerRadius_pos _)
      hnr (FiniteCorrectedOuterMark.markingTwist (Q.sign 0 (rootVertex Q))) _).mp hgood.2
    change ‖(normalRadius : ℂ)‖ < normalRadius at hlt
    rw [Complex.norm_real, Real.norm_of_nonneg hnr.le] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨a, ha⟩
    let za : ClosedCollar Q CF.closedCut :=
      ⟨standardMark (rootKinks Q) a, by
        change (R / 2) / 2 ≤ ‖a.1.val‖
        rw [mem_sphere_zero_iff_norm.mp a.1.property]; linarith⟩
    have hroot : CF.map za = rootMark Q 5 a := CF.root_eq a za rfl
    have heq : za = z := CF.embedding.injective (hroot.trans ha)
    have h1 := congrArg (fun u : ClosedCollar Q CF.closedCut => ‖u.val.1.val‖) heq
    change ‖a.1.val‖ = ‖(r : ℂ)‖ at h1
    rw [mem_sphere_zero_iff_norm.mp a.1.property, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
    linarith

end Poincare4D.R10X.CanonTest
