import OriginalQtPipingMiddleRoomLiteral
import OriginalQtPipingMiddleRoomCore
import OriginalMarkedTorusSphereTarget
import NativeWhitneySelectedCapFingerTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtPipingMiddleRoom
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)

theorem originalQtPipingMiddleRoomTarget_literal :
    originalQtPipingMiddleRoomTarget ↔
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3) (β : ℂ → ieSet T v)
      (γ : ℝ → ℂ) (Q : Set (ieSet T v))
      (A : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞),
    S s₀ = g z₀ → Continuous β → Continuous γ → range S ⊆ Q → A.target ⊆ Qᶜ →
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧ A (axis t) = β (γ t)) →
    (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ interior complexLens) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ complexLens, β z = β (γ t) → z = γ t) →
    (∀ t ∈ Icc (0 : ℝ) 1, β (γ t) ∈ g '' K ↔ t = 0 ∨ t = 1) →
    OriginalImmersionWitness T hT w F g ∧
    Qt ∩ (g '' K) = {g z₀} ∧ Qt ∩ (g '' K) ⊆ range S ∧
    ∃ qT : CellBoundary 3 → ieSet T v,
      ContMDiff SphereModel JFour ∞ qT ∧ range qT = Qt ∧
      ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < δ ∧
        Disjoint ((β ∘ γ) '' (Icc 0 a ∪ Icc b 1)) Qt ∧
        cthickening δ (axis '' Icc a b) ⊆
          A.source ∩ A ⁻¹' ((g '' K ∪ β '' frontier complexLens)ᶜ) ∧
        IsCompact (A '' cthickening δ (axis '' Icc a b)) ∧
        Disjoint (A '' cthickening δ (axis '' Icc a b))
          (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) := by
  change originalQtPipingMiddleRoomTarget ↔ originalQtPipingMiddleRoomLiteral
  exact Iff.of_eq originalQtPipingMiddleRoomTarget_eq_literal

theorem exact_raw_original_qt_piping_middle_room :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let K := closedBall (0 : ℂ) R
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (S : CellBoundary 3 → ieSet T v) (s₀ : CellBoundary 3) (β : ℂ → ieSet T v)
      (γ : ℝ → ℂ) (Q : Set (ieSet T v))
      (A : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞),
    S s₀ = g z₀ → Continuous β → Continuous γ → range S ⊆ Q → A.target ⊆ Qᶜ →
    (∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ A.source ∧ A (axis t) = β (γ t)) →
    (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ interior complexLens) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ complexLens, β z = β (γ t) → z = γ t) →
    (∀ t ∈ Icc (0 : ℝ) 1, β (γ t) ∈ g '' K ↔ t = 0 ∨ t = 1) →
    OriginalImmersionWitness T hT w F g ∧
    Qt ∩ (g '' K) = {g z₀} ∧ Qt ∩ (g '' K) ⊆ range S ∧
    ∃ qT : CellBoundary 3 → ieSet T v,
      ContMDiff SphereModel JFour ∞ qT ∧ range qT = Qt ∧
      ∃ a b δ : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < δ ∧
        Disjoint ((β ∘ γ) '' (Icc 0 a ∪ Icc b 1)) Qt ∧
        cthickening δ (axis '' Icc a b) ⊆
          A.source ∩ A ⁻¹' ((g '' K ∪ β '' frontier complexLens)ᶜ) ∧
        IsCompact (A '' cthickening δ (axis '' Icc a b)) ∧
        Disjoint (A '' cthickening δ (axis '' Icc a b))
          (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) :=
  originalQtPipingMiddleRoomTarget_literal.mp originalQtPipingMiddleRoomTarget_holds

end Poincare4D.ActualOriginalQtPipingMiddleRoom

#print axioms Poincare4D.ActualOriginalQtPipingMiddleRoom.exact_raw_original_qt_piping_middle_room
