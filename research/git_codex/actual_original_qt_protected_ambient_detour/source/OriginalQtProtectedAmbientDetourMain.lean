import OriginalQtProtectedAmbientDetourCore
import OriginalQtProtectedAmbientDetourLiteral
import CompactChartAmbientTarget
import ManifoldArcEuclideanCoordinates
import OriginalImmersionCapPairTarget
import OriginalMarkedTorusSphereTarget
import NativeWhitneySelectedCapFingerTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtProtectedAmbientDetour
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

theorem originalQtProtectedAmbientDetourTarget_literal :
    originalQtProtectedAmbientDetourTarget ↔
    (∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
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
          (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) ∧
        ∃ (P : Set (ℂ × ℂ)) (Φ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
          (H : ℝ → Diffeomorph JFour JFour (ieSet T v) (ieSet T v) ∞),
          IsCompact P ∧ P ⊆ cthickening δ (axis '' Icc a b) ∧
          Disjoint P (axis '' (Icc 0 a ∪ Icc b 1)) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Φ q.1 q.2) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Φ q.1).symm q.2) ∧
          Φ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
          (∀ t x, x ∉ P → Φ t x = x ∧ (Φ t).symm x = x) ∧
          (∀ t, MapsTo (Φ t) A.source A.source ∧ MapsTo (Φ t).symm A.source A.source) ∧
          (∀ t x, (ManifoldArcRealization.arcSplitLinear (Φ t x)).1 =
            (ManifoldArcRealization.arcSplitLinear x).1) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => H q.1 q.2) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => (H q.1).symm q.2) ∧
          H 0 = Diffeomorph.refl JFour (ieSet T v) ∞ ∧
          (∀ t x, H t x = OpenPartialHomeomorph.extendById A.symm.toOpenPartialHomeomorph (Φ t) x) ∧
          (∀ t x, (H t).symm x = OpenPartialHomeomorph.extendById A.symm.toOpenPartialHomeomorph (Φ t).symm x) ∧
          (∀ t x, x ∈ A.source → H t (A x) = A (Φ t x) ∧ (H t).symm (A x) = A ((Φ t).symm x)) ∧
          IsCompact (A '' P) ∧
          Disjoint (A '' P) (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) ∧
          (∀ t x, x ∉ A '' P → H t x = x ∧ (H t).symm x = x) ∧
          (∀ t x, x ∈ g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S →
            (fun y => H t y) =ᶠ[𝓝 x] id ∧ (fun y => (H t).symm y) =ᶠ[𝓝 x] id) ∧
          (∀ t s, s ∈ Icc 0 a ∪ Icc b 1 → H t (β (γ s)) = β (γ s) ∧
            (H t).symm (β (γ s)) = β (γ s)) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, H 1 (β (γ s)) ∉ Qt)) := by
  change originalQtProtectedAmbientDetourTarget ↔ originalQtProtectedAmbientDetourLiteral
  rw [originalQtProtectedAmbientDetourTarget_eq_literal]

theorem exact_raw_original_qt_protected_ambient_detour :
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
          (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) ∧
        ∃ (P : Set (ℂ × ℂ)) (Φ : ℝ → ((ℂ × ℂ) ≃ₘ[ℝ] (ℂ × ℂ)))
          (H : ℝ → Diffeomorph JFour JFour (ieSet T v) (ieSet T v) ∞),
          IsCompact P ∧ P ⊆ cthickening δ (axis '' Icc a b) ∧
          Disjoint P (axis '' (Icc 0 a ∪ Icc b 1)) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Φ q.1 q.2) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (Φ q.1).symm q.2) ∧
          Φ 0 = Diffeomorph.refl 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ∞ ∧
          (∀ t x, x ∉ P → Φ t x = x ∧ (Φ t).symm x = x) ∧
          (∀ t, MapsTo (Φ t) A.source A.source ∧ MapsTo (Φ t).symm A.source A.source) ∧
          (∀ t x, (ManifoldArcRealization.arcSplitLinear (Φ t x)).1 =
            (ManifoldArcRealization.arcSplitLinear x).1) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => H q.1 q.2) ∧
          ContMDiff ((𝓘(ℝ,ℝ)).prod JFour) JFour ∞ (fun q : ℝ × ieSet T v => (H q.1).symm q.2) ∧
          H 0 = Diffeomorph.refl JFour (ieSet T v) ∞ ∧
          (∀ t x, H t x = OpenPartialHomeomorph.extendById A.symm.toOpenPartialHomeomorph (Φ t) x) ∧
          (∀ t x, (H t).symm x = OpenPartialHomeomorph.extendById A.symm.toOpenPartialHomeomorph (Φ t).symm x) ∧
          (∀ t x, x ∈ A.source → H t (A x) = A (Φ t x) ∧ (H t).symm (A x) = A ((Φ t).symm x)) ∧
          IsCompact (A '' P) ∧
          Disjoint (A '' P) (g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S) ∧
          (∀ t x, x ∉ A '' P → H t x = x ∧ (H t).symm x = x) ∧
          (∀ t x, x ∈ g '' K ∪ β '' frontier complexLens ∪ Q ∪ range S →
            (fun y => H t y) =ᶠ[𝓝 x] id ∧ (fun y => (H t).symm y) =ᶠ[𝓝 x] id) ∧
          (∀ t s, s ∈ Icc 0 a ∪ Icc b 1 → H t (β (γ s)) = β (γ s) ∧
            (H t).symm (β (γ s)) = β (γ s)) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, H 1 (β (γ s)) ∉ Qt) :=
  originalQtProtectedAmbientDetourTarget_literal.mp originalQtProtectedAmbientDetourTarget_holds

end Poincare4D.ActualOriginalQtProtectedAmbientDetour

#print axioms Poincare4D.ActualOriginalQtProtectedAmbientDetour.exact_raw_original_qt_protected_ambient_detour
