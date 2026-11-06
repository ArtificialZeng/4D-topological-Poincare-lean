import OriginalQtSafeMatchedWindowCore
import OriginalQtSafeMatchedWindowLiteral
import ManifoldArcWholeMove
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

namespace Poincare4D.ActualOriginalQtSafeMatchedWindow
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

theorem originalQtSafeMatchedWindowTarget_literal :
    originalQtSafeMatchedWindowTarget ↔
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
    IsCompact Q → S s₀ = g z₀ → Continuous β → Continuous γ → range S ⊆ Q → A.target ⊆ Qᶜ →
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
          (∀ s ∈ Icc (0 : ℝ) 1, H 1 (β (γ s)) ∉ Qt) ∧
          ∃ (Csrc : Set ℂ) (B : ℝ → ℂ → ieSet T v),
            Csrc = complexLens ∩ β ⁻¹' (A '' P) ∧
            IsCompact Csrc ∧ Csrc ⊆ interior complexLens ∧
            Continuous (fun q : ℝ × ℂ => B q.1 q.2) ∧
            (ContMDiff IPlane JFour ∞ β →
              ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B q.1 q.2)) ∧
            B 0 = β ∧
            (∀ t z, z ∈ complexLens → B t z = H t (β z)) ∧
            (∀ t z, z ∉ Csrc → B t z = β z) ∧
            (∀ t z, z ∉ complexLens → B t z = β z) ∧
            (∀ t z y, y ∈ g '' K ∪ Q ∪ range S → (B t z = y ↔ β z = y)) ∧
            (∀ t z, β z ∈ g '' K ∪ Q ∪ range S → (B t) =ᶠ[𝓝 z] β) ∧
            (∀ t s, s ∈ Icc 0 a ∪ Icc b 1 → B t (γ s) = β (γ s)) ∧
            (∀ t s, s ∈ Icc (0 : ℝ) 1 → B t (γ s) = H t (β (γ s))) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, B 1 (γ s) ∉ Qt) ∧
            IsCompact Qt ∧
            ∃ hOpen : IsOpen (Q ∪ Qt)ᶜ,
              let A₁ := A.trans (H 1).toPartialDiffeomorph
              ∃ AQt : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
                AQt = ManifoldArcRealization.manifoldAmbientWindow A₁ (Q ∪ Qt)ᶜ hOpen ∧
                A₁.source = A.source ∧
                AQt.source = A₁.source ∩ A₁ ⁻¹' (Q ∪ Qt)ᶜ ∧
                AQt.target = A₁.target ∩ (Q ∪ Qt)ᶜ ∧
                (∀ x, AQt x = H 1 (A x)) ∧
                (∀ y, AQt.symm y = A.symm ((H 1).symm y)) ∧
                AQt.target ⊆ (Q ∪ Qt)ᶜ ∧
                (∀ s ∈ Icc (0 : ℝ) 1,
                  axis s ∈ AQt.source ∧ AQt (axis s) = B 1 (γ s) ∧
                  B 1 (γ s) ∈ AQt.target ∧ AQt.symm (B 1 (γ s)) = axis s) := Iff.rfl

theorem exact_raw_original_qt_safe_matched_window :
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
    IsCompact Q → S s₀ = g z₀ → Continuous β → Continuous γ → range S ⊆ Q → A.target ⊆ Qᶜ →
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
          (∀ s ∈ Icc (0 : ℝ) 1, H 1 (β (γ s)) ∉ Qt) ∧
          ∃ (Csrc : Set ℂ) (B : ℝ → ℂ → ieSet T v),
            Csrc = complexLens ∩ β ⁻¹' (A '' P) ∧
            IsCompact Csrc ∧ Csrc ⊆ interior complexLens ∧
            Continuous (fun q : ℝ × ℂ => B q.1 q.2) ∧
            (ContMDiff IPlane JFour ∞ β →
              ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (fun q : ℝ × ℂ => B q.1 q.2)) ∧
            B 0 = β ∧
            (∀ t z, z ∈ complexLens → B t z = H t (β z)) ∧
            (∀ t z, z ∉ Csrc → B t z = β z) ∧
            (∀ t z, z ∉ complexLens → B t z = β z) ∧
            (∀ t z y, y ∈ g '' K ∪ Q ∪ range S → (B t z = y ↔ β z = y)) ∧
            (∀ t z, β z ∈ g '' K ∪ Q ∪ range S → (B t) =ᶠ[𝓝 z] β) ∧
            (∀ t s, s ∈ Icc 0 a ∪ Icc b 1 → B t (γ s) = β (γ s)) ∧
            (∀ t s, s ∈ Icc (0 : ℝ) 1 → B t (γ s) = H t (β (γ s))) ∧
            (∀ s ∈ Icc (0 : ℝ) 1, B 1 (γ s) ∉ Qt) ∧
            IsCompact Qt ∧
            ∃ hOpen : IsOpen (Q ∪ Qt)ᶜ,
              let A₁ := A.trans (H 1).toPartialDiffeomorph
              ∃ AQt : PartialDiffeomorph 𝓘(ℝ,ℂ × ℂ) JFour (ℂ × ℂ) (ieSet T v) ∞,
                AQt = ManifoldArcRealization.manifoldAmbientWindow A₁ (Q ∪ Qt)ᶜ hOpen ∧
                A₁.source = A.source ∧
                AQt.source = A₁.source ∩ A₁ ⁻¹' (Q ∪ Qt)ᶜ ∧
                AQt.target = A₁.target ∩ (Q ∪ Qt)ᶜ ∧
                (∀ x, AQt x = H 1 (A x)) ∧
                (∀ y, AQt.symm y = A.symm ((H 1).symm y)) ∧
                AQt.target ⊆ (Q ∪ Qt)ᶜ ∧
                (∀ s ∈ Icc (0 : ℝ) 1,
                  axis s ∈ AQt.source ∧ AQt (axis s) = B 1 (γ s) ∧
                  B 1 (γ s) ∈ AQt.target ∧ AQt.symm (B 1 (γ s)) = axis s) :=
  originalQtSafeMatchedWindowTarget_literal.mp originalQtSafeMatchedWindowTarget_holds

end Poincare4D.ActualOriginalQtSafeMatchedWindow

#print axioms Poincare4D.ActualOriginalQtSafeMatchedWindow.exact_raw_original_qt_safe_matched_window
