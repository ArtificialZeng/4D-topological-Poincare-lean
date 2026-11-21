import I3CStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- A finite relative presentation needs only the based loop test once side
components inject into the old tail. -/
structure LoopPresentation (X : Set (W U)) where
  count : ℕ
  mark : Fin count → MarkedPath X
  loops : ∀ (s : Side) (p : SidePart s X)
    (γ : Path (intoTail s X p) (intoTail s X p)), RelativeWord mark s γ

theorem LoopPresentation.toPathPresentation {X : Set (W U)}
    (A : LoopPresentation X) (hInv : Inv2 X) : Nonempty (Presentation X) := by
  refine ⟨⟨A.count, A.mark, ?_⟩⟩
  intro s p q γ
  have hEnd : EndComponents (sideSet U s) X := by
    cases s
    · exact hInv.1
    · exact hInv.2
  let p' : {x : X | x.val ∈ sideSet U s} := ⟨intoTail s X p, p.property.2⟩
  let q' : {x : X | x.val ∈ sideSet U s} := ⟨intoTail s X q, q.property.2⟩
  obtain ⟨β⟩ := hEnd.2 p' q' ⟨γ⟩
  let f (x : {x : X | x.val ∈ sideSet U s}) : SidePart s X :=
    ⟨x.val.val, x.val.property, x.property⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let δ : Path p q := β.map hf
  let δX := δ.map (intoTail s X).continuous
  have hLoop := A.loops s p (γ.trans δX.symm)
  have hSide : RelativeWord A.mark s δX := RelativeWord.ofSide δ
  have h := RelativeWord.concat hLoop hSide
  apply RelativeWord.hom h
  exact (Path.Homotopic.trans_assoc γ δX.symm δX).trans
    (((Path.Homotopic.refl γ).hcomp (Path.Homotopic.symm_trans δX)).trans
      (Path.Homotopic.trans_refl γ))

def FiniteLoopPresentationLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (_ : NeatFrontier U X),
    IsClosed X → InvUpTo 2 n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X → Nonempty (LoopPresentation X)

theorem finitePresentation_of_loopPresentation (R : OriginalRealization U)
    (h : FiniteLoopPresentationLeaf R) : FinitePresentationLeaf R := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, ?_⟩
  intro m n hn X N hX hInv hDepth b hHigh
  obtain ⟨A⟩ := h m n hn X N hX hInv hDepth b hHigh
  exact A.toPathPresentation (hInv.2.1 le_rfl)

end Poincare4D.H1.Handle.I3C
