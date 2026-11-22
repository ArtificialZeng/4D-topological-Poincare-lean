import I3URelativeMap
import I5XPathClasses
import I5XStatements

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def pushPresentation {A T : Set (W U)} (h : A ⊆ T) (hS : SameSideSlices A T)
    (hπ : I5X.pi1Surj A T h) (D : Presentation A) : Presentation T where
  count := D.count
  mark := fun i => mapMark h (D.mark i)
  spans := by
    intro s p q γ
    let p₀ := sideBack hS s p
    let q₀ := sideBack hS s q
    let e := inc A T h
    let a := intoTail s A p₀
    let b := intoTail s A q₀
    have hJoined : Joined (e a) (e b) := ⟨γ⟩
    obtain ⟨d⟩ := hπ.2.1 a b hJoined
    obtain ⟨δ,hδ⟩ := I5X.lift_path_of_pi1_surj e d (hπ.2.2 a) γ
    exact .hom (relative_word_maps h (D.spans s p₀ q₀ δ)) hδ.symm

def pullPresentation {A T : Set (W U)} (h : A ⊆ T) (hS : SameSideSlices A T)
    (hπ : ∀ a, Injective (FundamentalGroup.map (inc A T h) a)) (D : Presentation T)
    (M : Fin D.count → MarkedPath A) (hM : ∀ i, D.mark i = mapMark h (M i)) :
    Presentation A where
  count := D.count
  mark := M
  spans := by
    intro s p q γ
    let e := inc A T h
    have hOld := D.spans s (intoSide s h p) (intoSide s h q) (γ.map e.continuous)
    have hEq : D.mark = fun i => mapMark h (M i) := funext hM
    rw [hEq] at hOld
    obtain ⟨δ,hWord,hLift⟩ := relative_word_lifts h hS hOld
    exact .hom hWord (I5X.reflect_path_homotopy_of_pi1_inj e
      (hπ (intoTail s A p)) δ γ hLift)

end Poincare4D.H1.Handle.I3U
