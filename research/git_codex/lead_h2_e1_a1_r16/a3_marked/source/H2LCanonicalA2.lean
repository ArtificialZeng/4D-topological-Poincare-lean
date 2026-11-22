import H2LCanonical

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- The frozen A2 equations hold for the one intrinsically marked port.
They refer to the same literal carriers, slabs and continuous push. -/
theorem a2_on_canonical (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    A2TargetR2 (canonicalLayout O B X) (canonicalSlabs O B X) (canonicalPush O B X) :=
  actualA2_of_carriers (canonical_selection O) (canonicalLayout O B X) (canonical_carriers O B X)

/-- A2 is inhabited on the actual selected windows. Later leaves will
supply the B and X families independently of these carrier equations. -/
theorem canonical_a2_nonvacuous (O : AnchoredOutput seed) :
    ∃ B X : ℕ → RelTriad U,
      A2TargetR2 (canonicalLayout O B X) (canonicalSlabs O B X) (canonicalPush O B X) :=
  ⟨canonicalY O,canonicalQ O,a2_on_canonical O (canonicalY O) (canonicalQ O)⟩

end Poincare4D.H2L
