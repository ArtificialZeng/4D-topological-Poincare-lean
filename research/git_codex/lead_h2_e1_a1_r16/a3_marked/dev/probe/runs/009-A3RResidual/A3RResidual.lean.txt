import A3RA2Frontier
import A3RProtectedBands

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open B2S A2X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
variable {O : AnchoredOutput seed} {w : Windows O}

/-- Exact frozen frontier check on a compatible marked layout, with
the frontier covered by the assigned faces of its actual product bands. -/
theorem a3Target_of_protected_bands (L : Layout w)
    (Y : ∀ i, RoundedInput (L.Yplus i)) (Q : ∀ i, RoundedInput (L.Qplus i))
    {GY : ∀ i, A3ProductGerm (L.Yplus i)} {GQ : ∀ i, A3ProductGerm (L.Qplus i)}
    (BY : ∀ i, A3ProtectedBands (GY i)) (BQ : ∀ i, A3ProtectedBands (GQ i)) :
    A3Target L Y Q :=
  fun i => ⟨(BY i).frontier_marked,(BQ i).frontier_marked⟩

/-- The obstruction concerns the instantiated frontier predicate,
independently of the absence of RoundedInput values. -/
theorem actualA2_no_full_A3 (h : E1SelectionR2 w) :
    ¬ ∃ (Y : ∀ i, RoundedInput ((a2Layout h).Yplus i))
        (Q : ∀ i, RoundedInput ((a2Layout h).Qplus i)), A3Target (a2Layout h) Y Q := by
  rintro ⟨Y,Q,hA3⟩
  exact actualA2_no_A3_frontier h (hA3 0).2

theorem actualQplus_no_banded_prescription (h : E1SelectionR2 w) :
    IsEmpty (Σ D : BoundaryData ((a2Layout h).Qplus 0), AdmissibleInputR3 D) :=
  ⟨fun D => (actualQplus_no_boundaryData h).false D.1⟩

theorem actualQplus_no_protected_bands (h : E1SelectionR2 w)
    (G : A3ProductGerm ((a2Layout h).Qplus 0)) :
    IsEmpty (A3ProtectedBands G) :=
  ⟨fun B => actualA2_no_A3_frontier h B.frontier_marked⟩

end Poincare4D.H2F
