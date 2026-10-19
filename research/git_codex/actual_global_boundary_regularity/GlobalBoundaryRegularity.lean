import BoundaryOnKernels
import BoundaryCriticalCapture

/-! End-wide moving-strip regularity of the SAME actual joint function.
The genuine on-kernel classification and DS077's proved off-kernel capture
are composed. Isolated VALUES may contain many critical points. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualGlobalBoundaryRegularity

open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ActualJointRoundingContract ActualThreeStratumJointPatch
open ActualBoundaryCriticalCapture

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Everywhere on the ORIGINAL bottom P, the original joint moving slice has
noncritical E4 restriction in the displayed band. The only geometric data are
the already existing original A/F and the original baseline end identity. -/
theorem jointFunction_bottom_noncritical (A : JointRoundings F c η)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c - a) (c + a) ⊆ Icc u v)
    (hend : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (hisolated : ∀ x : P, f₀ x ∈ Icc (c - a) (c + a) →
      IsCriticalPointAt 𝓘(ℝ, Euclidean4) f₀ x → f₀ x = c)
    (hsmall : A.b / 4 + 2 * (A.b / 200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : P)
    (hstrip : |jointFunction A (bottom (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4)
      (fun z : P => jointFunction A (bottom (U : Set P) z, s)) x := by
  by_cases hx : bottom (U : Set P) x ∈ allKernels A
  · exact jointFunction_bottom_noncritical_on_allKernels A x hx s hs hstrip
  · exact bottom_slice_notCritical_off_allKernels A ha hband hend hisolated hsmall s hs x hx hstrip

/-- Everywhere on the ORIGINAL top U, the same original joint moving slice
has noncritical E4 restriction in the common moving band. -/
theorem jointFunction_top_noncritical (A : JointRoundings F c η)
    {a : ℝ} (ha : 0 < a) (hband : Icc (c - a) (c + a) ⊆ Icc u v)
    (hend : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (hisolated : ∀ x : U, f₁ x ∈ Icc (c - a) (c + a) →
      IsCriticalPointAt 𝓘(ℝ, Euclidean4) f₁ x → f₁ x = c)
    (hsmall : A.b / 4 + 2 * (A.b / 200) ≤ a)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : U)
    (hstrip : |jointFunction A (top (U : Set P) x, s) - c +
      (A.b / 4) * (1 - 2 * s)| ≤ 2 * (A.b / 200)) :
    ¬ IsCriticalPointAt 𝓘(ℝ, Euclidean4)
      (fun z : U => jointFunction A (top (U : Set P) z, s)) x := by
  by_cases hx : top (U : Set P) x ∈ allKernels A
  · exact jointFunction_top_noncritical_on_allKernels A x hx s hs hstrip
  · exact top_slice_notCritical_off_allKernels A ha hband hend hisolated hsmall s hs x hx hstrip

end Poincare4D.ActualGlobalBoundaryRegularity

#print axioms Poincare4D.ActualGlobalBoundaryRegularity.jointFunction_bottom_noncritical
#print axioms Poincare4D.ActualGlobalBoundaryRegularity.jointFunction_top_noncritical
