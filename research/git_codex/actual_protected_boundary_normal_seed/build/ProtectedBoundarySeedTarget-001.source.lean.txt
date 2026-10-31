import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProtectedBoundaryNormalSeed
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

/-- A genuine global smooth SMALL normal seed, with literal original-circle
trace and a single nonzero value on the ENTIRE protected compact foot set.
It may have zeros away from the protected set; no winding zero is asserted. -/
structure ProtectedBoundarySeed (Kfoot : Set ℂ) (f : ℂ → ℂ) (epsilon rBound : ℝ) where
  r : ℝ
  r_pos : 0 < r
  r_lt_bound : r < rBound
  delta : ℂ
  delta_nonzero : delta ≠ 0
  delta_small : ‖delta‖ < epsilon
  h0 : ℂ → ℂ
  smooth : ContDiff ℝ ∞ h0
  uniform_quarter : ∀ z, ‖h0 z‖ ≤ epsilon/4
  uniform_small : ∀ z, ‖h0 z‖ < epsilon
  feet : EqOn h0 (fun _ => delta) Kfoot
  boundary : ∀ theta ∈ sphere (0 : ℂ) 1, h0 theta = r • f theta
  protected_nonzero : ∀ z ∈ Kfoot ∪ sphere (0 : ℂ) 1, h0 z ≠ 0

/-- Only the actual germ is smooth ON its open O. Neither globally smooth f,
a successful cutoff/seed/mask, original field regularity nor Euler/zero data
is an input. Empty Kfoot is allowed and original theta is unchanged. -/
def protectedBoundarySeedTarget : Prop :=
  ∀ (Kfoot O : Set ℂ) (f : ℂ → ℂ), IsCompact Kfoot →
    Disjoint Kfoot (sphere (0 : ℂ) 1) → IsOpen O → sphere (0 : ℂ) 1 ⊆ O →
    ContDiffOn ℝ ∞ f O → (∀ theta ∈ sphere (0 : ℂ) 1, f theta ≠ 0) →
    ∀ (epsilon rBound : ℝ), 0 < epsilon → 0 < rBound →
      Nonempty (ProtectedBoundarySeed Kfoot f epsilon rBound)

end Poincare4D.ActualProtectedBoundaryNormalSeed
#print axioms Poincare4D.ActualProtectedBoundaryNormalSeed.protectedBoundarySeedTarget
