import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOuterOnlySourceClip
open Set Function Filter Metric Topology

def outerOnlyClip (r : ℝ) (z : ℂ) : ℂ := (r / max r ‖z‖) • z

def outerOnlyHomotopy (r : ℝ) (q : ℝ × ℂ) : ℂ :=
  (1-q.1) • q.2 + q.1 • outerOnlyClip r q.2

/-- Actual compact-time orbit caller, not an assumed successful invariant room. -/
def forwardCaller (r : ℝ) (O : Set ℂ) : Set ℂ :=
  {z | ∀ t ∈ Icc (0:ℝ) 1, outerOnlyHomotopy r (t,z) ∈ O}

/-- Outer-only geometry fixes EVERY original closed disk point, including all
inner foot collars and points omitted from an arbitrary residual. -/
structure OuterOnlyClipData (r : ℝ) where
  clip_continuous : Continuous (outerOnlyClip r)
  homotopy_continuous : Continuous (outerOnlyHomotopy r)
  start : ∀ z, outerOnlyHomotopy r (0,z) = z
  finish : ∀ z, outerOnlyHomotopy r (1,z) = outerOnlyClip r z
  clip_range : MapsTo (outerOnlyClip r) univ (closedBall (0:ℂ) r)
  clip_fixed : ∀ z ∈ closedBall (0:ℂ) r, outerOnlyClip r z = z
  homotopy_fixed : ∀ (t : ℝ), ∀ z ∈ closedBall (0:ℂ) r, outerOnlyHomotopy r (t,z) = z
  clip_along_homotopy : ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
    outerOnlyClip r (outerOnlyHomotopy r (t,z)) = outerOnlyClip r z
  semigroup : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ∀ z,
    outerOnlyHomotopy r (s,outerOnlyHomotopy r (t,z)) =
      outerOnlyHomotopy r (s+t-s*t,z)

structure OuterOnlyInvariantRoom (r : ℝ) (R O : Set ℂ) where
  geometry : OuterOnlyClipData r
  U : Set ℂ
  U_formula : U = forwardCaller r O
  U_open : IsOpen U
  residual_in : R ⊆ U
  caller_in : U ⊆ O
  invariant : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (fun z => outerOnlyHomotopy r (t,z)) U U
  endpoint_in : MapsTo (outerOnlyClip r) U (U ∩ closedBall (0:ℂ) r)

def outerOnlyClipTarget : Prop :=
  ∀ r : ℝ, 0 < r → Nonempty (OuterOnlyClipData r)

def outerOnlyInvariantRoomTarget : Prop :=
  ∀ (r : ℝ) (R O : Set ℂ), 0 < r → IsCompact R → R ⊆ closedBall (0:ℂ) r →
    IsOpen O → R ⊆ O → Nonempty (OuterOnlyInvariantRoom r R O)

end Poincare4D.ActualOuterOnlySourceClip
#print axioms Poincare4D.ActualOuterOnlySourceClip.outerOnlyClipTarget
#print axioms Poincare4D.ActualOuterOnlySourceClip.outerOnlyInvariantRoomTarget
