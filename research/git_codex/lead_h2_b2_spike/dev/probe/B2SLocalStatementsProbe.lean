import B2SData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
abbrev E5 := Fin 5 → ℝ
abbrev E4 := ℂ × ℂ
abbrev Circle := Metric.sphere (0 : ℂ) 1

def birth (s : ℝ) (x : E5) : ℝ :=
  x 0 ^ 3 - s * x 0 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2

def axis (t : ℝ) : E5 := fun i => if i = 0 then t else 0

def birthVector (s : ℝ) (x : E5) : E5 := fun i =>
  if i = 0 then s - 3 * x 0 ^ 2 else
  if i = 1 ∨ i = 2 then 2 * x i else -2 * x i

/-- Full local birth; derivative/trajectory assertions are for the blended height.
A neighbourhood of the ENTIRE connecting segment must have bump = 1. -/
structure LocalBirth (V : Set E5) where
  r : ℝ
  positive : 0 < r
  bump : E5 → ℝ
  bump_smooth : ContDiff ℝ ∞ bump
  bump_range : ∀ x, bump x ∈ Icc 0 1
  K : Set E5
  compact : IsCompact K
  inside : K ⊆ V
  support : EqOn bump 0 Kᶜ
  core : ∃ O : Set E5, IsOpen O ∧ axis '' Icc (-r) r ⊆ O ∧ EqOn bump 1 O
  h : E5 → ℝ
  formula : ∀ x, h x = x 0 + bump x * (birth (3*r^2) x - x 0)
  smooth : ContDiff ℝ ∞ h
  outside : EqOn h (fun x => x 0) Kᶜ
  critical_exact : ∀ x, fderiv ℝ h x = 0 ↔ x = axis r ∨ x = axis (-r)
  nondegenerate : ∀ x, fderiv ℝ h x = 0 →
    IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) h x
  index_two : morseIndex 𝓘(ℝ,E5) h (axis r) = 2
  index_three : morseIndex 𝓘(ℝ,E5) h (axis (-r)) = 3
  /-- Every complete model orbit limiting to both critical points is the same orbit.
  The vector is the negative coordinate gradient on a neighbourhood of this orbit. -/
  gamma : ℝ → E5
  equation : ∀ t, HasDerivAt gamma (birthVector (3*r^2) (gamma t)) t
  in_core : ∀ t, bump (gamma t) = 1
  limits : Tendsto gamma atBot (nhds (axis (-r))) ∧ Tendsto gamma atTop (nhds (axis r))
  unique : ∀ c : ℝ → E5,
    (∀ t, HasDerivAt c (birthVector (3*r^2) (c t)) t) →
    Tendsto c atBot (nhds (axis (-r))) → Tendsto c atTop (nhds (axis r)) →
    ∃ a : ℝ, ∀ t, c t = gamma (t+a)
  /-- The middle-level unstable/stable coordinate tangent spaces are complementary. -/
  transverse : ∀ v : E5, v 0 = 0 → ∃ a b : Fin 2 → ℝ,
    v = fun i => if i = 1 then a 0 else if i = 2 then a 1 else
      if i = 3 then b 0 else if i = 4 then b 1 else 0

def B2S4 : Prop := ∀ V : Set E5, IsOpen V → (0 : E5) ∈ V → Nonempty (LocalBirth V)

/-- Usable dimension-at-most-one hypothesis: a countable smooth-curve cover
near the disk track, stronger and more explicit than an undefined dimension tag. -/
def CurveObstacle {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    (A V : Set L) : Prop :=
  ∃ c : ℕ → ℝ → L, (∀ i, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) ∞ (c i)) ∧
    A ∩ V ⊆ ⋃ i, range (c i)

structure DiskInput (L : Type) [TopologicalSpace L] [ChartedSpace E4 L] where
  F : ℂ → L
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ F
  boundary_embedding : IsEmbedding (fun z : Circle => F z.val)
  boundary_immersion : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : ℂ,
    (star z * v).re = 0 → mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) F z v = 0 → v = 0
  A : Set L
  closed : IsClosed A
  V : Set L
  open_V : IsOpen V
  track_in : F '' Metric.closedBall 0 1 ⊆ V
  boundary_avoids : Disjoint (F '' Metric.sphere 0 1) A
  curve_cover : CurveObstacle A V

/-- Generic disk core. Relative boundary equality fixes the circle pointwise.
Different-radius double points are allowed; same-radius coincidences are not. -/
structure RadialDisk {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] (D : DiskInput L) where
  G : ℂ → L
  smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G
  boundary : ∀ z : Circle, G z.val = D.F z.val
  image_in : G '' Metric.closedBall 0 1 ⊆ D.V \ D.A
  immersion : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
    Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z)
  rings : ∀ r : ℝ, 0 < r → r ≤ 1 →
    Injective (fun z : Circle => G (r • z.val))

/-- Generic disk producer, separate from ambient extension. -/
def B2S5Disk : Prop := ∀ (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
  [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
  (D : DiskInput L), Nonempty (RadialDisk D)

structure AmbientCircle {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] (D : DiskInput L) where
  H : ℝ → L ≃ₘ⟮𝓘(ℝ,E4),𝓘(ℝ,E4)⟯ L
  forward : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E4)) 𝓘(ℝ,E4) ∞ (fun p : ℝ × L => H p.1 p.2)
  inverse : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E4)) 𝓘(ℝ,E4) ∞ (fun p : ℝ × L => (H p.1).symm p.2)
  initial : ∀ x, H 0 x = x
  K : Set L
  compact : IsCompact K
  support_in : K ⊆ D.V \ D.A
  fixed : ∀ t x, x ∉ K → H t x = x
  chart : OpenPartialHomeomorph E4 L
  chart_smooth : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,E4) 𝓘(ℝ,E4) ∞ chart.symm chart.target
  radius : ℝ
  positive : 0 < radius
  circle_in : ∀ z : Circle, (radius • z.val, (0 : ℂ)) ∈ chart.source
  terminal : ∀ z : Circle, H 1 (chart (radius • z.val,0)) = D.F z.val

def B2S5Extend : Prop := ∀ (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
  [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
  (D : DiskInput L), RadialDisk D → Nonempty (AmbientCircle D)

def B2S5 : Prop := B2S5Disk ∧ B2S5Extend
end Poincare4D.B2S
