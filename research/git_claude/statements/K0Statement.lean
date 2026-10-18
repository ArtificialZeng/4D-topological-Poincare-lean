import Poincare4D.BasicTopology
import Poincare4D.FiniteKinkCore
import Mathlib.Geometry.Manifold.Immersion

/-!
# Frozen statement: the K0 normal-form bridge

Freedman 1982, p. 377 ("exercise": a kinky handle is determined by its signed double points) and
p. 393 (towers are specified by a labeled tree). `KinkyImmersion N` is a smooth immersion of a
neighbourhood of the closed unit disk into a smooth 4-manifold `N`, injective on the boundary circle,
whose self-intersections on the disk are finitely many transverse double points in the open disk, with
no triple points. `K0Statement N`, for `N` Hausdorff and orientable (`Orientable`, the standard
oriented-atlas definition — Mathlib has no orientability notion at the pinned version; Freedman's
Theorem 10.1 ambient is "an oriented 4-manifold", p. 438), says that every kinky immersion has a closed
neighbourhood which is a model kinky handle `FiniteKinkPlumbing.Space σ`, the model core (rescaled from
the unit disk, up to a homeomorphism `ρ` of the source disk) being carried to the immersion and the
open disk lying in the interior. Signs are not prescribed: the model determines them.

This file was split off from `TowerConsumer.lean` (CL-005-STATEMENTS-3) after Codex's reviews, which
accepted these K0 hypotheses while challenging the framing of the tower target; the two can now be
reviewed independently. Statements only; nothing is proved beyond what the instances
(`TowerConsumerInstances.lean`, `TowerConsumerKinky.lean`) show about satisfiability.
-/

noncomputable section
set_option autoImplicit false

universe u

namespace Poincare4D.Consumers

open Set Topology Manifold
open scoped Manifold ContDiff

/-! ### The K0 bridge -/

section K0

variable (N : Type u) [TopologicalSpace N] [ChartedSpace Euclidean4 N]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ N]

/-- Two charts are orientation-compatible: the transition map `e' ∘ e⁻¹` has positive Jacobian
determinant at every point of its domain. -/
def OrientationCompatible (e e' : OpenPartialHomeomorph N Euclidean4) : Prop :=
  ∀ y ∈ (e.symm.trans e').source,
    0 < LinearMap.det ((fderiv ℝ (⇑(e.symm.trans e')) y : Euclidean4 →L[ℝ] Euclidean4) :
      Euclidean4 →ₗ[ℝ] Euclidean4)

/-- `N` is orientable: it is covered by charts of the maximal smooth atlas which are pairwise
orientation-compatible (an oriented atlas). The pinned Mathlib has no orientability notion for
manifolds, so this standard definition is used here. Freedman's Theorem 10.1 (p. 438) takes the ambient
4-manifold oriented; Codex's review of CL-005-STATEMENTS-2 showed that K0 fails without it (a
non-orientable `ℝ⁴/⟨(a,b,c,d) ↦ (a+1,−b,c,d)⟩` carries an immersed disk whose double-point loop
reverses orientation, while every model kinky handle is orientable). -/
class Orientable : Prop where
  exists_atlas : ∃ A : Set (OpenPartialHomeomorph N Euclidean4),
    (∀ e ∈ A, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Euclidean4) ∞ N) ∧
    (∀ x : N, ∃ e ∈ A, x ∈ e.source) ∧ ∀ e ∈ A, ∀ e' ∈ A, OrientationCompatible N e e'

/-- The self-intersection pairs of `f` on the closed unit disk. -/
def doublePoints (f : ℂ → N) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ Metric.closedBall (0 : ℂ) 1 ∧ p.2 ∈ Metric.closedBall (0 : ℂ) 1 ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}

/-- K0 input (Freedman p. 377, p. 393): a smooth immersion of a neighbourhood of the closed unit disk
into the smooth 4-manifold `N`, injective on the boundary circle, whose self-intersections on the disk
are finitely many transverse double points in the open disk and no triple points. -/
structure KinkyImmersion where
  /-- The immersion, defined on the whole plane for convenience. -/
  f : ℂ → N
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) ∞ f
  immersionAt : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, IsImmersionAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) ∞ f x
  injOn_sphere : InjOn f (Metric.sphere (0 : ℂ) 1)
  doublePoints_finite : (doublePoints N f).Finite
  doublePoints_interior : ∀ p ∈ doublePoints N f, p.1 ∈ Metric.ball (0 : ℂ) 1
  /-- No three distinct points of the disk share an image: the self-intersections are double points
  only (Freedman p. 377). Added after Codex's review of CL-005-STATEMENTS, whose example
  `g(x,y) = (p(x), x·p(x), y, xy)`, `p(x) = x(x² − 1/4)`, has a transverse triple point. -/
  noTriple : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ y ∈ Metric.closedBall (0 : ℂ) 1,
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z
  transverse : ∀ p ∈ doublePoints N f,
    Function.Surjective ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) f p.1).coprod
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) f p.2))

/-- Rescaling of the unit disk onto the model source disk `SourceDisk n`. -/
def scaleToSource (n : ℕ) (x : Metric.closedBall (0 : ℂ) 1) : FiniteKinkCore.SourceDisk n :=
  ⟨FiniteKinkPorts.outerRadius n • (x : ℂ), by
    have hr : 0 < FiniteKinkPorts.outerRadius n := by
      unfold FiniteKinkPorts.outerRadius; positivity
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 x.2)⟩

/-- **K0 (Freedman p. 377 "exercise", p. 393), topological regular-neighbourhood form.** Every kinky
immersion has a closed neighbourhood which is a model kinky handle `FiniteKinkPlumbing.Space σ` for
some signs `σ`, the model core (rescaled from the unit disk) being carried to the immersion up to a
homeomorphism `ρ` of the source disk, and the open disk lying in the interior. The attaching region is
then the image of the model torus. The reparametrization `ρ` is necessary: the model core has its double
points at fixed positions, so the earlier form with `ρ = id` was unsatisfiable (Codex's review of
CL-005-STATEMENTS, example `f(x,y) = (x², x³ − x/4, y, xy)` with the single double fibre
`{(−1/2,0), (1/2,0)}`). The ambient `N` must be Hausdorff and orientable (Codex's second review:
`ℝ⁴` with a doubled origin satisfies every `KinkyImmersion` field for the flat disk through one origin
but has no Hausdorff closed neighbourhood of it; the non-orientable example is recorded at
`Orientable`). Freedman's Theorem 10.1 (p. 438) works in "an oriented 4-manifold". -/
def K0Statement [T2Space N] [Orientable N] : Prop :=
  ∀ φ : KinkyImmersion N, ∃ (n : ℕ) (σ : Fin n → Bool)
    (ρ : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1)
    (H : FiniteKinkPlumbing.Space σ → N),
    IsClosedEmbedding H ∧
    (∀ x : Metric.closedBall (0 : ℂ) 1,
      H (FiniteKinkCore.coreDisk σ (scaleToSource n (ρ x))) = φ.f x) ∧
    φ.f '' Metric.ball (0 : ℂ) 1 ⊆ interior (range H)

end K0

end Poincare4D.Consumers

end
