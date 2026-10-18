import Poincare4D.BasicTopology
import Poincare4D.BranchingTower
import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.FiniteKinkCore
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPairBase
import Mathlib.Geometry.Manifold.Immersion

/-!
# Frozen statements: the H6 consumer form of Theorem 1.1 and the K0 normal-form bridge

Freedman 1982: Theorem 1.1 (Casson handles are standard) is used in the proof of Theorem 10.3 (p. 450)
through the six-stage Whitney towers produced by Theorem 10.1 = Theorem 3.2 inside the middle level `N`:
a topological 2-handle `(D² × D², ∂D² × D²) ⊆ (T₆, ∂⁻T₆)` is threaded through each tower (pp. 442, 450).
Every proved Casson result of the library lives on explicit models (`FiniteKinkPlumbing.Space`,
`LevelTree`, `FiniteBranchingPlumbingTower.Stage`). This file fixes, as *statements only*:

* `ModelTowerStandard T m` — the model-level target: a closed embedding of the model 2-handle
  `CompactHandle n` into the model tower `Stage T m` (`m + 1` layers) whose restriction to the attaching torus is
  the framing-corrected root marking (the convention of `FiniteCorrectedOuterMark` and of the library's
  finite standard pairs `exists_actual_finite_marked_pair`);
* `TowerIn N T m` and `HandleThrough` — the H6 consumer form: a model tower sitting in a space `N`, and
  a topological 2-handle in `N` inside it attached along the tower's root torus;
* `handleThrough_of_modelTowerStandard` — the consumer form follows from the model target by transport;
* `KinkyImmersion N` and `K0Statement N` — the K0 bridge (Freedman p. 377 "exercise", p. 393): a smooth
  immersion of a neighbourhood of the unit disk into a Hausdorff orientable smooth 4-manifold, with
  finitely many transverse double points and no triple points, has a closed neighbourhood which is a
  model kinky handle carrying the model core (up to a reparametrization of the source disk) to the
  immersion. Signs are not prescribed: the model determines them. `Orientable N` is the standard
  oriented-atlas definition (Mathlib has none at the pinned version).

Nothing here is proved beyond the transport lemma; `SixStageTarget T = ModelTowerStandard T 5` (for every
`T`) is the convergence target proposed for the Casson branch (`Stage T 5` has six kinky-handle layers,
since `Stage T 0` is already the root kinky handle; the index was corrected from `6` after Codex's review), and `K0Statement` is the bridge from immersions to
models. Nonvacuity: `TowerIn.self`. An instance of `KinkyImmersion` (a linear embedding of the plane)
is an open obligation: Mathlib's `IsImmersionAt` has no ready lemma for continuous linear injections.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Consumers

open Set Topology FiniteBranchingPlumbingTower
open scoped Manifold ContDiff
open Manifold

universe u

/-! ### The model tower and its root attaching torus -/

section Model

variable (T : LevelTree)

/-- The number of kinks of the root kinky handle. -/
abbrev rootKinks : ℕ := T.kinkCount 0 (rootVertex T)

/-- The composite of the first `m` attaching steps `Stage T 0 → Stage T m` (defined by `Nat.rec` so that
no auxiliary unsafe declaration is generated). -/
def stepTo (m : ℕ) : C(Stage T 0, Stage T m) :=
  Nat.rec (motive := fun m => C(Stage T 0, Stage T m)) (ContinuousMap.id _)
    (fun k ih => (step T k).comp ih) m

/-- The root kinky handle inside `Stage T 0`. -/
def rootInclusion : C(FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)), Stage T 0) :=
  (frontierInclusion T 0).comp
    (⟨fun x => ⟨rootVertex T, x⟩,
      continuous_sigmaMk (σ := fun v : Vertex T 0 => FiniteKinkPlumbing.Space (T.sign 0 v))⟩ :
      C(FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)), Frontier T 0))

/-- The root attaching torus in stage `m`, with the framing-corrected marking of
`FiniteCorrectedOuterMark` (the zero-framing convention of the library's finite standard pairs). -/
def rootAttaching (m : ℕ) : C(FiniteKinkPorts.OuterTorus (rootKinks T), Stage T m) :=
  (stepTo T m).comp ((rootInclusion T).comp
    ⟨FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)),
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous⟩)

/-- The standard inclusion of the attaching torus into the model 2-handle `CompactHandle n`
(`exists_actual_finite_marked_pair`'s normal form). -/
def standardTorus (n : ℕ) (a : FiniteKinkPorts.OuterTorus n) :
    CassonDesignRealization.ArbitraryFinite.CompactHandle n :=
  (⟨a.1, Metric.sphere_subset_closedBall a.1.property⟩, a.2)

/-- **Model target (Theorem 1.1 with Theorem 5.1, model level).** The model tower `Stage T m`, which has
`m + 1` kinky-handle layers, contains a topological 2-handle attached along the framing-corrected root
torus. -/
def ModelTowerStandard (m : ℕ) : Prop :=
  ∃ H : CassonDesignRealization.ArbitraryFinite.CompactHandle (rootKinks T) → Stage T m,
    IsClosedEmbedding H ∧ ∀ a, H (standardTorus (rootKinks T) a) = rootAttaching T m a

/-- **Freedman's six-stage tower target (pp. 442, 450).** `Stage T 5` has six kinky-handle layers because
`Stage T 0 = Frontier T 0` is already the root kinky handle (`FiniteBranchingPlumbingTower.presentation 0`).
Proposed convergence target for the Casson branch; the index was corrected from `6` after Codex's review
of CL-005-STATEMENTS. -/
def SixStageTarget : Prop := ModelTowerStandard T 5

end Model

/-! ### The H6 consumer form -/

section Consumer

variable {N : Type u} [TopologicalSpace N]

/-- A model tower sitting in `N`: the form in which Theorem 10.1's six-stage towers (`Stage T 5`) enter §10 once the
K0 bridge identifies them with model towers. -/
structure TowerIn (N : Type u) [TopologicalSpace N] (T : LevelTree) (m : ℕ) where
  /-- The tower as a closed subspace of `N`. -/
  e : Stage T m → N
  isClosedEmbedding : IsClosedEmbedding e

/-- **H6 consumer form of Theorem 1.1 (pp. 442, 450).** A topological 2-handle in `N`, contained in the
tower, attached along the tower's root torus. -/
def HandleThrough {T : LevelTree} {m : ℕ} (W : TowerIn N T m) : Prop :=
  ∃ H : CassonDesignRealization.ArbitraryFinite.CompactHandle (rootKinks T) → N,
    IsClosedEmbedding H ∧ range H ⊆ range W.e ∧
      ∀ a, H (standardTorus (rootKinks T) a) = W.e (rootAttaching T m a)

/-- The consumer form follows from the model target by transport along the tower embedding. -/
theorem handleThrough_of_modelTowerStandard {T : LevelTree} {m : ℕ} (W : TowerIn N T m)
    (h : ModelTowerStandard T m) : HandleThrough W := by
  obtain ⟨H, hH, hatt⟩ := h
  refine ⟨W.e ∘ H, W.isClosedEmbedding.comp hH, range_comp_subset_range _ _, fun a => ?_⟩
  simp [Function.comp, hatt a]

/-- Nonvacuity: the model tower in itself. -/
def TowerIn.self (T : LevelTree) (m : ℕ) : TowerIn (Stage T m) T m :=
  ⟨id, IsClosedEmbedding.id⟩

end Consumer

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
