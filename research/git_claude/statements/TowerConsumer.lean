import Poincare4D.BasicTopology
import Poincare4D.BranchingTower
import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.FiniteKinkCore
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPairBase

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
* the K0 bridge (`KinkyImmersion N`, `K0Statement N`, `Orientable N`) now lives in `K0Statement.lean`
  (task CL-005-K0), so that it and its instances can be accepted independently of the tower target.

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

end Poincare4D.Consumers

end
