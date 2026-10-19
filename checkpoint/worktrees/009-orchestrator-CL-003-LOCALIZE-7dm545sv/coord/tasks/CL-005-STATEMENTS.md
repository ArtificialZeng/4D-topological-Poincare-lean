# CL-005-STATEMENTS — Frozen Lean statements for the H6 consumer form of Theorem 1.1 and the K0 bridge

> **Superseded 2026-10-18 by `CL-005-STATEMENTS-2`** (candidate `a446137bfa2e92d5195f250b23e590b3a7bc39e3`). The candidate `eb24fd83` recorded here had FAILED its author gate (`AXIOM_AUDIT_FAILED`: `Poincare4D.Consumers.stepTo._unsafe_rec`) — its submission was premature and is withdrawn — and Codex's specification review (08:27Z) required three changes (K0 reparametrization, no triple points, six-stage target `Stage T 5`). See `coord/tasks/CL-005-STATEMENTS-2.md`, `coord/handoffs/CL-005-STATEMENTS-2-k0h6.md`. Kept unmodified below as the record.

- Owner: Claude (Desktop session, `agent/claude`). Implements the statement layer of **CL-005** (human contract). **Statements only**: the one theorem (`handleThrough_of_modelTowerStandard`) is transport; no geometric claim is proved.
- Dependencies: none among CL-tasks. Canonical imports: `Poincare4D.BranchingTower` (`LevelTree`, `Stage`, `step`, `frontierInclusion`), `Poincare4D.FiniteCorrectedOuterMark` (`correctedMark`), `Poincare4D.FiniteKinkCore` (`coreDisk`, `SourceDisk`), `Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPairBase` (`CompactHandle`), `Poincare4D.BasicTopology` (`Euclidean4`); Mathlib `Geometry.Manifold.Immersion` (`IsImmersionAt`), `mfderiv`, `ContMDiff`.
- Write scope: `research/git_claude/statements/`, `coord/milestones/CL-005-STATEMENTS/`, `coord/tasks/CL-005-STATEMENTS.md` (+ `coord/handoffs/CL-005-STATEMENTS-*.md`).
- Source: Freedman 1982: p. 377 ("exercise": a kinky handle is determined by its signed double points), p. 393 (towers "specified up to diffeomorphism of pairs by a labeled tree"), Theorem 1.1 (p. 358), Theorem 5.1 (p. 400), §10 pp. 442 and 450 (the topological 2-handle `(D² × D², ∂D² × D²) ⊆ (T₆, ∂⁻T₆)` threaded through each six-stage tower). Audit: `research/git_claude/docs/GUIDANCE-v4.md` §4.1–4.2 (K0 unowned; H6 consumer form not written).

## Exact Lean content (namespace `Poincare4D.Consumers`, file `research/git_claude/statements/TowerConsumer.lean`)

```lean
abbrev rootKinks (T : LevelTree) : ℕ := T.kinkCount 0 (rootVertex T)
def stepTo (T : LevelTree) : (m : ℕ) → C(Stage T 0, Stage T m)                     -- iterated `step`
def rootInclusion (T : LevelTree) : C(FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)), Stage T 0)
/-- root attaching torus in stage `m`, framing-corrected marking (`FiniteCorrectedOuterMark.correctedMark`) -/
def rootAttaching (T : LevelTree) (m : ℕ) : C(FiniteKinkPorts.OuterTorus (rootKinks T), Stage T m)
def standardTorus (n : ℕ) (a : FiniteKinkPorts.OuterTorus n) : CompactHandle n := (⟨a.1, _⟩, a.2)

/-- Model target (Theorem 1.1 + Theorem 5.1 at the model level). -/
def ModelTowerStandard (T : LevelTree) (m : ℕ) : Prop :=
  ∃ H : CompactHandle (rootKinks T) → Stage T m,
    IsClosedEmbedding H ∧ ∀ a, H (standardTorus (rootKinks T) a) = rootAttaching T m a

structure TowerIn (N : Type u) [TopologicalSpace N] (T : LevelTree) (m : ℕ) where
  e : Stage T m → N
  isClosedEmbedding : IsClosedEmbedding e

/-- H6 consumer form of Theorem 1.1. -/
def HandleThrough {N} [TopologicalSpace N] {T m} (W : TowerIn N T m) : Prop :=
  ∃ H : CompactHandle (rootKinks T) → N,
    IsClosedEmbedding H ∧ range H ⊆ range W.e ∧ ∀ a, H (standardTorus (rootKinks T) a) = W.e (rootAttaching T m a)

theorem handleThrough_of_modelTowerStandard (W : TowerIn N T m) (h : ModelTowerStandard T m) : HandleThrough W
def TowerIn.self (T : LevelTree) (m : ℕ) : TowerIn (Stage T m) T m                 -- nonvacuity

variable (N : Type u) [TopologicalSpace N] [ChartedSpace Euclidean4 N] [IsManifold 𝓘(ℝ, Euclidean4) ∞ N]
def doublePoints (f : ℂ → N) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ closedBall 0 1 ∧ p.2 ∈ closedBall 0 1 ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}

structure KinkyImmersion where
  f : ℂ → N
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) ∞ f
  immersionAt : ∀ x ∈ closedBall (0 : ℂ) 1, IsImmersionAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) ∞ f x
  injOn_sphere : InjOn f (sphere (0 : ℂ) 1)
  doublePoints_finite : (doublePoints N f).Finite
  doublePoints_interior : ∀ p ∈ doublePoints N f, p.1 ∈ ball (0 : ℂ) 1
  transverse : ∀ p ∈ doublePoints N f,
    Function.Surjective ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) f p.1).coprod (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) f p.2))

def scaleToSource (n : ℕ) (x : closedBall (0 : ℂ) 1) : FiniteKinkCore.SourceDisk n    -- `outerRadius n • x`

/-- K0, topological regular-neighbourhood form. -/
def K0Statement : Prop :=
  ∀ φ : KinkyImmersion N, ∃ (n : ℕ) (σ : Fin n → Bool) (H : FiniteKinkPlumbing.Space σ → N),
    IsClosedEmbedding H ∧
    (∀ x : closedBall (0 : ℂ) 1, H (FiniteKinkCore.coreDisk σ (scaleToSource n x)) = φ.f x) ∧
    φ.f '' ball (0 : ℂ) 1 ⊆ interior (range H)
```

## Design notes (for Codex's specification review)

1. **Convergence target for the Casson branch:** `∀ T : LevelTree, ModelTowerStandard T 6`. It is phrased with the library's own normal form for standard pairs (`exists_actual_finite_marked_pair`: the attaching torus `OuterTorus n` sits in `CompactHandle n` as `(⟨a.1, _⟩, a.2)`) and the framing-corrected root marking; the raw `outerMark` differs by `markingTwist` (the model tower `Stage` glues along raw marks, the Casson side along corrected marks — see the survey note in the handoff). If the branch prefers the raw marking at the root, the definition of `rootAttaching` is the single place to change.
2. **H6 form:** `HandleThrough W` for a tower `W : TowerIn N T 6` is what §10 (p. 450) uses; it follows from the model target by transport (`handleThrough_of_modelTowerStandard`). Freedman's additional conditions (π₁-negligibility of the tower, smoothness near the attaching region, Addendum A collar) are not yet encoded; they belong to the *producer* side (Theorem 10.1) and to a later refinement of `TowerIn`.
3. **K0:** stated topologically (the library's models carry only a `C⁰` manifold structure, `FiniteKinkBoundary.isManifold_zero`), sign-free (the model determines `σ`), for an immersion of a neighbourhood of the unit disk `closedBall (0 : ℂ) 1` with transverse double points in the open disk and embedded boundary circle. The attaching region is then `H (outerMark σ (OuterTorus n))`, and `core_outerCircle` identifies the boundary circle. The smooth version (diffeomorphism of pairs) is not expressible until the models have smooth structures. Towers (Theorem 3.2 recursion) are the iterated form; not stated separately here.
4. **Nonvacuity:** `TowerIn.self`. An instance of `KinkyImmersion` (e.g. the linear embedding `z ↦ (re z, im z, 0, 0)`) is an open obligation — Mathlib's `IsImmersionAt` has no ready lemma for continuous linear injections; `ExplicitKinkDifferential.core_isImmersionAt` shows the API is usable. `ModelTowerStandard T m` for a kink-free tree is a (small) theorem to be added.

## Completion criteria for this statement task

`tools/lean_check.py --task CL-005-STATEMENTS research/git_claude/statements/TowerConsumer.lean` (all declarations compile, no axioms beyond the standard three); Codex specification review (`spec_accepted`) of items 1–3 as the frozen targets; registration of `ModelTowerStandard` as the Casson branch's consumer in `PROOF_DAG.md`.
