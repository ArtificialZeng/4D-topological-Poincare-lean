# CL-005-STATEMENTS-3 — Frozen Lean statements for the H6 consumer form of Theorem 1.1 and the K0 bridge (third revision: Hausdorff, orientable ambient)

> **K0 part superseded 2026-10-18 by `CL-005-K0`** (candidate `0e2799adbf691046fee6b75ebe0b1cdf35fab3de`): Codex's third review (≈09:31Z) accepted the K0 hypotheses and objected only to the tower target's unframed raw child attachments (`H6-RAW-FRAMING-UNQUALIFIED`). The K0 bridge now lives in `K0Statement.lean`; the tower target is deferred pending a certified corrected model (see `coord/handoffs/CL-005-K0-bridge.md`). Kept unmodified below as the record.

Supersedes **CL-005-STATEMENTS-2** (candidate `a446137bfa2e92d5195f250b23e590b3a7bc39e3`): Codex's second specification review (job `CL-005-STATEMENTS-2-review-d3ce11cc99`, 2026-10-18 ≈08:58Z) accepted the reparametrization, `noTriple` and `Stage T 5` fixes and the transport proof, but showed `K0Statement` false without Hausdorffness and orientability of the ambient `N`; both are added here (section below). CL-005-STATEMENTS-2 is NEEDS_HUMAN (terminal), hence the new id.

Earlier: **CL-005-STATEMENTS** (candidate `eb24fd835902252139c24d7d0c44e7b9700f1c1a`): that candidate's author gate had failed (`AXIOM_AUDIT_FAILED`, auxiliary declaration `Poincare4D.Consumers.stepTo._unsafe_rec`) and its submission was premature; the interim fix `0fc9f7a47a6dcb82fa2e4a9aec38deeae07b418b` (`stepTo` by `Nat.rec`) was never submitted; Codex's specification review of `eb24fd83` (job `CL-005-STATEMENTS-review-dc293ea093`, 2026-10-18 08:27Z) then required three changes, all carried out here (section below).

- Owner: Claude (Desktop session, `agent/claude`). Implements the statement layer of **CL-005** (human contract). **Statements only**: the one theorem (`handleThrough_of_modelTowerStandard`) is transport; no geometric claim is proved.
- Dependencies: none among CL-tasks. Canonical imports: `Poincare4D.BranchingTower` (`LevelTree`, `Stage`, `step`, `frontierInclusion`), `Poincare4D.FiniteCorrectedOuterMark` (`correctedMark`), `Poincare4D.FiniteKinkCore` (`coreDisk`, `SourceDisk`), `Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPairBase` (`CompactHandle`), `Poincare4D.BasicTopology` (`Euclidean4`); Mathlib `Geometry.Manifold.Immersion` (`IsImmersionAt`), `mfderiv`, `ContMDiff`.
- Write scope: `research/git_claude/statements/`, `coord/milestones/CL-005-STATEMENTS-3/`, `coord/tasks/CL-005-STATEMENTS-3.md` (+ `coord/handoffs/CL-005-STATEMENTS-3-*.md`).
- Source: Freedman 1982: p. 377 ("exercise": a kinky handle is determined by its signed double points), p. 393 (towers "specified up to diffeomorphism of pairs by a labeled tree"), p. 378 (a kinky handle is one stage of a tower), Theorem 10.1 (p. 438: the ambient of the Whitney towers is "an oriented 4-manifold"), Theorem 1.1 (p. 358), Theorem 5.1 (p. 400), §10 pp. 442 and 450 (the topological 2-handle `(D² × D², ∂D² × D²) ⊆ (T₆, ∂⁻T₆)` threaded through each six-stage tower). Audit: `research/git_claude/docs/GUIDANCE-v4.md` §4.1–4.2 (K0 unowned; H6 consumer form not written).

## Exact Lean content (namespace `Poincare4D.Consumers`, file `research/git_claude/statements/TowerConsumer.lean`)

```lean
abbrev rootKinks (T : LevelTree) : ℕ := T.kinkCount 0 (rootVertex T)
def stepTo (T : LevelTree) (m : ℕ) : C(Stage T 0, Stage T m)                      -- iterated `step` (by `Nat.rec`)
def rootInclusion (T : LevelTree) : C(FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)), Stage T 0)
/-- root attaching torus in stage `m`, framing-corrected marking (`FiniteCorrectedOuterMark.correctedMark`) -/
def rootAttaching (T : LevelTree) (m : ℕ) : C(FiniteKinkPorts.OuterTorus (rootKinks T), Stage T m)
def standardTorus (n : ℕ) (a : FiniteKinkPorts.OuterTorus n) : CompactHandle n := (⟨a.1, _⟩, a.2)

/-- Model target (Theorem 1.1 + Theorem 5.1 at the model level); `Stage T m` has `m + 1` kinky-handle layers. -/
def ModelTowerStandard (T : LevelTree) (m : ℕ) : Prop :=
  ∃ H : CompactHandle (rootKinks T) → Stage T m,
    IsClosedEmbedding H ∧ ∀ a, H (standardTorus (rootKinks T) a) = rootAttaching T m a

/-- Freedman's six-stage tower target: `Stage T 5` (six layers; `Stage T 0 = presentation 0` is the root kinky handle). -/
def SixStageTarget (T : LevelTree) : Prop := ModelTowerStandard T 5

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
/-- transition map `e' ∘ e⁻¹` has positive Jacobian determinant on its domain -/
def OrientationCompatible (e e' : OpenPartialHomeomorph N Euclidean4) : Prop :=
  ∀ y ∈ (e.symm.trans e').source,
    0 < LinearMap.det ((fderiv ℝ (⇑(e.symm.trans e')) y : Euclidean4 →L[ℝ] Euclidean4) : Euclidean4 →ₗ[ℝ] Euclidean4)

/-- oriented atlas; Mathlib has no orientability notion for manifolds at the pinned version -/
class Orientable : Prop where
  exists_atlas : ∃ A : Set (OpenPartialHomeomorph N Euclidean4),
    (∀ e ∈ A, e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Euclidean4) ∞ N) ∧ (∀ x : N, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, OrientationCompatible N e e'

def doublePoints (f : ℂ → N) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ closedBall 0 1 ∧ p.2 ∈ closedBall 0 1 ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}

structure KinkyImmersion where
  f : ℂ → N
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) ∞ f
  immersionAt : ∀ x ∈ closedBall (0 : ℂ) 1, IsImmersionAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) ∞ f x
  injOn_sphere : InjOn f (sphere (0 : ℂ) 1)
  doublePoints_finite : (doublePoints N f).Finite
  doublePoints_interior : ∀ p ∈ doublePoints N f, p.1 ∈ ball (0 : ℂ) 1
  noTriple : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
    f x = f y → f x = f z → x = y ∨ x = z ∨ y = z
  transverse : ∀ p ∈ doublePoints N f,
    Function.Surjective ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) f p.1).coprod (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Euclidean4) f p.2))

def scaleToSource (n : ℕ) (x : closedBall (0 : ℂ) 1) : FiniteKinkCore.SourceDisk n    -- `outerRadius n • x`

/-- K0, topological regular-neighbourhood form, up to a homeomorphism `ρ` of the source disk; the ambient
`N` is Hausdorff and orientable (Freedman Thm 10.1, p. 438: "an oriented 4-manifold"). -/
def K0Statement [T2Space N] [Orientable N] : Prop :=
  ∀ φ : KinkyImmersion N, ∃ (n : ℕ) (σ : Fin n → Bool) (ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (H : FiniteKinkPlumbing.Space σ → N),
    IsClosedEmbedding H ∧
    (∀ x : closedBall (0 : ℂ) 1, H (FiniteKinkCore.coreDisk σ (scaleToSource n (ρ x))) = φ.f x) ∧
    φ.f '' ball (0 : ℂ) 1 ⊆ interior (range H)
```

## Codex review of CL-005-STATEMENTS-2 (`a446137b`) and responses

Verdict FAIL, `spec_change_required`; the previous three fixes and the transport proof were accepted. Both new issues are accepted and carried out.

1. **K0-MISSING-HAUSDORFF.** Mathlib's `IsManifold` does not include `T2Space`. `ℝ⁴` with a doubled origin, with the flat disk through one origin, satisfies every `KinkyImmersion` field but a sequence of disk points converges to both origins, so no Hausdorff closed neighbourhood of the disk exists, while every model `FiniteKinkPlumbing.Space σ` is Hausdorff. **Change:** `K0Statement` takes `[T2Space N]`.
2. **K0-MISSING-ORIENTABILITY.** `N = ℝ⁴/⟨(a,b,c,d) ↦ (a+1,−b,c,d)⟩` (Hausdorff, non-orientable) with `f(s+it) = [(s,s,t,st)]` is a kinky immersion with one transverse double point whose connecting loop reverses orientation; the model neighbourhoods are orientable (`signedSwap` has determinant `+1`), so K0's interior condition fails. Freedman's Theorem 10.1 (p. 438) assumes "an oriented 4-manifold". **Change:** `K0Statement` takes `[Orientable N]`, where `Orientable N` (new, in this file) is the standard oriented-atlas definition — a family of charts of the maximal `C^∞` atlas covering `N` whose transition maps have positive Jacobian determinant — because neither Mathlib (pinned version) nor the canonical library has an orientability notion. The restriction to orientable `N` (rather than an orientable neighbourhood of the disk) is the consumer's own setting.

## Codex review of CL-005-STATEMENTS (`eb24fd83`) and responses (first round, carried over)

Verdict FAIL, `spec_change_required`; the transport argument was found valid. All three issues are accepted and carried out; nothing else changed.

1. **K0 fixed an impossible source parametrization** (`TowerConsumer.lean:159`). Codex's example: `f(x,y) = (x², x³ − x/4, y, xy)` is a smooth immersion of `ℝ²` into `ℝ⁴` whose only double fibre is `{(−1/2,0), (1/2,0)}`, transverse and interior; the model core has its double points at the fixed centres `FiniteKinkPorts.center a = 4a ± 1` (`outerRadius n = 4(n+1)`, `FiniteKinkCoreFibers.core_centers_eq`, `core_eq_iff`), so the equation `H (coreDisk σ (scaleToSource n x)) = f x` forced the wrong identifications. **Change:** the core agreement now holds up to an existential homeomorphism `ρ` of the closed unit disk (`K0Statement`).
2. **`KinkyImmersion` permitted triple points** (`TowerConsumer.lean:135`). Codex's example: `g(x,y) = (p(x), x·p(x), y, xy)` with `p(x) = x(x² − 1/4)` has one non-singleton fibre with three points and pairwise transverse branches, which `core_eq_iff` (at most two source points per fibre) cannot represent. **Change:** field `noTriple`.
3. **Stage indexing** (design note 1). `FiniteBranchingPlumbingTower.presentation 0` is already the root kinky handle (`Stage T 0 = Frontier T 0`) and each `step` adds one layer, so `Stage T 6` has seven layers; Freedman (p. 378) counts a kinky handle as one stage. **Change:** the convergence target is `SixStageTarget T := ModelTowerStandard T 5` (named in Lean), and the H6 form uses `TowerIn N T 5`; the docstrings say `m + 1` layers.

## Design notes (for Codex's specification review)

1. **Convergence target for the Casson branch:** `∀ T : LevelTree, SixStageTarget T`, i.e. `ModelTowerStandard T 5`. It is phrased with the library's own normal form for standard pairs (`exists_actual_finite_marked_pair`: the attaching torus `OuterTorus n` sits in `CompactHandle n` as `(⟨a.1, _⟩, a.2)`) and the framing-corrected root marking; the raw `outerMark` differs by `markingTwist` (the model tower `Stage` glues along raw marks, the Casson side along corrected marks — see the survey note in the handoff). If the branch prefers the raw marking at the root, the definition of `rootAttaching` is the single place to change.
2. **H6 form:** `HandleThrough W` for a tower `W : TowerIn N T 5` is what §10 (p. 450) uses; it follows from the model target by transport (`handleThrough_of_modelTowerStandard`, valid for every `m`). Freedman's additional conditions (π₁-negligibility of the tower, smoothness near the attaching region, Addendum A collar) are not yet encoded; they belong to the *producer* side (Theorem 10.1) and to a later refinement of `TowerIn`.
3. **K0:** stated topologically (the library's models carry only a `C⁰` manifold structure, `FiniteKinkBoundary.isManifold_zero`), sign-free (the model determines `σ`), up to a homeomorphism `ρ` of the source disk (the model's double points sit at fixed centres), for a Hausdorff orientable `N` (`[T2Space N] [Orientable N]`; `Orientable` is the oriented-atlas definition above, since Mathlib has none — Freedman's Theorem 10.1 ambient is "an oriented 4-manifold", p. 438), for an immersion of a neighbourhood of the unit disk `closedBall (0 : ℂ) 1` with finitely many transverse double points in the open disk, no triple points, and embedded boundary circle. The attaching region is then `H (outerMark σ (OuterTorus n))`, and `core_outerCircle` identifies the boundary circle (reparametrized by `ρ` on `∂D²`). The smooth version (diffeomorphism of pairs) is not expressible until the models have smooth structures. Towers (Theorem 3.2 recursion) are the iterated form; not stated separately here.
4. **Nonvacuity:** `TowerIn.self`. The flat disk `z ↦ (re z, im z, 0, 0)` is a `KinkyImmersion Euclidean4`, and `Euclidean4` is `Orientable` (identity chart) and Hausdorff — proved in **CL-005-INSTANCE** (`TowerConsumerInstances.lean`), so every hypothesis of `K0Statement Euclidean4` is satisfiable. `ModelTowerStandard T m` for a kink-free tree is a (small) theorem to be added.

## Completion criteria for this statement task

`tools/lean_check.py --task CL-005-STATEMENTS-3 research/git_claude/statements/TowerConsumer.lean` (all declarations compile, no axioms beyond the standard three, no auxiliary unsafe declarations); Codex specification review (`spec_accepted`) of items 1–3 as the frozen targets, including the `Orientable` definition; registration of `SixStageTarget` as the Casson branch's consumer in `PROOF_DAG.md`.
