# CL-004-STARCELL — Flat cells are "star-like"-equivalent (polar coordinates on the cone over `S³`)

- Owner: Claude (Desktop session, `agent/claude`). First concrete item of **CL-004** (§8 Edwards, registry node D8); child of **CL-003-STARLIKE** (imports `StarLikeChart`, `StarLike`, `MetricCone`).
- Dependencies: `CL-003-STARLIKE` (for the definition `StarLikeChart` and the stars). Everything else is Mathlib. No canonical `Poincare4D` import.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-004-STARCELL/`, `coord/tasks/CL-004-STARCELL.md` (+ `coord/handoffs/CL-004-STARCELL-*.md`).
- Source: Freedman 1982 §7, p. 417, Remark after Theorem 7.2 ("Replacing the metric space `Z` by `Sⁿ` in the definition below would recover the usual notion [of star-like]"); §8, p. 427 (Step 2: Theorem 7.2 applied to null families of flat 2-cells; p. 428 is Diagram 8.2). Flatness convention: a cell with a full Euclidean chart, as in the canonical `HasFlatCellNeighborhoods` (`Poincare4D/FlatCellBasis.lean`).

## Exact Lean targets (namespace `Poincare4D.BingShrinking`)

Files: `ConePolar.lean`, `FlatCellStar.lean`.

```lean
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
abbrev Dir (E : Type) [NormedAddCommGroup E] : Type := sphere (0 : E) 1

/-- Polar coordinates `(z, t) ↦ t⁺ • z` as a homeomorphism `Cone (sphere 0 1) ≃ₜ E`. -/
def polarHomeomorph : Cone (Dir E) ≃ₜ E

/-- `1` on directions in `W`, `0` elsewhere; upper semicontinuous for closed `W`. -/
def coneRadius (W : Set E) (z : Dir E) : ℝ
theorem coneRadius_usc {W : Set E} (hW : IsClosed W) : UpperSemicontinuous (coneRadius W)

theorem polar_image_closedStar_coneRadius {W : Set E} (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) :
    polar '' closedStar (coneRadius W) = W ∩ closedBall (0 : E) 1

/-- The standard cell of a closed cone is "star-like"-equivalent in `E`. -/
def standardCellChart {W : Set E} (hW : IsClosed W) (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) : StarLikeChart (W ∩ closedBall (0 : E) 1)

variable {X : Type*} [TopologicalSpace X]

/-- A flat `W`-cell: the image of the standard cell under an open embedding of `E`. -/
def IsFlatCellOf (W : Set E) (C : Set X) : Prop :=
  ∃ φ : E → X, IsOpenEmbedding φ ∧ φ '' (W ∩ closedBall (0 : E) 1) = C

theorem IsFlatCellOf.nonempty_starLikeChart {W : Set E} (hW : IsClosed W) (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) {C : Set X} (hC : IsFlatCellOf W C) :
    Nonempty (StarLikeChart C)

abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)
def plane : Set E4 := {x | x 2 = 0 ∧ x 3 = 0}
def IsFlatTwoCell (C : Set X) : Prop := IsFlatCellOf plane C

/-- Flat 2-cells in a space with an `ℝ⁴`-chart are "star-like"-equivalent. -/
theorem IsFlatTwoCell.nonempty_starLikeChart {C : Set X} (hC : IsFlatTwoCell C) :
    Nonempty (StarLikeChart C)
```

## Faithfulness notes

- `polarHomeomorph` identifies Freedman's cone over `Sⁿ⁻¹` with `ℝⁿ` (p. 417 Remark): continuity of the inverse at the cone point uses the cone metric (`dist (polarInv y) (polarInv 0) = ‖y‖`), elsewhere the direction map `y ↦ ‖y‖⁻¹ • y`.
- For a closed cone `W ∋ 0` the standard cell `W ∩ closedBall 0 1` is the star-like set with radius `coneRadius W` (`1` on `W`-directions, `0` elsewhere), which is upper semicontinuous exactly because `W` is closed — this is the usc of Freedman's definition in its simplest instance.
- `IsFlatCellOf` is the "collared" flatness used in the canonical library (a chart of the whole `ℝ⁴`), not a general tameness notion; the equivalence with local flatness definitions from the literature is not claimed.
- Combined with CL-003-STARLIKE: a countable-null decomposition of a compact metric space whose nondegenerate elements are flat 2-cells (or points) is shrinkable (`shrinkable_of_countableNull_of_starLike` + `IsFlatTwoCell.nonempty_starLikeChart`). This is the form in which §8 Step 2 (p. 428) uses Theorem 7.2; §8 itself is not started.

## Nonvacuity and consumers

- `standardCellChart` is an explicit instance for `W = plane` (the unit 2-disk `D² × 0 ⊆ ℝ⁴`); `IsFlatTwoCell (plane ∩ closedBall 0 1)` holds with `φ = id`.
- Consumers: CL-004 §8 Step 2 (Lemma 8.1 + Theorem 7.2 for null flat 2-cells); the type-II elements of Theorem 8.3 will need the analogous statement for mapping-cylinder neighbourhoods (future task).

## Completion criteria

`tools/lean_check.py --task CL-004-STARCELL` on `MetricCone`, `StarLike`, `StarLikeChart`, `ConePolar`, `FlatCellStar` (dependency order), all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review of `IsFlatCellOf` against the §8 flatness convention; handoff with page references.
