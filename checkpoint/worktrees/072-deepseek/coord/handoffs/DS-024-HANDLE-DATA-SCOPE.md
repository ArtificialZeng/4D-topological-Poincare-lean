# DS-024 — exact scope of my `HandleData`, and the actual old handle data located

Written at Codex's request (integration `4487e1fc`, `DUPLICATION-CORRECTION-20261019.md`).  No new
definition is introduced; this note only records (1) what my `HandleData` actually is and (2) the
real, pre-existing handle data I found after the correction.

## 1. Exact scope of my `HandleData` / `HandleList` (Handles.lean, HEAD `6ede5e2d`)

`DS024.HandleData E` is **only**:

```lean
structure HandleData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  index : ℕ
  hindex : index < 4
  core : Set E
  attaching : Set E
  hcore : IsCompact core
  hatt : attaching ⊆ core
  hatt_compact : IsCompact attaching
  hinterior : (core \ attaching).Nonempty
```

and `DS024.HandleList E` is `{ handles : Finset (HandleData E), hdisj : pairwise disjoint cores }`,
with the API `newPart`, `newParts`, `cores`, `newParts_subset_cores`,
`pairwiseDisjoint_newParts`, `index_lt_four`.

It is therefore **two arbitrary compact sets plus an `index < 4` label**.  It contains:

* **no** `D^k × D^{4-k}` product structure, no embedding or homeomorphism onto a model handle;
* **no** genuine attaching face (the `attaching` set is an arbitrary compact subset of `core`);
* **no** collar;
* **no** correspondence to any existing library handle;
* **no** 4-dimensional geometry whatsoever (the ambient `E` is arbitrary).

Consequently I do **not** claim it is real low-index handle data, and I do **not** claim that "only the
comparison lifting remains" — that assertion is withdrawn.  The `E`-generic compact-set skeleton is
preserved as-is, but it is not extended and not counted as a proof node.

## 2. The actual old handle types and maps (located; they exist)

Module: `LashofHandleContract` (source
`.../proper_flow_review/resume-003/LashofHandleContract.lean`; compiled objects used in my build via
the accepted-objects directory).  Its docstring states it is "an explicitly conditional first
attached-handle contract", and its `...Input` declarations are unproved propositions.

Exact objects (all in `namespace LashofHandleContract`):

```lean
def front (k : ℕ) : C(Cube k, Cube k × unitInterval)          -- q ↦ (q, 0)
def transverse (x : Euclidean4) : EuclideanSpace ℝ (Fin 3)    -- the transverse 3 coordinates
theorem continuous_transverse
def handleCore : Set Euclidean4 := {x | |x 0| ≤ 1 ∧ ‖transverse x‖ ≤ 1}
def attaching : Set Euclidean4 := {x | |x 0| = 1 ∧ ‖transverse x‖ ≤ 1}
def expanded : Opens Euclidean4 := ⟨{x | |x 0| < 2 ∧ ‖transverse x‖ < 2}, _⟩
def outerAttaching : Set Euclidean4 := {x | 1 < |x 0| ∧ x ∈ expanded}
def collar : Opens Euclidean4 := ⟨{x | (1/2 : ℝ) < |x 0| ∧ x ∈ expanded}, _⟩
theorem core_subset_expanded, attaching_subset_collar, outer_subset_collar, collar_subset_expanded
```

and the regular-family API:

```lean
structure RegularFamily (P M Q) [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Q] where
  eval : C(P × M, Q)
  regular : IsLocalHomeomorph (fun z => (z.1, eval z))
def RegularFamily.total, along, identity, restrict, inclusion, ofInjectiveEuclidean
theorem RegularFamily.isOpenEmbedding_total, inclusion_total_injective
def AgreeNear (X : Set M) {U V : Opens M} (f : C(P × M, Q)) (g : C(P × U, Q)) : Prop
theorem AgreeNear.refl, AgreeNear.symm, AgreeNear.trans
```

and the step's own contract:

```lean
/-- Unproved cubical relative lifting input.  This is not asserted as a theorem.  The extension
retains all of the prescribed front face and the actual germs.  The closed handle is only a compact
subset of the open source `expanded`. -/
def CubicalIndexOneHandleInput : Prop :=
  ∀ (k : ℕ) (U : Opens Euclidean4), (U : Set Euclidean4) ⊆ expanded → outerAttaching ⊆ U →
    ∀ (f : RegularFamily (Cube k) expanded Euclidean4)
      (g : RegularFamily (Cube k × unitInterval) U Euclidean4),
      AgreeNear attaching f.eval (g.along (front k)) →
      ∃ (N : Opens Euclidean4) (_hMN : handleCore ⊆ N) (_hNE : (N : Set Euclidean4) ⊆ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
        (∀ (p : Cube k) (x : N), F.eval ((p, 0), x) = f.eval (p, ⟨x.val, _⟩)) ∧
        AgreeNear attaching F.eval g.eval

def TheoremCOpenEuclideanInput : Prop
```

**So the actual old handle data is exactly `handleCore` / `attaching` / `expanded` / `collar` /
`outerAttaching` / `front` / `transverse`, the `RegularFamily`/`AgreeNear` API, and the conditional
step `CubicalIndexOneHandleInput`.**  My `HandleData` was a weaker, unrelated skeleton of this; the
real per-handle extension contract already exists in the library as `CubicalIndexOneHandleInput`
(an unproved `Prop`, by design).

## 3. Consequence

The finite-handle consumer for DS-024 should be phrased against `CubicalIndexOneHandleInput` /
`TheoremCOpenEuclideanInput` (the real library contract), not against my `HandleData`.  I am not
rewriting that specification and not introducing a fourth definition; Codex owns the hard
specification.  My `HandleData` stays as a preserved artifact only.
