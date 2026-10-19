# DS-080 — original all-cell adjunction, upper transport and end traces

Owner: DeepSeek, branch `agent/deepseek-4`, exclusive scope
`research/git_deepseek/DS-080-original-all-cell-adjunction/`.

Status: CP1, CP2 and CP3 are complete in saved Lean source, compiled with the
existing official Lean 4.35.0 toolchain, exit 0, zero warnings, and audit
axioms exactly `propext`, `Classical.choice`, `Quot.sound`.  Nothing is pushed
and no commit is made by the worker.

## Producer and imports

- Codex producer: `f1f93b5474998d1478bea647724b62e8dd160e76`.
- Imported unchanged: `ActualAllCellUpperTransport` (the four-source
  all-29-owned `standard3` producer) and `AllStrataAdjunction` (the original
  `A.cut.adjunction` / `A.cut.unionHomeomorph` / `unionHomeomorph_trace`
  template).
- Imported for CP3, exactly as authorized: `AllStrataBoundaryPreservation`
  from `codex/research/git_codex/all_strata_pair_boundary_preservation/objects`,
  namespace `Poincare4D.AllStrataPairBoundaryPreservation`.
- No new cells, face model, Sigma model, compactness model, flow, smoothing,
  model alias or input certificate is introduced.  The literal real
  `CappedCylinder (U : Set P)` with its original boundary is kept; `W` is not
  assumed boundaryless.

## CP1 — literal composition of the two existing homeomorphisms

`OriginalAllCellAdjunction.lean` defines

```lean
def originalAdjunctionInitialHomeomorph (hg : Continuous g) :
    A.cut.adjunction ≃ₜ allAttachmentTarget A :=
  (A.cut.unionHomeomorph hg).trans (allStrataPastingHomeomorph A)
```

so the source is literally the whole original
`A.cut.lowerSet ∪ range A.cut.allCellMap`, mapped by the already proved union
homeomorphism and then by the already proved simultaneous all-strata pasting
homeomorphism.  No type alias search or compactness rebuild is used.

Point formulas consume `A.cut.unionHomeomorph_lower` and
`A.cut.unionHomeomorph_cell`:

- `originalAdjunctionInitialHomeomorph_lower` gives, for `x : A.cut.lowerSet`,
  the pasted value of the underlying original lower point `x.val`.
- `originalAdjunctionInitialHomeomorph_cell` gives, for `q : A.cut.cells`,
  the pasted value of the entire original cell image `A.cut.allCellMap q`.

These are literal value formulas.  No claim that all lower points are fixed
is made.

## CP2 — parameters eliminated from the actual producer

`exists_originalAdjunction_upper_comparison` calls
`exists_actual_all_cell_upper_transport` with the exact original
`F, hends, c, hc, η, hη, hg, hsub, hbottom, htop`, obtains its selected
`ρ, A, E, e`, and composes

```lean
let Φ := (A.cut.unionHomeomorph hg.continuous).trans e
```

The strong conclusion retains:

- the literal forward value
  `(Φ z).val = E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg.continuous z))`;
- the original lower-copy value formula through `E`;
- the entire original cell-copy value formula through `E`;
- the exact bottom-end trace;
- the exact top-end trace.

`exists_originalAdjunction_upper_homeomorph` is the exact requested form:

```lean
∃ρ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
  Nonempty (A.cut.adjunction ≃ₜ
    ({w : CappedCylinder (U : Set P) | g w≤c+A.b/4} : Set _))
```

The target is the literal whole original `g` upper sublevel.  No interior
point is removed, no arbitrary new homeomorphism is supplied, and the
parameters are not inputs to the final theorem.

## CP3 — actual two-end traces with cell contribution

`originalUpperMap_trace_bottom` and `originalUpperMap_trace_top` state, for an
ambient `E` preserving the corresponding original end and any
`z : A.cut.adjunction`,

```lean
E (allStrataPastingHomeomorph A (A.cut.unionHomeomorph hg z)) ∈ range(end) ↔
  (∃x : A.cut.lowerSet, x.val∈range(end) ∧ z=A.cut.lowerCopy x) ∨
  (∃q : A.cut.cells, A.cut.allCellMap q∈range(end) ∧ z=A.cut.cellCopy q)
```

where `end` is the original `bottom (U : Set P)` or `top (U : Set P)`.  The
proof composes exactly the existing `allStrataPastingHomeomorph_ends_iff`
with the existing `A.cut.unionHomeomorph_trace`; no trace hypothesis is added
and the cell contribution is explicitly retained.  The producer's actual
`E`-end iff is plugged into these lemmas inside
`exists_originalAdjunction_upper_comparison`.

### CP3 dependency record

The initial DS-080 environment bank did not contain the transitive module
`NativeEndBoundaryPreservation` required by `AllStrataBoundaryPreservation`.
The exact needed objects directory is
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_end_pair_boundary_preservation/objects`
(module `NativeEndBoundaryPreservation`).  The worker did not edit
`environment.json`; the host repaired the bank at
`2026-10-19T19:48:05Z` by adding that directory (and the authorized boundary
scope) to `LEAN_PATH`.  CP3 was then compiled successfully against the
repaired unchanged bank.  If this scope is replayed with the earlier
22232-byte bank, CP3 will fail at import resolution exactly for that path;
the CP1-CP2 source and its `-005` clean build remain valid witnesses.

## Not claimed

This work proves the original all-cell adjunction-to-upper-sublevel
transport with both end traces.  It does not claim the original Freedman
theorem, iterated slab exhaustion, handle cancellation, a proper
h-cobordism product, Whitney disks, DET/smoothing assembly, or complete
topological Poincaré.

## Verification

- Main source: `python3 compile.py OriginalAllCellAdjunction` succeeded as
  `build/OriginalAllCellAdjunction-007.json` at
  `2026-10-19T19:50:00Z`, exit 0, zero warnings, empty clean log.
- Audit: `python3 compile.py Audit` succeeded as `build/Audit-002.json` at
  `2026-10-19T19:50:04Z`, exit 0, zero warnings, and printed
  `[propext, Classical.choice, Quot.sound]` for all seven checked
  declarations, including both CP3 traces.
- Source hashes:
  - `OriginalAllCellAdjunction.lean`:
    `cf6b85972b372a5a14916998376f112f89688b79f83941166ff68d0b4d865b89`
  - `Audit.lean`:
    `17741c1183110a07d9c1e04e149935af5ea1eba71815a08b39a723976e45a138`
- Earlier failed and warning builds are preserved unchanged in `build/`
  (`OriginalAllCellAdjunction-001` through `-006`, `Audit-001`).  They record
  the missing-module failure, the lower/cell elaboration mismatch, the
  warning-only pass, the `omit` syntax failure, the clean CP1-CP2-only pass,
  and the CP3 warning-only pass.
