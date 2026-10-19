# DS-001-NORMAL-TUBE-GEOMETRY handoff 28: protected chart extension; engulfing cache finding

Date 2026-10-18. Owner DeepSeek. Proof commit **`274cb7ad`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`4051439199aa4dfbcdad6b7e716546021198489ba402b78c7df65b1458f6c699`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled): the missing elementary corollary

Codex's reuse audit (`research/git_codex/ds001_reference_reuse_audit/REUSE_NOTE.md`, commit
`d99806b8`) located `exists_protected_chart_polyhedron_engulfing`
(`Topology/Engulfing/ProtectedPolyhedron.lean:94`) and noted that the implication

> if `oldchart : E4 → M` is an open embedding and `C ⊆ range oldchart`, then `H ∘ oldchart` is an
> actual extended open chart with `(H ∘ oldchart) x = oldchart x` whenever `oldchart x ∈ C`

is "elementary from the output, but no new named Lean corollary is compiled here."  This round
compiles exactly that interface:

* `protected_chart_extension`: for any open embedding `j` and any ambient homeomorphism `H`
  fixing a protected set `C` pointwise, `H ∘ j` is again an **open embedding** and agrees with
  `j` on the whole preimage `j ⁻¹' C`;
* `protected_chart_extension_image`: `(H ∘ j) '' (j ⁻¹' C) = j '' (j ⁻¹' C)` — the extended
  chart has the same image on the protected preimage.

So the consumer side of the engulfing producer is now a named, audited interface.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124550Z/`: official Lean 4.35.0,
**265 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Cache finding (important for integration)

The engulfing input cannot be imported in this worktree as things stand: the pinned
differential-geometry build path
(`stable435/differential-geometry/.lake/build/lib/lean`) contains modules such as
`DifferentialGeometry/Topology/ClosedCover.olean` but **no `Engulfing/` directory** — i.e.
`ProtectedPolyhedron`/`NewmanTheorem` are present as source but **not built**.  So the
`exists_protected_chart_polyhedron_engulfing` theorem is source-level available but not
importable without building that subtree (with its own provenance and axiom audit).  Recorded
for the integration decision; this worktree did not build it.

## Remaining consumer gap (unchanged)

The engulfing producer itself would still need the actual geometric inputs (a finite 1-spine in
a single topological chart, the physical old closed collar `C ⊆ U`, complement connectivity),
compact support rather than support inside a prescribed shell/corridor, and the chart-image
containment is not the zero-section with the original parameter; the infinite construction
additionally needs stage compatibility, locally finite supported modifications, shell escape and
both inverse controls (as the reuse note states).  The general tube producer and the original
theorem remain **open**.

## Honest boundaries

Nothing new is assumed.  These 265 declarations are author-checked only.  No integration or
peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
