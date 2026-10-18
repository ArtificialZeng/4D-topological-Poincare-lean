# DS-001-NORMAL-TUBE-GEOMETRY handoff 9: the conditional producer and the reserved geometric gap

Date 2026-10-18. Owner DeepSeek. Proof commit **`f6812dcf`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`ca30310435d3b8e48316520e7380ab9e609cece9d5a2a857b67b8e18edad6f44`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled): GPT-6's step 4 soundness boundary

* `RayStraighteningExists M k ι rays C : Prop` — the reserved geometric gap: every prescribed
  ray with its corridor admits an anchored ambient straightening (`RegularRayChart`) whose
  range lies in the corridor.  It is a **proposition used as an explicit hypothesis**, not an
  axiom, and is assumed nowhere else.
* `produce_rayTubeChartFamily`: from the rays, the corridors (`LocallyFinite C` and pairwise
  disjoint closures), and `RayStraighteningExists`, build a `RayTubeChartFamily` with every
  tube inside its corridor.  (The tubes inherit disjointness and local finiteness from the
  corridors; the family's consumers then apply.)
* `produce_p309_pushoff` and `produce_p309_companion`: both p. 309 conclusions conditional on
  exactly that hypothesis.

This makes the soundness boundary precise and machine-checked: the compiled chain
`rays + corridors + straightening ⇒ RayTubeChartFamily ⇒ both p.309 conclusions` is valid, and
the only unproved mathematical input is the geometric implication

> locally flat proper ray + suitable corridor ⇒ anchored ambient straightening inside the
> corridor,

which is `RayStraighteningExists`.  It is not hidden as an axiom or a typeclass instance.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122127Z/`: official Lean
4.35.0, **164 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## The four-step plan: status

1. Closed pasting — done via the `Homeomorph.liftClosedCover` reuse + two-piece specialization
   + cap-cover extension.
2. Countable assembly — done (`CoherentOpenStages.assemble`).
3. Proper half-tube — partially done: `RegularRayChart` derives ambient closedness from
   `IsProperMap`; the compact-escape/shell alternatives are not implemented.
4. Relative extension — the interface/boundary is done (this round); the actual relative
   `relativeFramedTubeExtension` with a supplied correction homeomorphism and the geometric
   existence of the straightening remain the open frontier.

## Honest boundaries

No consumer additions; no axiom for the gap.  The imported snapshot is author-checked pending
independent review; these 164 declarations are author-checked only.  The relative extension,
the straightening existence and the original theorem are **open**.  No integration or peer
acceptance is claimed.  No browser use (the teachers' handoff `DS-001-TO-TEACHERS-1` remains
open for their git replies).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
