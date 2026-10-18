# DS-001-NORMAL-TUBE-GEOMETRY handoff 5: locally finite cover gluing

Date 2026-10-18. Owner DeepSeek. Proof commit **`284b48e1`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`ca2757d3351c1da4a2b67d7c470b34a5931aa59c0a76cebb7ba01b685e97169a`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round adds (compiled)

`homeomorph_of_locallyFinite_cover_glue`: let `T : ι → Set X` and `R : ι → Set Y` be
**locally finite closed covers**, and `φ i : T i ≃ₜ R i`.  If the charts agree pairwise on the
intersections and each chart maps `T i ∩ T j` **exactly onto** `R i ∩ R j`, then the pasted map
`X → Y` is a homeomorphism, restricting to `φ i` on each piece.

This is the **assembly tool** for the countable normal-tube construction: the pieces along a
proper ray are locally finite (only finitely many meet a compact set), consecutive pieces
overlap in collars, and the charts agree there.  The two-piece case is the previous round's
`homeomorph_of_closed_cover_exact_overlap`; the cap-cover instantiation
`exists_homeomorph_of_cap_cover` is the target-region form.

Proof ingredients: locally finite closed-cover continuity
(`LocallyFinite.continuous`), the pairwise overlap injectivity argument (a shared value lies
in `R i ∩ R j = φ i '' (T i ∩ T j)`, so both points lie in the overlap and the agreement
identifies them), surjectivity from the target cover, and closedness of the pasted map via
locally finite unions of closed images (`LocallyFinite.subset` +
`LocallyFinite.isClosed_iUnion`).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121200Z/`: official Lean
4.35.0, **29 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## State and next step

* Proved in this scope: the anchored structure; center-in-tube / center-in-disc /
  center-interior-of-disc; the consumer bridge; the two-piece exact-overlap gluing lemma; the
  cap-cover tube extension; and now the locally finite cover gluing (assembly tool).
* Next actual geometric step: **instantiate the assembly with the ray chart pieces** — the
  locally flat ray provides, along each compact segment, finitely many chart pieces with
  collar overlaps (DS-002's output); the assembly tool then produces the tube chart.  The
  remaining geometric input is exactly the collar-overlap data (the pieces and their charts),
  not the topological gluing.
* Then: the countable exhaustion along the proper ray (the pieces are locally finite by
  properness), and the inhabitant of `AnchoredFlatChartFamily M 3 ι`.

## Honest boundaries

No consumer additions. Imported snapshot author-checked pending independent review; these 29
declarations are author-checked only. The geometric collar data, the actual tube embedding and
the 4-manifold inhabitant are **open**. No integration or peer acceptance is claimed.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
