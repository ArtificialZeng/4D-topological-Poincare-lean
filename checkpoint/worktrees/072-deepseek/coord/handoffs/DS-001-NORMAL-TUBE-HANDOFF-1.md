# DS-001-NORMAL-TUBE-GEOMETRY handoff 1: anchored interface, centers in tube and disc

Date 2026-10-18. Owner DeepSeek. Proof commit **`69b0e257`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`aea4cc9d3236631290280dbb9d20bd7ede7b9f65908d6ed27e42ead1de49e71f`. This is a scoped proof
commit, not acceptance and not a claim of the global tube producer or the original theorem.
The DS-001 consumer body is **not edited**: the file imports the frozen `TubeAssembly` olean
from receipt `20261018T115428Z`.

## What this round proves (actually compiled)

* `LashofTubeAssembly.AnchoredFlatChartFamily` — `FlatChartFamily` plus the ORIGINAL
  prescribed centers `p : ι → M`, each in its own chart domain and normalized to the model
  center `(1, 0)`. This is the normal form that ties the tubes to the original omitted set
  (Codex's check 1), instead of unrelated coordinate-preimage discs.
* `AnchoredFlatChartFamily.toChartFamilyData` — the same consumer bridge as the unanchored
  structure, so the frozen consumer feeds both conclusion forms with no change.
* `center_mem_tube` — the chart of a center is `(1, 0)`, which is in the closed half-space, and
  the tube is exactly the half-space preimage, so `p i ∈ T i`.
* `center_mem_D` — `(1, 0)` is the model center and lies in the closed model disc of radius
  `1/8`, so `p i` lies in the derived disc of tube `i`.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T115744Z/`: official Lean
4.35.0, **22 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`. Environment:
`coord/handoffs/DS-001-normal-tube-environment.json` (pinned original caches plus the frozen
`TubeAssembly.olean`, scope note recorded).

## The interface (as requested: (a) proved, (b) pending, (c) new)

**(a) Proved input (imported, frozen).** The p.309 consumer chain and per-tube chart contract,
the producer interfaces, the end-to-end push-off isotopy and the homeomorphism companion with
their instances (reviewed snapshot `3f3d9628`, 143 declarations; author-checked additions to
`e4c73edc`, 547); DS-001's L4-a local-finiteness expansion; the chart-to-coordinate bridge;
and, in this scope, the anchored structure with the two center lemmas and the bridge.

**(b) Pending, owned elsewhere.** DS-002 (worker 2): proper, locally flat, pairwise disjoint
embedded rays at the same starts with locally finite whole images in the original `M`. DS-003
(worker 3): subordinate open corridors with pairwise-disjoint closures. Neither is duplicated
here.

**(c) New, this scope.** The local-to-global tube theorem: from the ray/corridor input to the
anchored closed tubes, via a controlled finite chart/tube extension plus a countable
compatible assembly. The next concrete statement is the relative finite tube-extension lemma
in `TARGET.md` §2(c) (a proper locally-axis ray segment, prescribed neighborhoods, a closed
tube with a half-space coordinate agreeing on overlaps), followed by the interior lemma
`p i ∈ interior (D i)`.

## Why the interfaces are mathematically appropriate (the four checks)

1. **Original set.** The anchored structure stores `p` and forces the chart normalization; the
   derived disc contains `p i` by `center_mem_D`, and the interior refinement is the next
   lemma. No unrelated new disc is introduced.
2. **Local chart vs whole tube.** The anchor does not weaken the tube requirement: `T i` is
   required closed in the ORIGINAL `M` (the `FlatChartFamily` field) and exactly the
   half-space preimage of the chart; the local-to-global step (new) is responsible for the
   gluing/exhaustion, and the target document says a precompact chart cannot contain the
   closed noncompact half-space, so no such claim is made.
3. **Tame rays.** No ray construction is claimed here; DS-002 owns the new tame disjoint rays,
   and no global smooth/PL atlas is assumed or added to the top4 hypotheses.
4. **Conclusion kept.** The frozen push-off consumer (open embeddings, whole-range omission) is
   the source's p. 309 form; the companion remains separate and is not offered as a
   replacement. The anchoring does not change either conclusion.

## Open assumptions and next steps

* Not yet proved: `p i ∈ interior (D i)`; the relative finite tube-extension lemma; the
  countable assembly; the actual 4-manifold inhabitant.
* The frozen snapshot is author-checked pending independent review; the 22 new declarations
  are author-checked only.
* The olean provenance is the receipt stamp `20261018T115428Z` (documented); a reviewer can
  recompile the consumer body from source and then this file.
* No integration acceptance or peer acceptance is claimed.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
