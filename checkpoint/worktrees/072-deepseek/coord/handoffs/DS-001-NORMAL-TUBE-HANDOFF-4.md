# DS-001-NORMAL-TUBE-GEOMETRY handoff 4: the cap-cover tube extension

Date 2026-10-18. Owner DeepSeek. Proof commit **`fb2f901c`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`a931af6f304abb53ee1581067f31d7e193d7227475a5a1bc98d856e0117c4dfc`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round adds (compiled)

* `capRegion k`: the capped half-space region `{p : H | p.1 ≤ 1}` inside the half-space, and
  `capRegion_closed`: it is closed in `H`.
* `exists_homeomorph_of_cap_cover`: if `X = T₁ ∪ T₂` is a **closed cover**, `T₁` is charted
  onto the capped half-space, `T₂` onto the full half-space `H`, and the two charts agree on
  the overlap `T₁ ∩ T₂` and map it **exactly onto** the capped region (the collar), then
  `X ≃ₜ H`.  This is the gluing lemma instantiated for the target regions of the relative
  tube extension: a capped piece extended by a full half-space piece.

The target regions `capRegion` and `univ` cover `H` and meet exactly in the collar
`{0 ≤ p.1 ≤ 1}`, which is why the exact-overlap hypothesis of
`homeomorph_of_closed_cover_exact_overlap` (previous round) holds in the intended geometric
application.  The technical step was transporting the second chart across the `↥univ ≃ₜ ↥H`
homeomorphism (`Homeomorph.Set.univ`).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T121011Z/`: official Lean
4.35.0, **28 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Where this sits and what remains

* Proved in this scope: the anchored structure; center-in-tube / center-in-disc /
  center-interior-of-disc; the consumer bridge; the exact-overlap gluing lemma; and now the
  cap-cover tube-extension pattern.
* Remaining geometric content: supply the **collar overlap data** from the locally flat ray
  charts (the actual pieces and their charts are the geometric input owned by DS-002), then
  the **countable compatible assembly** along the proper ray (using properness for closedness
  of the resulting tube in the original `M` and local finiteness of the family), then the
  inhabitant of `AnchoredFlatChartFamily M 3 ι`.
* The cap-cover lemma is the assembly pattern; without the geometric collar data it is a
  conditional statement and is **not** the tube producer.

## Honest boundaries

No consumer additions. Imported snapshot author-checked pending independent review; these 28
declarations are author-checked only. The relative tube-extension with actual ray charts, the
countable assembly and the 4-manifold inhabitant are **open**. No integration or peer
acceptance is claimed.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
