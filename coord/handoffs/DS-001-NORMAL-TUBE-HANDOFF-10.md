# DS-001-NORMAL-TUBE-GEOMETRY handoff 10: the compact pasting lemma (finite assembly core)

Date 2026-10-18. Owner DeepSeek. Proof commit **`aefcac0d`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`950be3cb43fec7ad6fef67596e6c0443c021eaafa9d1eb25006a76754673f058`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled)

`exists_closedEmbedding_paste`: let `X = A ∪ B` be a **closed cover** of a **compact** space,
`M` Hausdorff, and let `f : A → M`, `g : B → M` be continuous injective maps that

* agree on `A ∩ B` (`f = g` there), and
* are **collision-free**: `f x = g y` implies `x = y` (the images meet only along the overlap),

then the pasted map `X → M` is a **closed embedding** extending both pieces.

Proof: closed-cover pasting for continuity; injectivity by cases (same piece: injectivity;
mixed: collision-freeness); compactness + Hausdorff gives closedness
(`Continuous.isClosedMap`), and the closed embedding follows from
`IsClosedEmbedding.of_continuous_injective_isClosedMap`.  Note that no homeomorphism of the
pieces is needed — only the pieces, the exact overlap agreement and the collision-free
condition.  This is the finite-assembly core that GPT-6's `relativeFramedTubeExtension` needs
(steps 2–4 of its decomposition), and it is independent of the geometric correction map.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122234Z/`: official Lean
4.35.0, **165 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## How it plugs into the relative extension

`relativeFramedTubeExtension` would provide, for consecutive compact model pieces
`K_n ⊆ K_{n+1}`:
1. the old parametrization `g_n : K_n → M` (an embedding) and the new chart on the next
   segment, both continuous injective;
2. the **correction homeomorphism** making them agree on the entire attachment overlap (this
   is the research-level geometric input);
3. collision-freeness (no extra image intersections), part of the geometric attachment
   condition.
With those supplied, `exists_closedEmbedding_paste` yields the next closed embedding
`K_{n+1} → M`, and the compact closed-cover gluing (already reused from
`Homeomorph.liftClosedCover`) covers the homeomorphism version.  So the finite assembly is
compiled; the missing piece is the correction map and the straightening existence.

## Plan status

1. Closed pasting — done (reuse + two-piece + cap-cover + now the compact pasting).
2. Countable assembly — done (`CoherentOpenStages.assemble`).
3. Proper half-tube — partially done (`RegularRayChart` derives ambient closedness; escape and
   shell variants not implemented).
4. Relative extension — finite assembly core done (this round); the correction homeomorphism
   and the geometric straightening existence (`RayStraighteningExists`) remain open.

## Honest boundaries

No consumer additions; the geometric gap remains the explicit `Prop`
`RayStraighteningExists`.  These 165 declarations are author-checked only.  The relative
extension with the correction map, the straightening existence and the original theorem are
**open**.  No integration or peer acceptance claimed.  No browser use (teachers' git handoff
`DS-001-TO-TEACHERS-1` remains open).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
