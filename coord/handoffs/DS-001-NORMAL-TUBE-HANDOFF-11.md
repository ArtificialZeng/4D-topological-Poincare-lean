# DS-001-NORMAL-TUBE-GEOMETRY handoff 11: the relative extension interface

Date 2026-10-18. Owner DeepSeek. Proof commit **`ca210a08`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`93310c2d200b28430ccecbe2ed9a4ef3afe04eb2e6fb9ebc796697118cfce9bb`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round adds (compiled)

`relativeFramedTubeExtension`: GPT-6's **relative extension interface in its abstract,
Lean-checkable form**.  On a closed cover `X = K₀ ∪ A` of a compact space, continuous injective
pieces `f` on `K₀` and `g` on `A` that

* agree on the attachment overlap, and
* are collision-free (their images meet only along the overlap),

extend to one **closed embedding** of `X` into a Hausdorff `M`, restricting to `f` and `g`.
This is the compact pasting lemma (`exists_closedEmbedding_paste`) under the producer-plan
name: the geometric **correction homeomorphism** is what must supply the overlap agreement,
and the collision-free condition is the attachment condition.

The ambient-model specialization (`K₀ ⊆ K₁` concentric compact pieces in `ℝ × ℝ^k`, with the
subtype-of-subtype coercions) was attempted in this round and deliberately deferred: the
abstract interface carries the mathematical content, and the specialization is a
coercion-only wrapper to add when the correction data is available.  This is recorded so the
coercion work is not mistaken for the geometric gap.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122403Z/`: official Lean
4.35.0, **166 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Plan status (GPT-6's four commits)

1. Closed pasting — done (reuse of `Homeomorph.liftClosedCover` + two-piece specialization +
   cap-cover + compact pasting).
2. Countable assembly — done (`CoherentOpenStages.assemble`).
3. Proper half-tube — partially (`RegularRayChart` derives ambient closedness from
   `IsProperMap`; the compact-escape/shell variants are not implemented).
4. Relative extension — **interface and finite assembly done** (this round + handoff 10); the
   geometric correction homeomorphism and the straightening existence remain open.

## Honest boundaries

The geometric frontier is still exactly the explicit `Prop` `RayStraighteningExists`; nothing
new is assumed.  These 166 declarations are author-checked only.  The relative extension with
a concrete correction map, the straightening existence and the original theorem are **open**.
No integration or peer acceptance claimed.  No browser use (the teachers' git handoff
`DS-001-TO-TEACHERS-1` has been updated with this state).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
