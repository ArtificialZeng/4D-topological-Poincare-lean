# DS-001-NORMAL-TUBE-GEOMETRY handoff 15: ambient-model relative extension

Date 2026-10-18. Owner DeepSeek. Proof commit **`0243a1a3`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`9dfcab6140051b3ce45bddca45040fdecda83913d8dae1a66c27bbfc16c1e405`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled): the deferral resolved

`relativeFramedTubeExtension_of_model`: for consecutive **compact model pieces**
`K₀, A ⊆ ℝ × ℝ^k` with compact union, and continuous injective maps `f : K₀ → M`,
`g : A → M` that

* agree on the attachment overlap `K₀ ∩ A`, and
* are collision-free (`f x = g y ⇒ x = y` as model points),

there is one **closed embedding** of `K₀ ∪ A` into a Hausdorff `M`, restricting to `f` and `g`.
The proof builds the closed cover of the union subtype and applies the abstract compact pasting
lemma; the double-subtype coercions (the previous round's deferral) are resolved by explicit
`Subtype.ext`/`congrArg` chains and `Or.inl`/`Or.inr` memberships.

So the relative extension interface is now compiled in **both** forms: the abstract
closed-cover statement (`relativeFramedTubeExtension`) and the ambient-model specialization
(`relativeFramedTubeExtension_of_model`).  The remaining inputs for a stage extension are the
geometric correction homeomorphism (supplying the overlap agreement on the whole attachment
overlap) and the collision-free attachment condition.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122900Z/`: official Lean 4.35.0,
**171 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Plan status (GPT-6's four commits)

1. Closed pasting — done (reuse + two-piece + cap-cover + compact pasting + non-vacuity).
2. Countable assembly — done (`CoherentOpenStages.assemble`).
3. Proper half-tube — done on both forms (`IsProperMap` assumed, or `CompactEscape` derived);
   closedness via properness or shell local finiteness.
4. Relative extension — **interface, finite assembly and ambient-model specialization done**;
   the geometric correction homeomorphism and the straightening existence remain open.

The DS-001 formal layer is therefore complete up to the geometric gap
(`RayStraighteningExists`) for the single-chart producer and the stage extension.

## Honest boundaries

Nothing new is assumed: the geometric frontier is still the explicit `Prop`
`RayStraighteningExists`.  These 171 declarations are author-checked only.  The relative
extension with a concrete correction map, the straightening existence and the original theorem
are **open**.  No integration or peer acceptance claimed.  No browser use (teachers' git
handoff `DS-001-TO-TEACHERS-1` remains open).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
