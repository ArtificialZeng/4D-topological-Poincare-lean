# Compact actual gradient-strip height slabs

**AUTHOR_COMPILED_ALL4_PLUS2_SEED_STD3_SAFETY_PASS.** The requested compact-slab premise is proved from the existing original GradientLikeStrip fields. No typed obstruction remains. Independent semantic review: **PENDING**. Human expert: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. No proof commit or Git operation is claimed.

## Actual API

Import `NativeCompactGradientSlab` from this scope's `objects/`. Namespace: `Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab`.

The requested theorem is `isCompact_heightSlab D hg hac hdb : IsCompact (g ⁻¹' Icc c d)`, with implicit real c,d, `hac : a≤c`, `hdb : d≤b`. Here D is exactly `GradientLikeStrip fiveModel g a b crit` on the actual capped-cylinder W, crit is any original finite critical set, and hg is the original global `ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g`. There is no properness, compact-slab, flow F, c≤d, index, good-pair or T2 premise in this theorem. The empty-interval case is automatic.

The weaker `isCompact_heightSlab_of_continuous D hg hac hdb` takes only `hg : Continuous g`. `heightStrip_subset_support_union_crit D` exports the actual full-strip covering lemma. All complete compiler-printed types and terminal axioms are in [exact-types.txt](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_compact_gradient_slab/exact-types.txt).

## Why the existing actual D is sufficient

The literal structure [GradientLikeStrip](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Strip/Foundations/GradientLike.lean:559) has `compact : IsCompact (tsupport V)` at line563. Its `neg` at line575 is strict negativity of the actual differential along V for **every** point of `g ⁻¹' Icc a b` outside the original finite crit. This is the full closed interval, not just an open strip or an unstated smaller regular domain.

For x in that original strip, suppose x is neither in tsupport D.V nor in crit. The existing `image_eq_zero_of_notMem_tsupport` gives the actual tangent vector `D.V x=0`. Applying the real differential and the linear `NormedSpace.fromTangentSpace` then gives dfV=0; simplification directly contradicts D.neg. Therefore the original full strip is contained in `tsupport D.V ∪ (crit : Set W)`.

The first set is compact by D.compact and the second is compact because crit is finite. The target height slab is contained in the original strip by a≤c and d≤b. Global continuity makes `g ⁻¹' Icc c d` closed, so the existing compact closed-subset theorem proves its compactness. No desired compactness certificate, global properness of g, abstract substitute field or altered critical set is assumed.

The input D retains all its existing original structure hypotheses. This does not construct D from weaker Morse data or prove an arbitrary smooth height proper globally; the conclusion applies to closed height intervals inside the supplied original gradient-like strip.

## Concrete existing consumer

The gate's `CompactGradientSlabSeed.assembly_compact_seed` takes an actual `k : NativeCancelFieldAssembly.Parameters D F hp hq`, and only the honest raw bounds `a≤k.middle.c₁−k.middle.η/2` and `k.middle.c₂+k.middle.η/2≤b`. It internally calls the new theorem and passes its output to the existing actual `k.isCompact_carrier` and `k.isCompact_tsupport_field`. Both conclusions concern the **same existing** assembly carrier and field. There is no compact-slab input in this seed.

Those numeric endpoint bounds remain explicit for general raw assembly parameters, whose middle levels are independent. Root's canonical wrapper owns their elimination: DS184's `a<c₁−η`, `c₂+η<b` and η>0 imply both half-η bounds immediately. This scope does not modify or duplicate that end-to-end canonical wrapper.

## Actual compiler and audit evidence

Official Lean4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `NativeCompactGradientSlab-002` actually exits0 (6.778s), with an empty successful log. Attempt001 omitted `include D` for the compactness statements, whose conclusions do not syntactically mention D; that declaration-context error and its exact source/log/receipt are retained. The selected actual type explicitly binds D, as requested.

The single new-owned gate `AuditCompactGradientSlab-001` actually exits0 (66.063s). It covers **all 4 declarations of the new mathematical module**, including its private/generated declaration, and separately checks **both 2 named seed declarations** (the ordinary fiveModel manifold instance and the actual assembly consumer). All 6 have only `propext`, `Classical.choice`, `Quot.sound` dependencies and pass the no axiom/unsafe/partial/implementedBy checks. Principal and seed terminal axiom lists are also printed. No old bank, mathematical module or repeated library inventory was rebuilt or audited.

The environment is inherited from `NativeCancelFieldAssembly`. [DEPENDENCY_SOURCES.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/native_compact_gradient_slab/DEPENDENCY_SOURCES.json) binds the exact old assembly source/object, its matching actual successful main005 receipt, and the narrowly read original GradientLike structure source and anchors. No independent Git commit-to-blob claim is made.

Only this new scope was written. No old or foreign math, Git, shared state, UI, service or model runtime was changed. The original theorem and cancellation conclusions remain incomplete; the requested local compactness premise itself is discharged.
