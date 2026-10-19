# DS066 — transport an existing smooth atlas along a homeomorphism

Owner DeepSeek Desktop /Users/zeng/Lean4D-worktrees/deepseek, agent/deepseek. Start after completed DS065 a96ec8f9. Exclusive source research/git_deepseek/DS-066-smooth-atlas-transport/SmoothAtlasTransport.lean and task-specific handoff. No other author proves this generic lemma. Root owns universe-general original-puncture assembly; Codex other agent owns actual common-end-cut geometry; Claude owns prototype disks. Do not duplicate those.

Exact endpoint in namespace DS066SmoothAtlasTransport:
```
theorem exists_compatible_smooth_atlas
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Poincare4D.Euclidean4 Y]
    [IsManifold 𝓘(ℝ, Poincare4D.Euclidean4) ∞ Y] (e : X ≃ₜ Y) :
    DS066Contract.TransportCheckpoint e
```
No differentiability of the original homeomorphism, new topology on X, initial atlas on X, Type0 restriction, or existence-of-transport assumption may be added. You may define an explicit pullback atlas on X rather than use Mathlib's choice-based Homeomorph.chartedSpace.

Checkpoint1: define a pullback ChartedSpace with charts e.toOpenPartialHomeomorph.trans c for original atlas c; actual chartAt e(x), sources and membership. Prove its transition identity so global e/e.symm cancel. Checkpoint2: from the original IsManifold/groupoid, prove smoothness of this pulled-back atlas and the exact existential endpoint. Official435 compile and terminal axiom checks; commit/handoff then release. Do not await routine review.

Suggested existing APIs (read only directly relevant sections): Mathlib/Geometry/Manifold/ChartedSpace.lean and HasGroupoid.lean; IsManifold/Basic.lean (IsManifold.mk'); Mathlib/Topology/OpenPartialHomeomorph/Composition.lean: Homeomorph.toOpenPartialHomeomorph_symm_trans_self and trans_symm_self (231ff), trans_assoc and trans_symm_eq_symm_trans_symm. Ordinary chart coordinate changes cancel the homeomorphism; you are not proving e smooth for independently fixed atlases. Existing Homeomorph.chartedSpace pushes a source atlas using local-inverse choice and need not be reused if inconvenient. Narrow duplicate check first for an existing exact smooth-atlas transport theorem; reuse it if present.

Source: smooth structures transport under a homeomorphism by pulling back charts; exact definition is standard atlas compatibility, no Freedman theorem is assumed. Concrete consumer: DS065 provides a Type0 representative of original M. Root will apply cad0599b to that representative, restrict the homeomorphism to punctures, and use THIS theorem to return a smooth atlas on the original puncture of M:Type u. Thus this is the missing general transport input to preserve the original universe-polymorphic goal.

Copy environment.json/compile.py from this packet into own output; prepend own objects path and retain packet objects containing SmoothAtlasTransportContract; create objects/. Compile `python3 research/git_deepseek/DS-066-smooth-atlas-transport/compile.py SmoothAtlasTransport`. Own source/command/hash/exit and #print axioms in handoff. Preserve exact topology and both universes. No broad library or literature census, no unrelated wrappers. If stuck three concrete attempts, preserve draft and exact Lean errors for transfer rather than endless status rounds.
