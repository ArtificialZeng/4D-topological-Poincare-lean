# FinitePointAvoidance — final author record

**FINAL AUTHOR PASS**, official Lean 4.35.0: fresh complete source with empty diagnostics, all **1** public declaration queried, and only `propext`, `Classical.choice`, `Quot.sound`. New source only; no previously frozen Lean, canonical or reference file was changed. Independent review is not claimed by this author record.

- Source: [FinitePointAvoidance.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FinitePointAvoidance.lean)
- SHA256: `e35b469bf606f558826dfbfdb732e2ee00e0c22610bb775229890f467f594983`
- Namespace: `Poincare4D.CoreReembedding.FinitePointAvoidance`.
- Freeze: [source-freeze.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/finite_point_avoidance/source-freeze.json).
- Reproduce: `python3 research/finite_point_avoidance/verify.py`.
- Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/finite_point_avoidance/evidence/verification.json), [public query](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/finite_point_avoidance/evidence/AxiomAudit.lean), [before hashes](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/finite_point_avoidance/evidence/scope-hashes-before.json), [after hashes](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/finite_point_avoidance/evidence/scope-hashes-after.json).

## Public theorem

`exists_relative_avoiding_countable_set` takes an actual global C∞ disk map `δ:ℂ→ℂ×ℂ`, an open permitted region `W`, a compact `K⊆W`, inclusion `W⊆S`, injectivity of the actual derivative of δ at every point of `S`, an actual **countable set** `B⊆ℂ×ℂ`, and ε>0. It constructs one actual `g` with:

1. global C∞ regularity;
2. derivative injectivity on all of `S`, including the cutoff transition;
3. global value error `<ε`;
4. global actual derivative error `<ε`;
5. `∀z∈K,gz∉B`;
6. an actual compact `C⊆W` outside which the entire original map germ is unchanged.

No finite-set restriction, closedness of B, prescribed cutoff, chosen translation, final general-position map or desired avoidance witness is supplied as an input. Neither `K` nor `B` needs to be nonempty. `S` need not be compact or closed. Only the compact core `K` is asserted to avoid B; fixed protected points outside W may legitimately remain in B.

## Actual proof

The existing proved `RelativeWhitneyFilling.exists_interior_cutoff` constructs a smooth compactly supported scalar `ρ`, support inside W, values in [0,1], and **germ** equal to 1 at every point of K. The actual same map is then defined by `doublePerturb δ ρ 0 v 0`, literally `δz-ρz•v`.

The existing double-cutoff estimate produces a positive joint-parameter threshold which retains the original immersion and arbitrary global C⁰/C¹ accuracy. The second cutoff and second vector are genuinely zero, with actual empty support; no extra transition is hidden.

Give B its actual countable subtype instance. The family of globally differentiable maps `bad(b)(z)=δz-b.val` has real source dimension **2** and target dimension **4**. `CountableImageAvoidance` selects an arbitrarily small v outside **all** those ranges. On K, `ρ=1`, so if `g z=b`, then `δz-b=v`, contradicting that parameter selection. The source modification compact set is exactly `tsupport ρ`; the original germ is fixed off it. No probabilistic genericity, final-map hypothesis or unproved Sard statement is used.

This result is a convenience consumer of already established cutoff, perturbation-control and native Hausdorff-dimension image-avoidance results, not a claimed new mathematical phenomenon. The only development correction was replacing an unsupported simplifier invocation for the zero cutoff's compact support with native `HasCompactSupport.zero`; the frozen complete run has no diagnostics.

## Downstream scope

It is suitable for removing the finite/countable bad target values of an already produced disk while providing smallness bounds to preserve separately proved self/external regularity. Those preserved conditions are not themselves part of this theorem. It does not prove external-surface properness or uniqueness, capture all external coincidences, handle the entire source interior, produce boundary exit data, or prove an arbitrary Whitney circle admits the input filling.

A countable B can be dense: exact avoidance does **not** imply positive distance from B, nor C⁰-stability under a later arbitrary perturbation. When a later induction needs such preservation, a finite/closed bad set and the actual compact image-disjointness argument (or another genuine stability condition) must be used. The intended finite external-double-value consumer meets the finite case, but that is a downstream input to establish.

## Verification scope and objects

The fresh source and public audit both exited 0; source diagnostic bytes and warning count are zero. **18** explicit source/config/direct prerequisite artifact hashes stayed unchanged. This is the requested small-scope author gate, reusing normal large geometry caches and previously independently checked DoubleCutoff/CountableImage objects; it is not a new recursive-closure rebuild/hash audit. All exact commands and selected direct objects are in the evidence. The fresh own object is in `research/finite_point_avoidance/objects/`; a byte-identical generated object was also copied alongside the new source for immediate normal same-directory research imports. No 4.36 claim is made for this geometric consumer.
