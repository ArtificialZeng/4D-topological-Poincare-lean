# SimultaneousWhitneyPosition independent review

**FINAL PASS:** one freshly compiled complete source, all three public declarations checked, no semantic correction required. Reviewed source: `research/core_reembedding/SimultaneousWhitneyPosition.lean`, SHA-256 `f628e799c7827f1a04369b8a2b08a3a2a99f9aec4e1e49ca83b3cbbe1c802ea9`. The root author explicitly announced this three-declaration body frozen and its official direct whole-source check successful before this peer check began. I read the entire final source and the new coincidence-stability proof. I did not edit author sources or configuration.

## Actual proof and scope

`exists_uniform_patch_stability` derives a single positive C1 threshold for the entire finite collection. Each threshold comes from the real compact product `K × L i` and the actual coincidence derivative, using `CoincidenceStability`. Both values and derivatives of the changed first map are controlled, so the argument covers zeros newly created by that change, rather than just the old finite coincidence set. The finite minimum is genuinely constructed, with a positive default for an empty index type. Injectivity becomes bijectivity because the actual difference map is an endomorphism of the real four-dimensional `Ambient = ℂ × ℂ`; no unrelated dimension assumption is concealed.

`exists_relative_simultaneous_position` applies the actual relative self-position theorem to the same input disk with a budget smaller than both the requested tolerance and the stability threshold. The returned **same map g** is immersed on the closed working disk, self-transverse at all distinct coincident disk-source pairs, and has a finite disk-relative exceptional source set. The external transversality follows for this same g on the designated compact products. The external finite coincidence sets are recomputed from g using the reusable finite-fibre theorem on `K × L i`, not inherited from an earlier disk. The output retains the literal germ equality outside a constructed compact subset of U. Ordinary topological/derivative finiteness is used in the stated compact region only.

`exists_relative_simultaneous_filling` closes the additional unrestricted-second-source issue **under actual properness of every external parametrization**:

1. It first constructs the smooth immersed external-generic map d from the continuous filling with protected smooth/immersed data. The initial call passes empty compact second-source sets, discarding only its unused finite-set conclusion. The earlier theorem's transversality conclusion truly quantifies over every second source parameter even with those empty sets, so the retained `hdtrans` is not vacuous.
2. Every constructed first-stage support lies compactly inside U. Thus at two source points outside U the actual d/δ germs agree. The proof explicitly transports both the coincidence value and the derivative of the whole difference map, deriving the protected-pair hypothesis for d from the genuine original protected-pair hypothesis for δ.
3. Before g is selected, it defines `L i = (f i) ⁻¹' cthickening 1 (d '' K)`. The image `d '' K` is compact. Its closed metric thickening is compact in the actual finite-dimensional ambient space, and properness of f i makes this entire preimage compact. The set does not depend on the unknown final g.
4. It applies the second theorem with error less than `min (ε/2) 1`. If `g z = f i u` and z lies in K, the literal bound `‖g z-d z‖<1` places `f i u` in that already selected closed thickening, hence u lies in L i. This is the required uniform capture of **every new coincidence**, not an assertion that a fixed old list remains exhaustive.
5. The finite sets and transverse derivatives from the same g on `K × L i` therefore apply to all u in the plane. Two value-error budgets give the final global ε bound relative to the original continuous δ; the two compact support sets are united and their germ equalities composed.

There is no radius/compact-capture circularity in this argument. The order is d, then compact L, then stability budget, then g, then capture.

The strongest encoded conclusion of the third theorem is: global smoothness of the final disk, immersion on the specified closed ball, arbitrary C0 closeness, complete self-transversality for distinct coincident pairs inside that ball, a finite disk-relative self-fibre exceptional set, and finite transverse external pairs with **first source point in K and unrestricted second source point**. Only continuity and the actual protected-region smoothness/immersion are assumed initially; no final generic disk or finite exceptional set is an input.

## Limits that remain material

- The unrestricted-second-source conclusion uses the new explicit `∀ i, IsProperMap (f i)` hypothesis. It must not be applied to arbitrary smooth global extensions of local surface patches, which need not be proper. For genuine finite compact source patches the second theorem is the applicable interface; uniform actual-surface chart coverage remains an application obligation.
- No theorem here asserts finiteness or transversality of **all** open-disk intersections outside K. The conditions `K ⊆ U` and compact K remain explicit. A protected boundary collar and a controlled transition annulus are still needed to show all relevant interior hits lie in K.
- The finite E controls other preimages inside the closed working ball, not all preimages in the entire plane. This is the form needed for existing auxiliary-disk clearing.
- The original fully protected source-pair transversality is retained as a real input, and both points must be outside U. It cannot follow from changing their already fixed germs.
- The theorem does not say disk self-intersections avoid the external surfaces, does not remove original-surface double points, and does not supply a unique ordinary boundary exit or the literal Whitney boundary collar/patch data. Pairwise transverse coincidences do not alone remove three-sheet coincidences.
- It does not claim a regular homotopy starting at a merely continuous disk, global immersion outside the working ball, or arbitrary-manifold realization from one Euclidean-coordinate filling. A separate continuous interpolation can be constructed, but is not a public conclusion of these three statements.

## Independent verification

The official Lean 4.35 compiler recompiled the **entire new source** into a freshly cleared peer object directory: exit 0, 0-byte diagnostics. A second run imported that fresh object and queried all three public declarations (axioms and full types): exit 0; every axiom list contains only `propext`, `Classical.choice`, and `Quot.sound`.

The environment starts with this review's new objects, then the independently checked `evidence_coincidence-435/objects`, the foundation package's `verification-435/objects`, and independently checked reusable/self-position objects. I verified their existing PASS records. Direct import resolution was recorded explicitly: CoincidenceStability and ReusableFiniteWhitneySelfPosition came from the separate peer directories; ContinuousWhitneyFilling used its existing cached prerequisite. The new SimultaneousWhitneyPosition object was not taken from the author.

All 29 explicitly tracked analytic-scope source, environment, prerequisite-record, checker and direct cached-artifact hashes agree before/after. This is a deliberately bounded consumer gate, not a fresh rebuild or full recursive header audit of all historical core-reembedding dependencies. The peer conclusion covers the new one-source/three-public body. Exact commands, resolved direct objects, hash scope and logs are recorded in `evidence/verification.json` and the adjacent files.

Reproduction: `python3 research/simultaneous_whitney_position_peer_review/verify.py` from the workspace root. No PR, publication, or completion of the original four-dimensional theorem is asserted.
