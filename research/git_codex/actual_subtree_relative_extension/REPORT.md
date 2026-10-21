# Original finite-address subtree ambient producer — PASS

`Poincare4D.ActualSubtreeRelativeExtension.extendSubtree` is an actual root-handle self-homeomorphism for **one arbitrary valid finite address in the original LevelTree**. Its inputs are only original `T`, `d`, `v : Vertex T d`, a self-homeomorphism `h` of the original `ArbitraryTree.NodeHandle T d v`, and `FixesOuter h` fixing that node's entire original attaching solid torus, including all closed normal-disk/rim parameters.

The domain, target and embedded region are the preexisting `ArbitraryTree.{NodeHandle,RootHandle,nodeEmbedding,region}` from `ActualTreeRegions`. No new tree, carrier or stage replaces them. There is no desired root-homeomorphism input or boundary-only projection.

## Actual original-chain construction

The old `nodeEmbedding` is recursively parent `nodeEmbedding` composed with the original cap indexed by the original `T.children`, original signs, original child port and actual child kink count. `liftParent` consumes frozen single-cap `extendCap` at exactly these original arguments. Its whole-parent-outer law supplies the relative proof needed for the next lift; no additional certificate is assumed.

`extendSubtree` follows this original parent chain with an explicit `Nat.rec`. At the original root address it is literally h (`extendSubtree_root`). The result is a genuine homeomorphism on the complete original four-dimensional root handle, so its inverse and both continuity fields come from the proved whole-cap homeomorphisms at every step. Complete node/interior coordinates are retained.

## Terminal laws and actual consumer

| Declaration | Exact proved behavior |
|---|---|
| `extendSubtree_node` | For **every whole original node-handle point**, `G (nodeEmbedding T d v x) = nodeEmbedding T d v (h x)` |
| `extendSubtree_outside` | Every actual root point outside the complete original `region T d v` fixed |
| `extendSubtree_outer`, `extendSubtree_rootOuter` | Complete original root attaching solid torus fixed pointwise |
| `extendSubtree_root` | At `d=0, v=rootVertex T`, the producer equals input h |
| `extendSubtree_symm_node`, `extendSubtree_symm_outside` | True inverse acts by h.symm on the entire original node and identity off its region |
| `extendSubtree_symm` | True inverse equals the same construction applied to h.symm |
| `extendSubtree_range` | Complete original selected node region invariant |
| `extendSubtree_trans`, `extendSubtree_refl` | Same-address actual composition and identity laws; h.trans g applies h then g |
| `extendSubtree_disjoint`, `extendSubtree_same_level` | Every disjoint original whole subtree, hence every other same-level whole subtree, fixed pointwise |
| `extendSubtree_deeper_incomparable` | Moved node at depth d; other at d+r whose original ancestor at d differs: whole other subtree fixed |
| `extendSubtree_shallower_incomparable` | Moved node at d+r whose original ancestor at d differs from other node: whole other subtree fixed |

`ancestorAt` only iterates the **original** `CassonGeometricControl.parent` on the **original** vertices. `region_subset_ancestorAt` follows the existing original region nesting. The two incomparable-node formulas use original same-level `disjoint_regions` plus that actual ancestor containment. Together they cover arbitrary finite depths by choosing the shallower depth and the difference; r=0 is also valid. No substitute tree or assumed geometric separation is used to manufacture incomparability.

There is no no-terminal or infinite-branch hypothesis. Arbitrary existing finite vertices and zero-kink leaves are permitted. At root, its region is the whole original root handle, so the exterior-support formula is correctly vacuous.

This is the requested actual ambient producer supported in one original subtree, usable for full-four-dimensional local design reembedding. It is a tree-level consumer of the fixed single-cap theorem, not another finite-family wrapper.

## Compilation, strict gate and source semantics

Official Lean 4.35.0 final **ActualSubtreeRelativeExtension-003** passed with an empty log. The strict all-owned gate **Audit-002** passed **ALL31**, including generated/internal declarations, using only `propext`, `Classical.choice`, `Quot.sound`. Every owned declaration was also checked for axiom/unsafe/partial/implementedBy. The gate prints 22 terminal types and 15 explicit terminal axiom inventories.

The first strict Audit-001 correctly rejected a compiler-generated owned `ancestorAt._unsafe_rec` from the ordinary recursion syntax. Both mathematical recursive definitions were replaced by explicit `Nat.rec`; their mathematical equations and hypotheses are unchanged. The gate was not weakened. Its failed log and the exact pre-repair main source matching the main002 receipt hash are preserved. Thus there were **two audit attempts for this one package**, due to that concrete safety repair; no hidden gate replay or failed-control counterexample claim is made.

A separate read-only internal source semantic review returned PASS for the original object identity, actual cap-chain producer, whole-node/support/outer/root/inverse laws and both incomparable depth cases. It compiled, edited and committed nothing. This is not a human expert or integration L2 certificate.

The two direct imports are fixed single-cap `ActualCapRelativeExtension` at **7b91b99448632907241bfd272ba0c14aa4e9a8bb** and original `ActualTreeRegions` at **611ef5cffea2c42b666ac9d690cf3b0d47e70126**. `direct-imports.json` binds those sources and first resolved existing objects only. The frozen simultaneous-family module is **not imported or called** and is not credited as consumed by this one-address construction. No dependency rebuild or recursive source/object census occurred.

## Precise MISSING boundary

The arbitrary h need not preserve its internal descendants, and no such claim is made. Simultaneous compatibility at multiple finite addresses, full-stage/standard-model identification, six-stage control, transfer of prototype shrinking, infinite composition/conjugacy, shrinking, CH and DET remain unproved here. WholeG, original caps, stages and old mathematics remain unchanged. Only this exclusive new directory was written; root owns Git.
