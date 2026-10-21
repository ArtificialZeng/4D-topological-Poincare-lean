# Original cap-relative ambient extension — PASS

`Poincare4D.ActualCapRelativeExtension.extendCap` constructs a self-homeomorphism of the **original** `CompactHandle n`. Inputs are the original finite signed parent `sign`, a genuine port `k : Fin n`, any child count `m`, a self-homeomorphism `h` of the original `CompactHandle m`, and only `FixesOuter h`: pointwise fixing the entire original `parentOuterN` attaching solid torus. Every closed normal-disk parameter and its rim is quantified.

The original `ArbitraryTree.cap`, `block`, `capCoordinates`, `Filled sign`, corrected child mark and attaching map are retained. No ambient extension, frontier equality, desired pair identification or shrinking hypothesis is supplied. No wholeG or cap map is changed.

## Actual construction and seam

`zeroChildAction = capCoordinates.symm.trans (h.trans capCoordinates)` acts on the entire original zero-child space. `zeroChildAction_mark` (source lines 48–58) uses the original `capCoordinates_outer`, the inverse of the original `traceRescale m`, and `hh` itself. Thus every point of the original zero-child corrected trace is fixed; this is stronger than fixing only its core or two-dimensional boundary torus.

`childrenAction` acts by this conjugation at `k` and by identity at every other original Sigma component. Both continuity and inverse fields are constructed from those actual component homeomorphisms. `filledExtension` (95–104) directly instantiates the existing original `DifferentialGeometry.Topology.adjunctionHomeomorph` with the same original two attaching legs, trace identity and parent identity. The actual child seam equation is the proved `childrenAction_mark`. The old constructor uses quotient lifts for the forward map and component inverses for its inverse, with both inverse laws and both continuity proofs. Finally `extendCap` (120–123) conjugates this original quotient homeomorphism by the same original `finitePair sign`.

## Public terminal laws

| Declaration | Exact scope |
|---|---|
| `extendCap_cap` | For every point of the **whole** selected original child handle, `E (cap sign k m x) = cap sign k m (h x)` |
| `extendCap_other_cap` | Every other original port `l ≠ k`, **any** child count `j`, every point: original cap fixed |
| `extendCap_block` | Entire original parent kinky block fixed pointwise |
| `extendCap_outer` | Entire original parent attaching solid torus fixed, including disk and rim |
| `extendCap_outside` | Every point outside the selected original whole cap range fixed; derived from the original block/caps cover, without a frontier assertion |
| `extendCap_symm_cap`, `extendCap_symm_outside` | True inverse acts by `h.symm` on the selected cap and identity off it |
| `extendCap_symm` | The inverse is exactly the same construction applied to `h.symm`; its outer-fixing proof is derived from `hh` |
| `extendCap_range` | Selected original whole cap range preserved setwise |

The case `m = 0` is allowed throughout. For `n = 0` there is no `k : Fin 0`; `no_zero_port` records that empty-port fact, without manufacturing a nonexistent extension instance.

## Verification and fixed dependencies

Official Lean 4.35.0 compiled `ActualCapRelativeExtension-002` successfully with an empty log. The sole assembled `Audit-001` passed: **ALL31**, including generated/internal declarations; allowed axioms are only `propext`, `Classical.choice`, `Quot.sound`. Every owned declaration was also checked against axiom/unsafe/partial/implementedBy. The audit prints the exact relative input and terminal types, plus ten explicit terminal axiom inventories. No dependency was rebuilt. The first local elaboration attempt is preserved; its two terminal simplification failures were repaired and are not mathematical counterexamples.

`direct-imports.json` binds only three direct imported sources and their first resolved existing objects. The necessary old `capCoordinates_outer` source is recorded separately. Exact last-source SHAs: original `ActualFiniteCaps` **611ef5cffea2c42b666ac9d690cf3b0d47e70126**, original DG `Attachment.Homeomorph` **fd2f07fba4c6c102ba626c59153ad98da8f0d442**, frozen `ActualMultiChildContract` **b09f572352e3a49b9128b851f331fa5683742fde**, original `ActualSignedCoface` **3cb7877577ecf37376e26c8db74f73186c4b9984**. No recursive source/object census was performed.

A separate read-only internal source semantic check returned PASS: sole full-outer input, actual original seam consumption, original quotient and finitePair, all whole-cap/other-count/block/outer/support/inverse laws, and honest zero cases. It did not compile or edit files. This is not a human expert certificate or an integration L2 claim.

## True consumer and MISSING boundary

This is an actual local ambient-extension foundation for original-tree full-four-dimensional finite-depth relative extension and carrier seam charts. It provides one original cap action supported inside the entire original cap while fixing the original parent piece.

This module does **not** assemble simultaneous finite families, recursively compare full tree stages, identify a G-cap image with a preexisting standard four-dimensional model, establish all-depth conjugacy, transfer the old prototype `DesignTree.shrinksInside_rel_stage`, or prove shrinking, an infinite ambient limit, Casson standardness, CH or DET. It makes no smoothness or smaller-support claim. Claude/native/quotient-nullhomotopy sources were untouched. Root owns Git.
