# Independent review: homotopic parent attachment

Verdict: **PASS**. No defect found. Reviewer: supported_avoidance, independent of the three proof sources' author. No frozen source, canonical source, or delivered ZIP was modified.

## Frozen source identity

| Source | SHA256 | Public queries |
| --- | --- | ---: |
| `JointRetracing.lean` | `4b15176299b4fdbc87eff29a0dfeacd348f04ff77dab37a23e611fe248507351` | 34 |
| `ParametricAdjunction.lean` | `bd793233f39049459f8509b047d97a30e5a6417aaf03839f6ae9e334d59c54ed` | 7 |
| `HomotopicParentAttachment.lean` | `0a7c1fbe99bce1984867d8f30ef3d34cbe5faffe6c823b8250f8259c32fe0d20` | 39 |

All complete proof bodies were read at these hashes, including the explicit interval formulas and quotient descent. `semantic-read-hashes.json` records the read identities.

## Mathematical review

1. **Joint retracing, not pointwise choices.** The helper treats arbitrary parameter space A throughout. The original composite `((C.trans K).trans K.symm)` allocates its cylinder segment to the first quarter, K to the next quarter, and reverse K to the last half. The proof matches these actual timings. `loopTime` is the continuous triangular excursion given by two clamped linear functions. Scaling this excursion by `1-u` contracts the K/reverse-K excursion. At the branch time 1/4, both sides are exactly the common value d(a), independently of u. `continuous_if_le` proves continuity in u, time, and A together. At u=1 the result is C followed by a constant tail; interpolation of the clamped quarter-time to ordinary time removes that tail. Both stages fix both path endpoints for every parameter a. The resulting `HomotopyRel` has the claimed orientation from retraced composite to C.

2. **Actual time-product quotient topology.** `ParametricAdjunction.descFun` is a `Quot.lift` on the ordinary adjunction, with both directed seam relations checked from the explicit equality for every time and attaching parameter. The full representative composite is literally `Sum.elim L R` after `Homeomorph.prodSumDistrib`. Joint continuity follows from Mathlib's `IsQuotientMap.continuous_lift_prod_right`, whose locally compact factor here is the actual unit interval. It does not require A, B, P, or the target to be locally compact or Hausdorff, nor does it silently assume that products of arbitrary quotient maps are quotient maps.

3. **Correct attachment direction.** For H from f0 to f1, the map from `Span i f0` to `Span i f1` traverses the target cylinder followed by the reverse parent homotopy. Thus its free end is exactly `lower(f0 a)`, which is the required source seam value. Original child points map to the original child; the parent map is pointwise the identity on P. The map is descended from the actual representative sum, rather than postulated by a universal-property field.

4. **Both inverse homotopies are coherent and relative.** `composite_product` computes backward-after-forward as exactly the retracing family with the above quarter/quarter/half timing. Cancellation descends first through the mapping-cylinder quotient and then through the outer Span quotient. The first descent fixes the original B branch and the cylinder free end at every time; the second fixes the whole P branch. The endpoint formulas establish inverse composite at time 0 and identity at time 1 on every quotient representative. `returnHomotopy` is relative to the literal union of the images of the original B and whole P. Applying it to H.symm supplies the other inverse homotopy, with `Homotopy.symm_symm` correcting its type. This does not assume separately chosen endpoint-compatible homotopies.

5. **Precise scope.** The terminal `spanEquiv i H` needs only topological A, B, P, continuous maps i/f0/f1, and the actual jointly continuous homotopy H. Neither leg is assumed injective, a cofibration, or a homotopy equivalence. Empty parameter/child/parent cases are covered by the statements without added nonemptiness assumptions. Both maps and inverse homotopies fix every original child point and every parent point; the whole cylinder interior is generally moved. This result concerns actual double mapping cylinders and is not a blanket homotopy-invariance theorem for arbitrary ordinary pushouts. It does not establish required zero framing, Casson standardness, or the final Poincare theorem.

## Independent fresh verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All three complete sources were compiled, in dependency order, to this peer directory's own fresh objects. Only those fresh objects and the stable canonical Lake environment were used; none of the author's three objects was used. Each source emitted zero diagnostics and zero warnings.

All **80** named public declarations were independently extracted with leading whitespace allowed, and the extracted names match the author's explicit declaration manifest. Every declaration was queried using the peer objects. The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`; no query warning, forbidden proof token, or unresolved import occurred.

Actual recursive import-header traversal resolved **4099** Lean source files. All those sources plus the full Lake/package configuration set and provenance scripts/manifests gave **4136** tracked hashes; every hash was unchanged before and after, and all three frozen source SHAs matched. Fresh object identities are separately recorded in `evidence/fresh-object-hashes.json`.

Evidence: `evidence/verification.json`, `evidence/declarations.json`, `evidence/environment.json`, per-source logs, `evidence/all-public-axioms.log`, and before/after hash manifests. Reproduce from the workspace root with `python3 research/homotopic_parent_attachment_peer_review/verify.py`.
