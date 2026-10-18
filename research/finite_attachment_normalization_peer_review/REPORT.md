# Independent review: actual finite attachment normalization

**Verdict: PASS.** Reviewer: `cell_stretching`, independent of root, the reviewed consumer's author. The entire proof source and all 11 declaration contracts/proof bodies were read. The three raw dependency sources were also read or rechecked against their previously reviewed contracts and were freshly compiled. No author, dependency, canonical or ZIP file was edited.

Reviewed source: `research/finite_attachment_normalization/FiniteAttachmentNormalization.lean`.

Frozen SHA256: `777fc9670340234349d6b17797a9a548d06120a053429bafbd0c9cd604ec903e`.

## Independent official gate

`evidence/verification.json` records PASS under official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The peer gate first rebuilt `FiniteChildTraceHomotopy`, `HomotopicChildAttachment`, and `FiniteParentTraceHomotopy` from complete sources into this review's `objects/`, then compiled the complete consumer there, and finally ran all 11 public `#print axioms` queries. No author research objects occur in `LEAN_PATH`.

All four complete-source logs are empty. All five stages exit 0 with no warnings. All 11 public declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The three dependency hashes and the reviewed consumer hash agree with their exact freeze manifests. The actual recursive import-header closure has **5,167 sources**; with configurations and recorded freeze/provenance/script metadata, **5,210 hashes** remain unchanged before and after. Forbidden-token scans of the four fresh research sources and unresolved-import checks are empty. The author's final PASS record matches the exact consumer hash, all 11 queries and their count.

Reproduce from the workspace root:

```sh
python3 research/finite_attachment_normalization_peer_review/verify.py
```

The exact commands, environment, fresh object hashes, complete logs, declaration list and before/after hash inventories are in `evidence/`. This is a separate independent consumer gate against canonical321 dependencies, not integration into the main project.

## Mathematical contract and all declarations

`Model` (lines 20–22) is the actual double mapping cylinder with the proved component-constant **child attaching map** and the actual positive canonical-circle **parent attaching map**. It retains the entire Sigma-family of child spaces and the literal `PinchedInterval n` parent. It does not replace all children by one point, assume the family connected, discard child blocks, or claim either attaching leg is a homotopy equivalence.

`pinchedEquiv` (lines 24–29) composes the actual parent trace normalization with the actual child trace normalization in the correct order. After the first equivalence, the parent leg is already `canonicalMark count`; the second changes only the child leg to `componentConstants childSign`. Both homotopies were proved on the **whole closed solid-torus trace**, jointly in time, angle and normal coordinate. They are not pointwise selected circle homotopies. The parent dependency chooses one entire free circle homotopy per discrete kink index, then composes it continuously with the actual source angle and projection; this does not assert based homotopy or framing.

The four `pinchedEquiv_child`, `pinchedEquiv_parent`, `pinchedEquiv_symm_child`, and `pinchedEquiv_symm_parent` formulas (lines 31–65) are exact pointwise identities on the original child and pinched-parent coordinates. Their type signatures use the correct mapping cylinder for each changed child leg. Cylinder interiors can move. No equality of the old and new cylinder types or of their interior points is asserted.

`nextEquiv` (lines 69–73) starts from the genuine ordinary `FiniteKinkActualChildren.Next`, not a space defined by the desired target model. It first consumes the already proved actual ordinary-to-pinched-parent comparison, including the real child collar absorption, then the just described two-leg normalization. Consequently it is an actual constructed homotopy equivalence; no desired equivalence or recognizability premise has been inserted.

The forward parent formula `nextEquiv_parent` (lines 75–83) is exactly the actual parent inclusion followed by projection to the literal pinched parent. The forward child formula `nextEquiv_absorbedChild` (lines 85–96) explicitly starts from the actual child inclusion of `absorption(mappingCylinderOriginal b)`. This is the correct retained B-coordinate after the ordinary-adjunction/cylinder comparison. It does **not** claim identity on the unabsorbed child collar.

The reverse formulas are equally explicit. `nextEquiv_symm_parent` (lines 99–113) includes the pinched point through the actual graph/core inclusion into the old parent, then through the actual ordinary parent inclusion. `nextEquiv_symm_child` (lines 116–133) returns the same absorbed child expression as in the forward formula. Both proofs use the real comparison homeomorphism's exact lower/cell formulas in the correct direction. They do not silently cancel the collar absorption or replace it by an identity map.

All declarations quantify over every n, every parent sign family and independently varying child kink counts/signs. There is no n > 0 or positive-child-count premise. The n = 0 trace and child family are empty, and the full zero-kink pinched interval remains in the model. No artificial generator or nonempty family is introduced.

## Scope

No defect or required repair was found. This batch gives the actual ordinary finite attachment an explicit two-leg-normalized **homotopy model**, with exact forward/inverse formulas on the parent and the correctly absorbed children. It is not a homeomorphism, preferred zero-framing comparison, computation of the new model's fundamental group, contractibility proof, Casson-handle standardness theorem, or completion of the original 4D recognition benchmark.
