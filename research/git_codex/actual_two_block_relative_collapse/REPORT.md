# Original two-block whole-seam relative collapse

Task: CX-ACTUAL-TWO-BLOCK-RELATIVE-COLLAPSE.

## Exact scope

`actualTwoBlockRelativeCollapseTarget` was frozen at
`f84900c29f22930ba0c267342358ffd3ce560072`. The theorem uses the actual quotient
`AdjunctionSpace (correctedMark childSign) (explicitAttachMap sign (fun _ => m) k)`.
Its attaching set is the entire original solid torus, with its `(z,w)` marking.
No replacement two-core space or assumed homeomorphism is used.

The final signature has only `n m sign childSign k`. It produces a
`StrongDeformationRetract` onto the image of the original parent port spine
union the original child core. The one-kink resident prevents interpreting the
result as a zero-port vacuous case.

## Construction and consumed dependencies

1. The actual child block retracts relative to its core AND its ENTIRE negative
   face. This is supplied by `actualBlockNegativeFaceCollapseTarget_holds`,
   which internally constructs the original corner-edge NDR.
2. Keep the parent fixed and descend that child homotopy through the original
   adjunction quotient. Its first endpoint lies in child-core union parent.
3. On this closed cover, keep the child core fixed and apply the already proved
   original parent-port retraction. At an intersection, an original marked
   child seam point in its core attaches into the actual parent port spine.
   `original_child_core_attaches_in_port_spine` proves precisely this from the
   original normal-zero parameter equation. Closed embeddings follow from
   compactness of the original attaching torus and injectivity of BOTH original
   attaching maps; they are not supplied as unexplained final hypotheses.
4. Pull back the second homotopy along the first retraction and concatenate
   the two `HomotopyRel` objects. The requested union is fixed throughout.

`original_whole_marked_seam` records equality of the two original seam
representations at every time and every `(z,w)`. The common seam is allowed to
move in phase two; no claim says the entire seam is pointwise stationary.

Generic intermediate theorems explicitly accept child/parent SDRs and overlap
compatibility. The original final theorem actually supplies all of them.

## Source correspondence and limits

The original object correspondence is the existing project's signed kinky
block / original attaching-map construction and the source map in
`actual_reembedding_contract/SOURCE_MAP.md`. This lemma supplies a finite
relative-spine operation on those objects. It is NOT a formalization of all
Freedman 1982 Lemma 4.4, Theorem 5.1, or Casson handle standardness.

Remaining: compatible induction on the whole Stage/tree, whole negative face
and other protected ports for the multi-block result, piecewise smooth/framed
geometric correspondence, controlled reembedding, design/gaps, infinite limit
and residual-set extension. It proves no embedded Whitney disk, DET, actual
2/3 handle cancellation, or final same-W product.

## Verification

Official pinned Lean 4.35.0. `VERIFICATION.json` binds the final sources,
archived environments, object hashes and compiler receipts. Raw consumer and
frozen target must be definitionally equal to the main theorem type. The gate
checks every owned public/private/generated declaration for transitive axioms
outside propext/Classical.choice/Quot.sound and rejects owned axioms, unsafe,
partial or implementedBy declarations. Earlier failed attempts are retained.
No dependency or whole-library rebuild is claimed. Limited source review is a
separate record and discloses the reviewer's participation in NDR suppliers.
