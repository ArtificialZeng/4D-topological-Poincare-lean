# First ordered sibling and first fork on the actual unary defining data

The ambient compact quotient is `Unary.data.K`, with the literal
`ActualStableStage.definingData` and the accepted single-generator `unaryOrdered`.
The first upper package is at word `[true]`, index `0 : Fin 1`, depths 6–11.
The first lower branch is `eventuallyTrue [false]`. It first differs from the
all-true branch before either has taken an edge, so the common stage is Stage 5.

- `R10FUnaryAssociation.packageMap` embeds the entire package, with the full corrected
  mark at depth 6 and the actual explicit attaching map read in depth 5.
  `ordered_tail` gives the exact ordered combinatorial tail equation.
  The top branch uses canonical defining data at every depth, with the exact
  full negative mark and finite package comparison.
- `R10FUnaryQuotient.shiftK_embedding` descends the actual iterate of the corrected cap map
  to a compact embedding. `shiftK_finite` compares all stages and `shiftK_endPoint` reads
  the quotient end. `no_shift_fork_overlap` rejects every such shift as a first
  lower chart paired with this top chart. The positive end lies outside Stage 5.
  `no_identity_fork_overlap` separately rejects the identity chart at that fork.
- `R10FUnaryFork.firstFork_overlap_iff` reduces the exact first-fork overlap clause,
  under the common Stage 5 equation, to exclusion of the top end and containment
  of the common normal-rim traces in the same Stage 5. This uses the actual
  `positiveFrontier` definition. The test input `firstFork_commonStage_input` exists
  on the canonical quotient, and the identity fails the overlap test.

The first missing sibling is `Nonempty Unary.FirstMarkedSibling`. It needs Row 10's
canonical R4 source on the first right package, its actual defining record, the
ordered tail, and the pointwise marking in the selected `RootCoordinates`.
The source's set-level negative equality alone does not supply that pointwise marking.

For the selected sibling `S`, the next target is `Nonempty (Unary.FirstForkExtension S)`.
The lower compact chart must agree on the entire common Stage 5, carry the sibling
by the exact commuting equation, exclude the top end from the image of its positive
frontier, and control the common normal rim in Stage 5. Nesting with this top
branch follows from its surjectivity. General branch-to-branch nesting
(`GeometricAssociationR4.nesting`), `common_stage`, `package_commutes`,
`sibling_commutes`, and `frontier_overlap_control` for all forks are still open
as part of `R10F.AssociationChoice`. These statements concern the selected unary
specialization. A general source may produce a different defining tree.
