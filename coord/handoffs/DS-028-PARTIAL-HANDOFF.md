# DS-028 partial handoff — formal path concatenation

**Proof commits**: ACK `ea537a42`; time maps `e2c79d09` (receipt `DS-028-TIMEMAPS`, 23 declarations);
pieces and endpoint compositions `6a303d88` (receipt `DS-028-PIECES`, 20 declarations); lifted closed
cover `69b5abd2` (receipt `DS-028-LIFTEDCOVER`, 10 declarations).  **53 declarations**, all
author-compiled under official Lean 4.35 with the standard three axioms and no sorry.
**Environment**: `coord/handoffs/DS-028-environment.json` (the /tmp objects plus the recorded
formal_closed_pasting environment).
**Write scope**: `research/git_deepseek/DS-028-formal-path-concat/` only.

## What is proved

1. `TimeMaps.lean` — `atTime`, `timeReverse`, the closed halves `leftHalf`/`rightHalf` with
   closedness and the covering property, and the restricted doubling maps
   `doubleLeft : C(↥leftHalf, P × I)` (2t) and `doubleRight : C(↥rightHalf, P × I)` (2t−1).
2. `Pieces.lean` — `leftPiece`/`rightPiece` (the representatives reparametrised over the closed
   halves), the endpoint parameter maps `atZeroLeft`, `atHalfLeft`, `atHalfRight`, `atOneRight`, and
   the four endpoint compositions: `doubleLeft ∘ atZeroLeft = atTime 0`,
   `doubleLeft ∘ atHalfLeft = atTime 1`, `doubleRight ∘ atHalfRight = atTime 0`,
   `doubleRight ∘ atOneRight = atTime 1`.
3. `LiftedCover.lean` — the halves lifted to the family bundle's base, with closedness and
   `liftLeft ∪ liftRight = univ`.

## Exact remaining obligations (no mathematical gap identified)

1. ~~**BMR reindexing**~~ **DONE** (receipt `DS-028-REINDEX`, 9 declarations): `pullback_property` and `reindexBMR` (all eight fields); the earlier note below describes the pre-fix state.  (**was**: BMR reindexing (in progress, scratch `Reindex.lean`): reindex a
   `BundleMapRepresentative ξ η f` along a map `sub : C(A, B)` into its base, producing one over
   `pullback ξ sub`.  Seven of the eight fields are proved; the residual is `fibre_injective`, where
   the pullback-point property `x.property : x ∈ PullbackTotal` must be converted to the equality
   `sub x.val.1 = ξ.projection x.val.2` before rewriting (the `simpa only [PullbackTotal,
   Set.mem_setOf_eq]` attempt did not fire; the standard fix is to state the membership through
   `Set.mem_setOf_eq` at the hypothesis's introduction).
2. **Pasting application**: `glue_finite_closed_representatives` with `ι := Bool`,
   `ξ := FamilyBundle (P × I) M W`, `C := the lifted halves`, `f/R := the reindexed pieces`,
   `O := the UniformlyAgree source from hjoin`, `hcompat := the agreement clause of that witness`.
   The endpoint values then follow from the pasting's `∀ j x, S.toFun x = R j.toFun …` because
   `atTime 0` lands in the left half and `atTime 1` in the right.
3. **Time reversal endpoint laws** and the **germ-level terminal** `exists_formal_path_concat`
   (`Quotient.inductionOn` on both germs + `Quotient.sound` with the glued representative, and
   `reparam_comp` for the endpoint equalities).

## Endpoint assumptions (exact)

`hjoin : reparam H0 (atTime 1) = reparam H1 (atTime 0)` at the **germ** level, with
`atTime t : C(P, P × I)` defined as `p ↦ (p,t)`.  No compactness of `P`, no closedness of `X`, no
uniform pointwise parameter choice and no concatenation/path law is assumed; the endpoint equality
supplies the single spatial neighbourhood and the open source of the whole section (that is exactly
the `UniformlyAgree` witness used in step 2).

## Limits

No `d` homotopy equivalence or S2 claim from path concatenation alone.  No acceptance claimed.
