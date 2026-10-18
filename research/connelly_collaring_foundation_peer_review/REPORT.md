# Independent review: Connelly collaring foundations

**PASS for the two frozen foundation sources.** Reviewer: `geometry_replacement`. The complete source bodies, author freeze manifests and terminal gates, the local full text of Connelly's 1971 paper, and the necessary canonical/reference adjunction contracts were read. No mathematical defect or required repair was found. No author, canonical, reference, configuration or earlier frozen proof was edited.

| Source | Public declarations | SHA256 |
| --- | ---: | --- |
| `FiberGraphPush.lean` | 26 | `2ae9b58f8f621641c4c117125432037d80121395b0fe002767d5dbac50b1a0ee` |
| `CollarExtensionSpace.lean` | 31 | `a8b186597ec2152141ce51e2b8f3d2c8e9c5a22974699e363408b7129dfcbac3` |

## Mathematical findings

The first source constructs the literal affine order-preserving map from each fiber `[a,1]` to `[b,1]`, for `a,b<1`. Positivity of its slope gives exact interval membership, and the reversed affine map gives the complete inverse. Both forward and inverse maps are jointly continuous in the base point. Bottom and top values are exact, and the whole fiber is fixed whenever its two graph heights coincide. The cutoff formula `(1-chi)*f-chi` has the stated bounds, agrees with `f` at cutoff zero, is minus one at cutoff one, and retains the old graph region when it lowers the bottom. This matches the affine graph push on page 181 of the locally supplied Connelly paper; no collar or injective global glued push is supplied as an input to this source.

The second source constructs the actual ordinary adjunction `X+ = X union_B (B times [-1,0])`, with the quotient topology and literal zero-face gluing. Injectivity of both branches and the complete added-versus-old collision formula are genuine quotient consequences. Compactness, Hausdorff separation and closed embeddings use the stated natural compactness/Hausdorff assumptions. In particular compact `B` in Hausdorff `X` makes its inclusion closed; no desired collar is hidden in that assumption. The entire added region below zero is open in the full quotient, by the genuine off-trace quotient theorem.

`GoodPair` is correctly a proof-state invariant, recording an actual closed embedding with its complete graph-region image and its precise boundary graph. The initial pair is proved from the original inclusion and graph zero: the only added point at nonnegative height is the zero seam, already in the old space. It is not an assumed existence of a completed collar.

The terminal results are honestly conditional on a completed `GoodPair` whose graph is everywhere minus one. Full quotient induction then proves surjectivity onto `X+`. The actual homeomorphism has forward map `g`; its inverse pulls back the artificial cylinder to a true collar of the original marked `B` in `X`. The time map sends collar time zero to added height minus one, exactly matching `g` on `B`; this orientation is correct. Complete injectivity and the exact zero marking give boundary membership iff time zero. The half-open initial collar image is open in the whole `X`, because it is the homeomorphic pullback of the open added region of negative height, not merely open in its own image.

## Independent fresh verification

Both complete sources were freshly rebuilt in order into this review directory's independent `objects/`; no author object or other peer object was reused. Official Lean 4.35.0 returned exit zero with empty source logs. The scanner includes public definitions, abbreviations and both named instances and strips leading whitespace. All 57 public declarations were queried; the combined axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

There are 4,771 actual recursive import-header source files. All 4,813 tracked source/configuration/freeze/checker/primary-provenance hashes remain unchanged, and both source hashes match their author freezes. Forbidden-token and unresolved-import checks are empty. The terminal record is `evidence/verification.json`; exact queries are in `evidence/AxiomAudit.lean`. The independent combined input manifest is `source-freeze-inputs.json` and preserves the two separate author freeze manifests.

## Scope still open

These two files do **not** prove the local-patch graph replacement, the finite graph-push induction, existence of a completed `GoodPair`, or Brown/Connelly collaring for an arbitrary locally collared compact boundary. Those are separate author work in progress and are not included in this review. In particular the conditional completed-pair extraction must not be reported as an already unconditional collar theorem. The present compact-`X` extraction is sufficient for the intended compact actual sides; it does not claim the paper's full generality for arbitrary Hausdorff `X`.

Reproduce from the workspace root with `python3 research/connelly_collaring_foundation_peer_review/verify.py`.
