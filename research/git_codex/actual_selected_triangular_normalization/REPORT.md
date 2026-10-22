# Selected triangular normalization on the actual changed map

This packet proves the second supported source normalization for the SAME original prescribed thickening `Tn`, isolated packet `P`, and caller-selected nonlinear normalizations `J`. It constructs the first finite source change internally, then the second one, and proves the actual endpoint collision formula. With the explicitly supplied ambient orientation and connected source, the formula is literally `KinkyPlumbing.signedSwap` with the sign computed from the selected left normal determinant.

This is a finite geometric result. It neither proves an infinite Casson standardness theorem nor embeddedness, DET, or handle cancellation. It is author verification, not independent human semantic certification of Freedman's full argument.

## Exact changed map and quantifiers

`SelectedTriangularTarget.lean` was compiled and frozen before the proof. `OrientedSelectedTriangularTarget.lean` was separately compiled and frozen before its proof. Neither raw target accepts a successful global source change or triangular normalization as an input.

The raw source interface is the genuine selected prescribed-thickening interface: native smooth four-manifold, global smooth `d`, compact `S`, prescribed thickening `Tn`, isolated double-point packet `P`, positive common original radii with source-room containment in `interior S`, and the SAME previously constructed family `J : ∀ i, SameHPairNormalization Tn P i δ ρ`. It does not reconstruct `Tn` or `J` from earlier A/D inputs.

The explicit oriented target additionally retains `[PreconnectedSpace S]`, native interiority on all `S`, the smooth native prescribed section on `O`, and `oX : ManifoldOrientation JFour X 4`. These are mathematical hypotheses. Orientation is not inferred from rank or contractibility. Root's sealed `870f702830338d53a05909a22f26a053d21f3612` theorem `selectedPrescribedSignsTarget_holds` consumes these same data and proves the actual determinant product and reflection equality.

Write `K = Z.K` for the first finite change and `L = A.K` for the second. The definitions are literally

```
secondStageChange K L t p = K 1 (L t p)
(secondStageChange K L t).symm p = (L t).symm ((K 1).symm p)
secondStageMap Tn K L t = Tn.H ∘ K 1 ∘ L t.
```

At second-stage time zero this is `Tn.H ∘ K 1`, not a claim that the original `Tn.H` was unchanged. The previously proved first family joins the original source parametrization to that first endpoint. The original interior normal field `u`, all normal jets, and all point values of `Tn.H` are not asserted to be unchanged.

## Actual geometry

The main theorem uses `selectedSameJGermGlobalTarget_holds` once, keeping the original `J`. The intermediate `second_stage_for_given_endpoint` can also act on an already selected first `K`; its matching hypotheses are eliminated in the raw main theorem.

Choose `s = min a (min b η) / 2` inside the previously proved disjoint source rooms and first-stage matching core. Existing `finite_source_rooms` supplies actual supported triangular source isotopies, with a common positive `ε < s`. Their order is the actual `Λ⁻¹ ∘ triangularPath`; the first endpoint applies `Λ`, so these maps cancel in the required order. Each second source map preserves its room in both directions. Its image therefore remains within the genuine first-stage matching core at every relevant time. The proof uses this room preservation, not a convexity or small-track assumption.

The finite assembly uses translated, pairwise-disjoint actual supports. Room placement in the original thickening domain follows from `J.left_room/right_room` at the fixed zero-axis and the original axis identities. No successful compatible plumbing wrapper is introduced.

For every original representative, on the full common closed core, the endpoint is

```
left  : H0 (p.1, reflection J.left.change p.2)
right : H1 (q.1, reflection J.right.change q.2).
```

The two actual normal-form target-membership statements are proved from the original `J` chart laws after the room-preserving source maps. Actual chart inverse injectivity then gives

```
left image = right image
  ↔ q = (reflection J.left.change p.2, reflection J.right.change p.1).
```

The sign-free theorem keeps both real signs. The oriented theorem uses the compiled same-`J` sign bridge and proves the equivalent full formula

```
q = KinkyPlumbing.signedSwap (decide (normalDet J.left.change < 0)) p.
```

No determinant is assumed positive individually. Both common signs remain possible.

## Transport and protection

`SelectedTriangularTransport.lean` proves jointly smooth forward and inverse second-stage changes, preservation of the original product domain `Tn.omega × ball 0 Tn.radius` in both directions, and native smoothness and full rank of the changed thickening there. Rank follows through the true manifold derivative chain rule and the genuine source diffeomorphism.

Every zero-axis point is fixed for all real times. Hence the original disk `d` is retained. Every point of `frontier S × ℂ`, including every normal parameter, is fixed in both directions. There is one genuine open neighborhood of that entire physical frontier fixed at every time: the complement of the union of the two compact supports, each lying over `interior S`. The changed map agrees with original `Tn.H` there.

This does not assert that every smaller independently selected product domain is preserved. A downstream quotient consumer must retain the exact pullback domain, or separately prove any further domain invariance. The local canonical collision theorem on the common cores does not by itself classify every global collision of the changed map or construct a full marked standard finite quotient. Those are separate consumers; no duplicate quotient transport is implemented here.

## Dependency and verification scope

`SUPPLIER_PINS.json` records eleven selected source/object/accepted-receipt/log bindings and actual first `LEAN_PATH` resolution. Existing finite composition, supported triangular isotopies, original same-J relative-germ assembly, and the new genuine sign bridge are reused. No dependency bank was rebuilt or exhaustively hashed. Historical transitive provenance qualifications remain inherited.

`VERIFICATION.json` binds the accepted owned mathematical bytes to actual official Lean 4.35.0 objects and receipt snapshots. The audit requires both theorem constants to have precisely the frozen target types and both expanded consumers to be definitionally equal to them. It includes all owned named, private, and generated declarations and rejects owned axioms, unsafe/partial declarations, or `implementedBy`. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. Every failed attempt is retained; the transport's first attempt failed in elaboration of a joint inverse smoothness intermediate, repaired by making its actual function type explicit.

## Final gate observation

**AUTHOR_COMPILED: ALL28 / 7 mathematical modules / 4 internal / 0 private; 1 warnings.** Both exact frozen targets and both literal expanded consumers pass official Lean 4.35.0, standard-three-axiom and all-owned safety gates. Named generated declarations are included. 1 failed attempts are retained.

