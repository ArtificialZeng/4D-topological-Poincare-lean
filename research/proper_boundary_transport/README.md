# Actual paired-collar push

This batch proves the boundary transport step for an **actual supplied paired collar**. It does not assume the desired homotopy equivalence or any complement fundamental-group assertion.

Let `e : C(B × I, M)` be a closed embedding and suppose `e '' {p | p.2 < 1/2}` is open in the whole space `M`. Its literal zero boundary is `collarBoundary e = range (fun b => e (b, 0))`. No compactness of `B` is used. If a subset `S` obeys the actual whole-collar equation `e (b,t) ∈ S ↔ b ∈ A`, then:

* `push e he t` uses `max(t/2,s)` in collar height and is the identity off the initial strip. The joint map `I × M → M` is continuous, starts at the identity, preserves membership in `S` for every time, and at positive time avoids the entire zero boundary.
* `complementHomotopyEquiv` has the literal inclusion `(collarBoundary e)ᶜ ∩ Sᶜ → Sᶜ` as its forward map.
* `ambientHomotopyEquiv` has the literal inclusion `(collarBoundary e)ᶜ → M` as its forward map.
* `innerInclusion_bijective` and `ambientInclusion_bijective` refer to these original inclusion homomorphisms and their actual basepoints.
* `complement_bijective_all` transports a boundaryless interior complement theorem through the commuting inclusion square, to every basepoint of `Sᶜ`. Its basepoint path is constructed from the same collar homotopy, so no global path-connectedness hypothesis is inserted.

To apply this to a manifold pair, the collar zero image must actually equal the manifold boundary, and the whole-collar product equation must be established for the proper surface. This batch neither constructs a collar for an arbitrary proper normal immersion nor silently identifies a chosen zero image with the manifold boundary. The `hi` premise in the last generic transport theorem is the boundaryless theorem to be transported, not a geometric field claiming the final result.

## Verification

`python3 research/proper_boundary_transport/verify.py` freshly compiled both whole sources in order into `objects/`, with official Lean 4.35.0. Both logs are empty. All **29** public definitions/theorems were queried and depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Own-source hashes stayed fixed. `verification.json` and `source-freeze.json` record the results.

Scope: author fresh own-source/public-axiom verification; no independent peer or full recursive dependency-hash audit is claimed. No canonical, package, reference, or other frozen research source was edited.

## Composed proper-boundary geometric-dual theorem

`ProperGeometricDualComplement.lean` is a separately frozen follow-up (one source, eight public declarations; `verification-proper.json` / `source-freeze-proper.json`). Its final theorem `complement_bijective_of_paired_collar_geometric_dual` genuinely calls the proved `NormalImmersionComplement.complement_bijective_of_geometric_dual` on the interior, then applies the same paired-collar square to the original spaces. No interior fundamental-group statement is a premise.

The source is a connected smooth manifold with boundary, with an actual closed collar whose zero image equals the manifold boundary. The actual ambient collar preserves the whole image as a product. The original map has the precise boundary preimage equation and closed whole image. The theorem constructs the restricted interior map, its complete range equation and closed range, the source interior's boundaryless Euclidean atlas, and both interiors' connectedness. Actual interior regular/double normal charts and an actual interior geometric dual with full normal patch are geometric inputs. The conclusion is the original complement inclusion's fundamental-group bijectivity at every original complement basepoint.

The only new library build was the necessary existing `DifferentialGeometry.Topology.Manifold.InteriorAtlas` module, successfully built without editing reference sources or configurations. Its library module-system warnings are retained in `interior-dependency.log`; the new complete source itself has an empty diagnostic log. `PAIRED_COLLAR_GAP.md` specifies what remains to construct a compatible collar for an arbitrary proper normal immersion.
