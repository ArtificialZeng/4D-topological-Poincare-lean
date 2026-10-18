# Actual Van Kampen loop-map elimination: foundation batch

Three proof sources are frozen, with **21** public declarations (12 + 7 + 2). Official Lean 4.35.0 author and independent peer gates passed: three complete fresh sources have empty diagnostics, all 21 public declarations use only the standard three axioms, and the 3,441 recursive import-header source hashes remained unchanged. Author configurations (9) and peer source/configuration/provenance records (3,480 total hashes) also remained unchanged. Author evidence is in `evidence/verification.json`; independent evidence is in `../finite_adjunction_group_generation_peer_review/`.

This batch is **the foundation only**. The genuine actual Span height cover and its retractions are being proved separately. No theorem about the actual ordinary finite plumbing attachment is counted as completed in these three sources.

Namespace: `Poincare4D.AdjunctionGroupGeneration`.

## Map property and actual calculus

```lean
KillsPi1 (f : C(X,Y)) := ∀ x g, FundamentalGroup.map f x g = 1
```

This is an explicit property of an actual map, not an assumed normal-generation theorem. `killsPi1_of_nullhomotopic`, `KillsPi1.precomp`, and `KillsPi1.postcomp` are available for the intended actual stage induction. `killsPi1_of_homotopy` and its iff version show invariance under a **free** joint homotopy; they do not require a stationary basepoint track. The proof uses the actual free-circle/loop nullhomotopy equivalence and retains continuity of the entire homotopy.

`killsPi1_of_sigma` derives triviality of a map from a whole disjoint union from triviality on each actual component. It uses the genuine lifting theorem for a continuous path into a Sigma space: the connected interval lies in one actual component. It does not assume that the whole Sigma is path connected. Empty index families and arbitrary component spaces are allowed.

`map_changeBasepoint` records actual naturality of the induced map under change of basepoint, with the official stable `CategoryTheory.End` wrapper handled explicitly. `killsPi1_of_at` uses it to transfer a verified trivial map from one basepoint across a path-connected domain. No connectedness assumption on the target is needed.

The naturality calculation follows the general formula also appearing in the read-only reference `DifferentialGeometry/Topology/VanKampen/CellAttachmentFundamentalGroup.lean`; the new proof uses `Functor.mapEnd` and `.asHom` as required by official 4.35, and does not import or assume that file's cell-attachment conclusion.

## Genuine two-set Van Kampen consequence

`killsPi1_at_of_open_cover` applies the actual proved reference theorem

```lean
DifferentialGeometry.Topology.VanKampen.fundamentalGroup_isPushout
```

to two actual open sets U,V covering X. U, V, and their intersection are required to be path connected. The overlap's fundamental group is **not** assumed trivial. The universal pushout's actual `hom_ext` compares the map induced by f to the genuine trivial group homomorphism; both restrictions agree by the supplied piecewise map-triviality hypotheses.

`killsPi1_of_open_cover` derives domain path connectedness from the cover, then transfers the intersection-basepoint result to all basepoints. `nestedHomeomorph`, `pathConnectedSpace_preimage`, and `killsPi1_union` give the same result inside the actual union subspace U∪V, with all subtype maps explicit.

The group-category comparison currently uses X and Y in the same universe. This covers the actual finite plumbing stages and their successor target spaces. It is not claimed to be a universe-polymorphic group-category lifting theorem.

## Finite star-shaped actual open cover

```lean
killsPi1_of_finite_star
  (U : Set X) (V : ι → Set X)
  (hU : IsOpen U) (hV : ∀ k, IsOpen (V k))
  (hcover : U ∪ ⋃ k,V k = univ)
  (hd : Pairwise fun k l => Disjoint (V k) (V l))
  [PathConnectedSpace U] [∀ k, PathConnectedSpace (V k)]
  [∀ k, PathConnectedSpace (U ∩ V k : Set X)]
  (f : C(X,Y))
  (hfU : KillsPi1 (f.comp (subsetInclusion U)))
  (hfV : ∀ k, KillsPi1 (f.comp (subsetInclusion (V k)))) :
  KillsPi1 f
```

Here ι is any finite index type. `killsPi1_fin_star` proves the actual Fin-n induction, returning path connectedness of the union and triviality of its restricted map together. Pairwise disjointness of the leaves makes the overlap of the accumulated union with the next leaf exactly U∩V_k. Thus the induction uses actual path-connected overlaps at every application of Van Kampen. It does not silently insert cycles between disconnected child components, require the overlaps simply connected, or assume a generation conclusion as data. The Fin-0 case keeps the full central open set U.

## Verification and remaining work

```sh
python3 research/finite_adjunction_group_generation/verify.py
```

The script compiles all three complete sources to fresh `evidence/objects`, then checks all 21 public declarations using those objects first. It records exact frozen source hashes, actual recursive import-header source hashes and package configuration hashes before and after, declaration scans allowing leading whitespace, complete command logs, forbidden tokens and unresolved imports. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.

A missing cached official Mathlib object was built with the targeted command `lake build Mathlib.Topology.ContinuousMap.Sigma`; the source of Mathlib and all frozen project/reference proof sources were unchanged.

Still required for the intended actual ordinary attachment consumer: actual open-star domains in the real Span, their full cover/disjointness/PC overlap proofs, and real joint retraction homotopies; then transport through the already proved actual child-collar absorption comparison. Those geometric claims are not fields or hypotheses of a claimed completed actual attachment theorem in this batch. No assertion of contractibility, Casson standardness, framing, or final 4D recognition is made.
