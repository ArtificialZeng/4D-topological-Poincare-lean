# Independent semantic audit: actual partial-boundary edge models

Result: **PASS**. No source changes or repair requests. Official Lean 4.35.0 independently checked all three frozen sources, then rechecked their complete source bodies with every explicit public declaration queried by `#print axioms`. All six checks returned exit 0, no diagnostics or warnings. All **82** queries use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. The three target hashes and seven dependency hashes were identical before and after the checks.

Reproducible evidence: [`attachment_edge_models_semantic/verification.json`](attachment_edge_models_semantic/verification.json), its per-module `kernel.log` / `axioms.log`, before/after hash manifests, official-toolchain log, and `run_review.py`. The checks use the research import chain in the isolated stable project. Main147, the original reference, and the RC3 snapshot were not edited.

| Source | Public queries | Frozen SHA256 |
|---|---:|---|
| `attachment_manifold_route/EdgeSlice.lean` | 41 | `668e27400266c1064980cf7e3bbbc31a1506573700565b2fb9e315c1d5a13984` |
| `attachment_manifold_route/AdjunctionProduct.lean` | 18 | `0504600d55b78d896b18923143f4b372728d095b30c1d34d6fccfa66d33bcf15` |
| `attachment_edge_atlas/EdgeHalfSpace.lean` | 23 | `9aeef9f16ce9d15e029098b39ced929bc7c075cde2c9ac781d8d2f9b72560f73` |

## Actual two-dimensional quotient and its inverse

`EdgeSlice.lean:21–35` defines the ordinary adjunction of the closed quadrant and the closed upper half-plane, identifying `(s,0)` in the two pieces for every `s ≥ 0`. The child map `(x,y) ↦ (y,√x)` and the rotated quadrant-square-root parent map (`:37–41`) have the same value on the actual attaching ray (`:51–62`). Their continuous descent (`:64–75`) uses the actual reference adjunction relation.

The inverse is pasted on the two **closed** halves of the target half-plane. At their overlap `u=0`, its two raw formulas need not be identical in the disjoint sum: `inverse_seam` (`:103–114`) proves that they are identified by the original adjunction at parameter `v²`. The finite closed-cover pasting (`:116–158`) therefore gives actual continuity, including at the origin. The four explicit branch inverse calculations and quotient induction prove both global inverse identities (`:160–213`). `edgeSliceHomeomorph` (`:217–223`) consequently has proved continuity and two-sided inverses; no flattening, manifold, or injectivity conclusion is a supplied field.

## Four-dimensional quotient/product topology

`AdjunctionProduct.lean:54–68` proves joint continuity of the inverse map using the actual quotient map and `IsQuotientMap.continuous_lift_prod_left`. The unchanged factor is explicitly assumed locally compact. This is the substantive hypothesis needed here; the proof does not assume that an arbitrary quotient commutes with products. The inverse identities (`:74–83`) are actual quotient inductions, and `productHomeomorph` (`:87–104`) preserves both canonical branch inclusions pointwise.

For the actual edge model, the factor is `ℝ × ℝ`, so local compactness is available. `EdgeFour` (`:113`) is the **four-dimensional product-piece adjunction**, rather than merely a renamed product with the two-dimensional quotient. `edgeFourHomeomorph` and its branch formulas (`:117–126`) supply the proved bridge between those actual topologies.

## Standard half-space and exact remaining boundary

`EdgeHalfSpace.lean:28` composes this actual model homeomorphism with the previously proved finite-coordinate `cornerModel`; its normal coordinate is the standard `EuclideanHalfSpace 4` coordinate zero. The child normal is `√x`, and the parent normal is the first nonnegative square-root coordinate (`:32–35`). The parent zero criterion (`:43–62`) correctly gives `parent.x ≤ 0 ∧ parent.y = 0`, not the whole old parent boundary.

The boundary set (`:64–69`) is the union of the actual images of the unglued child face `x=0` and the nonpositive parent boundary ray. `normal_zero_iff` (`:81–93`) proves this equivalence for **every point of the entire actual quotient**, using representative induction in one direction and the actual images in the other. The positive attaching ray has normal `√s > 0` (`:95–103`), so it is correctly interior; the common origin remains boundary.

The global chart (`:106–110`) is built from the proved homeomorphism. The Mathlib boundary-point and manifold-boundary equalities (`:112–126`) follow from the standard half-space frontier formula and the exact physical boundary criterion, rather than assuming them. The manifold assertion (`:128–131`) is C⁰. No smoothness or framing is claimed for the square-root model.

## Scope and remaining comparison

These sources prove a genuine actual closed partial-boundary **edge model** globally homeomorphic to the standard four-dimensional half-space, including exact identification of its unglued boundary. They do **not** yet identify a neighborhood of an attaching edge in `ActualPlumbingAttachment.Next` with this model. The actual protected tube/child corner attaching trace must still be matched in full transverse coordinates, matching neighborhoods shown saturated with open quotient image, and both comparison inverses proved. Nor do these sources provide an atlas on an entire attached stage, the corresponding induction through all actual finite stages, framing, an infinite Casson handle, or the final Poincaré theorem.

The author's route README states these remaining obligations accurately. No assumed manifold, cofibration, edge-chart, homotopy equivalence, generation, or framing premise conceals them in the three checked modules.
