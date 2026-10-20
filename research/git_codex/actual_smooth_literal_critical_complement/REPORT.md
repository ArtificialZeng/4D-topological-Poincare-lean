# Canonical smooth actual literal critical complement

Author result: the actual literal closed attaching/belt tube complement homeomorphism is C-infinity in both directions, in the inherited open subsets of the original canonical endpoint full-level atlases. `canonicalLiteralDiffeomorph` has exactly the previous literal equivalence and inverse. The original topological Poincare theorem is not complete.

## Exact objects

Use the same original index-two chart `Dq`, `h = handleHeight Dq`, `ell = c-h`, `upper = c+h/2`, `sigma = rho/2`, and `0 < rho < handleRadius Dq`. The incoming open is the complement of the actual original closed attaching-tube image at normal radius `sigma`, inside `FullLevel U g ell`. The outgoing open is the complement of the actual original closed belt-tube image at radius `sqrt(sigma^2+h/2)`, inside `FullLevel U g upper`.

`upperLevelToBelt` is point preserving. It uses only `handleHeight_eq_radius_sq` to change the height-equality proof from `c+h/2` to the existing `BeltLevel` presentation `c+r^2/2`. It introduces no alternate atlas or shifted level. The actual closedness theorems in literal42 supply both inherited `Opens`.

For local split coordinates `(u,v)` and original complement radius `L`, the true regions are

```
incoming: ||u||^2 = 2*h+||v||^2,
          sigma^2 < ||v||^2,
          ||u||^2+||v||^2 < L^2
outgoing: ||v||^2 = h+||u||^2,
          sigma^2+h/2 < ||u||^2,
          ||u||^2+||v||^2 < L^2.
```

The same actual local map uses

```
forward (u,v) = (sqrt(||v||^2+h/2) direction(u),
                 sqrt(||v||^2+3*h/2) direction(v))
backward (u,v) = (sqrt(||u||^2+3*h/2) direction(u),
                  sqrt(||u||^2-h/2) direction(v)).
```

The inherited `MorseChart` primitive already carries both original smooth-chart data: `Dq.contMDiffOn` on its smooth-radius ball, and `Dq.symm_contMDiffOn` on the image of that ball. `SameChartSmoothConjugation` bounds both genuine split regions inside this radius. `SplitCriticalComplementSmooth` proves nonzero directions and strictly positive square-root arguments from these exact regions, including `||u||^2-h/2 > 0` in the inverse. The new ambient local smoothness lemmas compose these actual formulas with the original chart and inverse; their only smooth map premise is the smooth ambient inclusion of the domain into the original manifold. They do not assume smoothness of the desired complement map.

## Proofs and consumers

`CanonicalLiteralOpens.lean` defines the point-preserving upper presentation, both literal inherited opens and the actual local/whole homeomorphisms on these opens. It proves the forward and backward actual local smoothness composition lemmas. All four actual branch evaluations and both physical end SET laws are retained.

`CanonicalLiteralDiffeomorph.lean` proves the actual local homeomorphism and inverse C-infinity in the canonical full-level open subsets. It also proves both literal opens inherit the actual canonical manifold structures. For the global literal map, each point belongs to the genuine exterior or local open region by the previously proved exact union identities. Exterior restrictions are the actual smooth complete flow at `+T` or `-T`, where `T = upper-ell`. Local restrictions are the actual local radial/sqrt maps. The actual branch equalities prove smoothness on each open; `contMDiffAt_subtype_iff` recovers smoothness at the original point. Finally `actualFullLevel_contMDiff_iff` and the ordinary open-subtype smooth factorization give canonical forward and inverse C-infinity. The resulting `canonicalLiteralDiffeomorph_toEquiv` is reflexive equality with the original actual literal homeomorphism's equivalence.

The only regularity premises of the original-J canonical construction are regularity of the true two endpoint levels, including the original physical bottom and top functions. There is no regular band through the critical point. The matching field is still required only on `matchingAnnulus ∩ safeSlab`; no radial field identity below the excluded ball is used.

`OriginalSelectedLiteralDiffeomorph.lean` proves `exists_original_selected_literal_tube_complement_diffeomorph` from original `M`, `h : M ≃ₕ Sphere4`, and `p : M`. It explicitly constructs `R0`, a boundary-separated `Rsep`, and `refinedOriginalRealization Rsep`. At each selected index-two stage it outputs lower/upper regularity before installing the exact `actualFullLevelSmoothChartedSpace` atlases, then outputs the genuine field, complete flow, and literal-complement diffeomorphism. Its conclusion includes both flow branch formulas, both local branch formulas, and bottom/top SET iff laws for both directions. Actual stage frames, collars and regular buffer transports are retained. No opaque realization representation or desired endpoint regularity is assumed.

## Pinned evidence

The exclusive scope contains three mathematical modules and an all-owned audit. The final ordered check compiled only these owned modules and the audit, using the existing inherited official 4.35 object banks. It rebuilt no unchanged library.

| Module | Final receipt | Lean output |
| --- | --- | --- |
| CanonicalLiteralOpens | `build/CanonicalLiteralOpens-004.json` | empty, exit 0 |
| CanonicalLiteralDiffeomorph | `build/CanonicalLiteralDiffeomorph-006.json` | empty, exit 0 |
| OriginalSelectedLiteralDiffeomorph | `build/OriginalSelectedLiteralDiffeomorph-003.json` | empty, exit 0 |
| Audit | `build/Audit-001.json` | signatures and audit, exit 0 |

The audit covers all 59 declarations owned by the three mathematical modules, including generated/private/internal declarations: 35 + 23 + 1. Every transitive axiom is among `propext`, `Classical.choice`, `Quot.sound`. The audit rejects owned axioms, unsafe declarations, partial declarations, and `implementedBy`. Both headline axiom prints report exactly the standard three.

The actual toolchain check reports Lean 4.35.0, arm64 Apple Darwin, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Final receipts record exact argv, cwd, finish time, elapsed time, before/after source SHA-256, environment SHA-256 and log SHA-256. The frozen `READY_FOR_COMMIT.json` additionally records source/tool hashes, object hashes, selected dependency source hashes and the toolchain record.

Immediate dependencies are pinned to literal42 `9ad1cf5a550361e03bece10089a7fadcda77678b` and union117 final checkpoint `b7e5a32c04210771389c28df54bc03d3ee86a1f9`. The latter builds on actual open collar20 `79e72852e1e498dbe5d5ef25e8a98a1ff13ea335`; selected original canonical endpoint production is `e2225da72c370f4e23dc57af8d4fa1f51a583d47`. Other inherited proof pins remain in the owned environment and manifest. Parent-reported source semantic acceptance of literal42 is background, not an invented integration status for this successor.

No Git/index operations, prior frozen or synced source edits, global environment changes, root normal-frame edits, other-worker edits, UI operations, or messages to external people were performed. Author compilation and audit are complete; independent semantic acceptance and Git integration are root tasks.

## Remaining mathematics

Extension over the tube boundary products and a full handle attachment remain open. So do the necessary corner, handle cancellation, Whitney/Casson/DET, proper product, and final topological Poincare arguments. This result proves an actual canonical smooth critical surgery-complement map; it does not claim the full handle attachment or original theorem.
