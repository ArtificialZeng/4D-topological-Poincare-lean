# Selected original sheet incidences on the pasted H3 collar

Status on 2026-11-19. Author compiled and source binding verified. The proof uses the actual original upper edge and four-patch supplier integrated at `2331bce9eb`.

## Exact result

`Poincare4D.H3.OriginalNativeLens.original_h3_pasted_collar_selected_sheet_reads` takes the fixed original `BPairCertificate`, fixed `CornerPair`, its original `OriginalTubes`, and the actual `FourPatchCollar Q Tubes H`. It retains the caller's `χ`, `D`, `F`, and already chosen interiorized `F'` through the exact `ChosenOriginalLensFilling` and the original frontier-fixing hypothesis. It constructs an open subset of the existing embedded collar containing the whole original lens frontier. On that open set the very same map `H` is an embedding, smooth, has injective manifold derivative, and maps into the native ambient interior. Its values there satisfy both exact incidences.

- The value belongs to the whole selected descending sphere `range (B.d k)` exactly on the horizontal axis.
- The value belongs to the whole selected ascending sphere `range (B.a j)` exactly on the parabola `y = x * (1-x)`.

On the closed lens inside that open subset, contact with the union of the two whole selected spheres is equivalent to membership in the true frontier. The map agrees with the same `F'` on the complete frontier, including both vertices.

## Geometric proof

The original corner chart restricted to its real square gives the exact two axes of the descending sphere and ascending disk. The polynomial corner homeomorphism identifies the two axes with the physical lens diameter and upper parabola. The pure shoulder estimates use the actual seam time, positive inward scaling, and signed height. For either side and either corner, a time less than `4η` in that corner with strip half-width at most `η/8` gives an entire off-axis collar shoulder inside the certified corner polydisk of radius at least `8η`. The native seam coordinate identity transports the corner incidence there. In the central window, the actual jet reads identify the selected sheet of each tube, and the existing separated room excludes the opposite sheet family. The strict source height separation prevents the opposite axis from entering either central strip. These pieces give the two-sided incidence on the whole pasted domain with the original ascending disk.

The final open buffer restricts that domain and its supplied embedded neighborhood by the inverse image of the complement of the compact ascending sphere image outside the original open puncture disk. Every point of the complete original frontier is retained. The ascending arc and the two vertices lie in the disk, and the interior of the descending arc avoids the entire ascending family. In that open complement the ascending disk read is equivalent to the full original selected sphere read. `original_corner_pair_with_upper_disk` derives the required untrimmed ascending coordinate-radius condition directly from the actual original corner constructor. The final frontier comparison invokes the existing same-filling proof.

The hypotheses still include the native corner admissions and the actual four-patch supplier, which are supplied upstream with the relevant disk admissions. Selected-sheet contact is proved on the restricted collar. Separate work is needed for all unselected sheets, generic intersections of the entire interior disk, the prescribed frame and its obstruction, and a genuinely embedded Whitney disk.

## Build and audit

Lean 4.35.0, 240 seconds, 8 GiB peak RSS and 8,000,000 heartbeats per module. All final outputs have zero warnings.

| Final receipt | Elapsed | Peak RSS |
|---|---:|---:|
| `build/H3PastedContactGeometry-001.json` | 14.78 s | 4.70 GiB |
| `build/H3PastedSelectedSheetReads-001.json` | 17.10 s | 4.72 GiB |
| `build/H3PastedSelectedSheetAudit-001.json` | 19.65 s | 4.97 GiB |

The audit validated the exact terminal type with the two range formulas expanded, checked suppliers and direct uses, and traversed 21 owned declarations and 62,168 dependencies. The only kernel axioms were `propext`, `Classical.choice`, and `Quot.sound`. No owned unsafe or partial replacement, admission or added axiom was accepted. The listed Lean Init runtime-only overrides are outside the kernel closure. `VERIFICATION.json` binds the three final builds and twelve upstream suppliers to recorded sources, compiler imports, object hashes, and receipts.
