# Original H3 mixed transversality relative to the protected collar

Author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`. The literal original triple-free lens is pinned at `9ff7fcab71`, and the selected whole-sphere contact at `34239ac779`.

## Exact result and geometric input

`original_mixed_on_chosen_collar` takes the same original `C`, `D'`, `H`, `W`, immersion `d`, and chosen compact collar `K` from the no-triple result. Its output for `β` contains the same `NoSelfTriplesLensRead` on that exact `K` and a mixed read against each of the two literal maps `B.d k` and `B.a j`. At each interior coincidence, their actual native tangent ranges are complementary in the common N7 tangent fibre. The interior mixed source pairs and their physical images are finite. The terminal `original_protected_mixed_transversality_holds` obtains the original triple-free lens via the integrated predecessor.

The explicit input `SelectedSphereAdmission B k j` asks for full-sphere native smoothness and ambient interiority of those two literal maps in `T.Nsmooth i 7`. The BSystem presents continuous sphere maps. Earlier disk admissions give smooth reads on disks covering the chosen arcs. The full-sphere native admissions remain to be supplied. The canonical smooth source change `cellBoundary3Sphere` transports the native sphere solver to the actual Section 10 parameter. The mixed derivative and the finite pair set are then read on the actual `Sphere2` sources.

## Interior residual and retained collar

The proof starts with the actual contact neighborhood `O` of the previous lens. It chooses open sets `P₁` and `P₂` with compact closures and
`K ⊆ P₁ ⊆ closure P₁ ⊆ P₂ ⊆ closure P₂ ⊆ O`.
It perturbs only in the preimage of `interior lens \ closure P₁`. The residual is the preimage of `lens \ P₂`, a compact subset of the permitted open source region. All of `K` and its open neighborhood `P₁` are retained with both whole-sheet incidence tests, the open embedding, and the exact marked arcs.

The compact transition band is the preimage of `(closure P₂ ∩ lens) \ P₁`. Its initial map avoids the two full selected sphere ranges by the original contact equation, since the band lies in `O` and the entire frontier lies inside `P₁`. The fixed-sphere solver preserves avoidance of the union on that compact band as one open-target control. Any final interior coincidence is therefore on the compact residual. The covered fixed Whitney arc retains its original tangent overlap and is outside the mixed transversality requirement.

## Simultaneous controls and homotopies

The proof uses `finiteFixedSheetsFiniteOpenControlsTarget_holds` for the two selected spheres. Its finite induction preserves earlier mixed transversality using the compact mixed-stability ball. At each step `genericMasterStabilityTarget_holds` supplies simultaneous rank, complementary self-pair, and no-triple controls on the whole working lens. The final finite self-pair and image statements are derived from that final map. The audited direct dependencies include both quantitative stability suppliers.

The fixed-sheet procedure and homotopy composition run in the native open ambient interior. The two compact supports in the relative composition lie in the original allowed lens interior away from `K`. The resulting relative homotopy starts at the original immersion. Its restriction to the original lens composes with the caller's `D'`-to-immersion homotopy and stays in the ambient interior while fixing the entire marked frontier. The original Whitney framing comparison and construction of an embedded Whitney disk remain separate obligations.

## Verification

Official Lean 4.35.0 passed the four proof modules and the audit under the 240-second, 8 GiB, and 8-million-heartbeat guards. The largest final run took 141.59 seconds and used 4.97 GiB peak RSS. The audit checked 17 owned declarations and 63,979 constants in their dependency closure, including exact statement and supplier reads. It passed the safety gate and found precisely `propext`, `Classical.choice`, and `Quot.sound`. See [the audit receipt](build/H3OriginalProtectedMixedAudit-002.json).

The source binding verifier passed 113 pinned input modules, five local source/object pairs, and 12,596 import resolutions. The manifest records the exact compiler, environment, Git source pins, source snapshots, official receipts, and resolved object hashes. See [VERIFICATION.json](VERIFICATION.json).
