# Original H3 whole lens without triple preimages

Author base `d13fbfca8356eb81f4a8ae184aed2ac65568fcd3`. The protected finite-self packet is pinned at `207ae39105`. The native triple producer and its target are pinned at `2517fc7173c830a3c4e31dae44754f9ac21b6c9d`.

## Same original lens and compact collar

`original_protected_no_self_triples_holds` uses the integrated protected finite-self theorem and passes its exact `K` and finite-self map `β` into `original_no_self_triples_on_chosen_collar`. That second entry point also accepts a caller's existing witnesses. The original `C`, `D'`, `H`, `W`, `d`, and `V` remain parameters, with the target charted space and manifold supplied by `T.Nsmooth i 7`.

The working source is the real-linear complex read of the literal closed polynomial lens. The permitted open set is the preimage of the lens interior minus the preimage of `K`. Every source in `S \ U` maps in source coordinates into `K`, since the frontier lies inside `interior K`. The literal agreement with `H` and the original embedded collar then give injectivity of `β` on `S \ U`. This is the protected-injectivity input to the triple solver.

`finite_triple_exclusion_after_interior_replacement` works inside the open native ambient interior of the actual N7 atlas. Inclusion is a local diffeomorphism with invertible derivative, so rank and complementary tangent ranges pass back to N7. The equality tests on actual pairs and triples agree under the injective inclusion. The pinned producer provides the finite ordered self-pairs, their free swap involution, finite physical double-point images, and the empty ordered triple set. The terminal theorem expresses the last result also on three parameters of the original `Lens` subtype. If all three images agree, at least two of those original source parameters coincide. Rank two holds on the whole closed lens, including its interior, in both the complex and real plane models.

## Relative support, frontier, and contact

The first finite-self homotopy lifts to the open ambient interior using its actual interior-point proof at every parameter. The triple replacement and that first homotopy compose there via `relativeReplacement_trans`. Its support is the union of their two compact supports, contained in the same permitted open source set. The final map agrees with the original immersion as a germ outside that union. The resulting homotopy stays in the ambient interior and fixes the complement of the permitted source region for all times. Restricting to the original lens and concatenating with the caller's original immersion homotopy gives the ambient-interior homotopy from the same `D'`, fixed on the entire marked frontier.

With `J` the composed support, the actual open neighborhood `V ∩ planeCoordinates.symm ⁻¹' Jᶜ` contains the entire chosen compact collar. The final map agrees with the pasted map `H` on this open set and restricts to a continuous embedding there. Both original whole-sphere incidence tests hold on that set, and the union contact on its closed-lens part is exactly frontier membership. The lower and upper arcs retain the original sheet and parameter reads, including reversal on the upper arc. The final map is a closed embedding on the compact `K`.

## Supplier checks

Protected injectivity permits at most one protected source in an actual distinct triple. `exists_two_movable_order` therefore orders two genuinely movable parameters first. The pinned triple packet constructs two disjoint compactly supported bumps and a common native chart containing the three endpoint projections. The finite master ball supplies the rank, interior, and self-transversality controls. The fixed-patch step and final residual/separation argument remove triples on the whole closed source. The audit checks these direct uses as well as the literal raw target of the triple theorem.

Mixed intersections with the selected sheets away from the protected collar, the prescribed framing obstruction, and an embedded Whitney disk remain separate obligations.

## Verification

All five local modules compiled with official Lean 4.35.0 under 240 s, 8 GiB and 8M heartbeats. The full audit took 24.3 s and peaked at 5,328,486,400 bytes. It checked 37 owned declarations and 63,840 reachable constants including recursor rules. The only kernel axioms were `propext`, `Classical.choice` and `Quot.sound`. The inherited Init runtime implementations are outside the checked kernel closure.

The source binding matched 100 pinned input modules and the five local builds to their sources, receipts and resolved objects. It checked 12,592 import resolutions. [Verification manifest](VERIFICATION.json) · [Exact types and audit log](build/H3OriginalProtectedNoSelfTriplesAudit-001.log) · [Audit receipt](build/H3OriginalProtectedNoSelfTriplesAudit-001.json)
