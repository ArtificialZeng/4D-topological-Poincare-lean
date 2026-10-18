# Same-family whole auxiliary-disk clearing

`ActualArcDiskClearing.lean` contains seven public declarations. Its highest terminal is `Poincare4D.CoreReembedding.ActualArcDiskClearing.exists_actual_clean_disk_move`.

This actually invokes the frozen whole-arc construction and the actual linear starting-source reparametrization. Before selecting the finger radius, it uses closedness of the auxiliary map and its entire fibers on the central arc to exclude every remote auxiliary sheet. It then uses closedness of the original proper immersion to exclude every remote original sheet. The resulting actual ambient chart remains subordinate to both exclusions. All-time trace containment is then derived from openness, compactness of the axis and the explicit small overshoot of the straight-arc finger model.

The same constructed whole-source family `G` satisfies joint smoothness, immersion and properness at every time, the original initial map, compact source support, exact original-plus-two-new-pair final fibers, and the entire auxiliary-source intersection equivalence

`G 1 x = δ p ↔ x ∉ a.source ∧ f x = δ p`.

Here `a` is the larger moving endpoint chart. The smaller gluing chart is separate. Thus every original intersection contributed by that moving patch is deleted, and every other source point retains exactly its original intersections with the whole auxiliary map. This statement includes all auxiliary-source representatives, not only a selected parametrized arc or disk family.

## Explicit geometric scope

The auxiliary source data are an actual `OpenPartialHomeomorph P {z : ℂ // z.re ≤ 1}`, the literal local source formula `δ p = β (d p).val`, and complete marked fibers of `δ` on the central arc. These are genuine source coordinates, not a desired ambient clean-neighborhood or desired final-clearing field. Their existence and the correct side of the actual disk boundary remain a separate geometric obligation. In particular, the previously proved boundary-curve normalization alone has not been claimed to imply the side inequality. The ambient space here remains Euclidean four-space.

The original source assumptions are the actual two disjoint original charts, a proper smooth immersion, unique endpoint fibers and a clean open central arc. There is no assumed whole-neighborhood original preimage control, assumed whole auxiliary-image containment, assumed compact support, or assumed output homotopy.

The proof returns one `G` with all conclusions. A normal-data consumer should apply the frozen `CassonNormalPreservation.final_normal_data` to this same witness, rather than selecting another family using a separate existence theorem.

## Bounded verification

`evidence-actual-disk-clearing/verification.json` records a fresh whole-source object with zero diagnostics, three selected terminal axiom queries containing only `propext`, `Classical.choice`, and `Quot.sound`, and unchanged hashes for all tracked frozen dependencies. `source-freeze-actual-disk-clearing.json` gives the exact source hash. This intentionally follows the bounded research check requested by the root task; it is not an all-public or recursive-header audit.

This does not assert arbitrary auxiliary-disk source normalization, arbitrary-manifold realization, general Freedman Lemma 3.1, a framing assertion, or the original Poincaré theorem.
