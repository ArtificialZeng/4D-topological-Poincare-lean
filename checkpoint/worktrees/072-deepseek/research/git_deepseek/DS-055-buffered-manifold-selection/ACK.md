# DS-055 ACK

Task: `coord/dispatch/deepseek-buffered-manifold-selection/` (integration `cd0ff9f4`), exclusive write
scope `research/git_deepseek/DS-055-buffered-manifold-selection/`.  Owner: existing DeepSeek /
`agent/deepseek`.

Obligation: the single primary theorem `exists_buffered_manifold_cell_selection` — from an actual
chart `c : OpenPartialHomeomorph Euclidean4 M`, an original closed `D ⊆ VM` with `VM` open, and a
compact buffer `C ⊆ U ⊆ B ⊆ c.source`, produce one actual finite combinatorial four-manifold `R` with
subcomplexes `L ⊆ S ⊆ R`, the original-cell cover, every selected cell inside `c.source ∩ B` and
non-boundary with cardinality in `1..5`, the `L`-cells mapping into `VM`, every new selected cell's
chart image disjoint from the original `D`, and the actual finite relative order monotone in
cardinality.  Cardinality bound stays `5`.

Reused, not re-proved: `exists_ambient_protected_cell_selection` (the protected selection),
`exists_relative_face_order` (the actual order), `cell_subset_stars`, and the two Mathlib relative
preimage facts `ContinuousOn.isOpen_inter_preimage` /
`ContinuousOn.preimage_isClosed_of_isClosed`.  The closed-set trap is handled by taking
`D_E := B ∩ c ⁻¹' D`, closed in the whole `Euclidean4` because `B` is compact/closed and `c` is
continuous on the buffer; no claim is made that `c.source ∩ c⁻¹'D` alone is closed.

Out of scope: no new selection, order, chart, comparison or recognition theorem; no S2/Poincaré claim;
no new worker, reinstall, restart, permission change or push.
