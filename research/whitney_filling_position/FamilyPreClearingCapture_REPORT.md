# Finite-family preclearing capture

`FamilyPreClearingCapture.lean` is frozen, with 2 primary public declarations: `PreClearingBandData` and `exists_family_preclearing_capture`.

The raw structure has exactly 18 fields, each an original per-surface input to `exists_preclearing_boundary_capture`: closedness of the image map, the actual source partial diffeomorphism, smooth moving/stationary transverse directions, independence along both full arcs, the two actual corner sign conditions, the whole stationary parameter formula, shared-curve germ, complete boundary fiber description, and open diameter avoidance. It contains no capture or cleaned-interior field. The shared global smooth boundary map and the common filling's prescribed boundary germ are passed separately to the theorem.

For a finite family on a common charted source/model (including an empty family), the proof calls the actual old boundary-band theorem for every member. It selects the resulting compact cores and takes their finite union. The output is a compact `K₀ ⊆ openHalfDisk` and the full parameter statement `∀ i z, z ∈ openHalfDisk → ∀ u, d z = f i u → z ∈ K₀`. No continuity of `d`, boundary injectivity, preselected core, general-position output, or prior capture is assumed at this stage.

The range of this contract is precise: each member is required to satisfy the original full boundary-band contract with the same moving boundary map. It is not a theorem about unrelated external surfaces without such boundary data. Separate later stability and ordinary-position consumers perturb this common filling.

## Verification

Official Lean 4.35.0 fresh own-source compilation: zero diagnostics. Both primary declarations plus the generated constructor and all 18 field projections were queried (21 total); all axioms belong to `{propext, Classical.choice, Quot.sound}`. The independently checked preclearing cached prerequisites are explicitly recorded and reused. This is author verification, not independent source review or a recursive dependency rebuild.

- Frozen SHA: `922c586396bf903dd67adfd868593c403d8d7cbdebe18a93736c80d1670e0230`.
- `family-preclearing-capture-evidence/verification.json`: PASS; 23 explicit source/object/config hashes unchanged.
- `FamilyPreClearingCapture-source-freeze.json`: final source/public inventory.

All ten previously frozen filling sources and all canonical/reference files are unchanged. Independent review has been requested from supported_avoidance.
