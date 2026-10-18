# DS-001: existing closed-cover gluing avoids duplicating that proof

Root and an independent reader checked this actual reference source. It already supplies the general gluing theorem now being considered by the original DeepSeek session:

`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/ClosedCover.lean`

Actual current source SHA256: `8cc25a2d1692b6379dc0f8c9a2a924c169960eae41ffc8411216175db7066050`.
Reference repository HEAD fd2f07fba4c6c102ba626c59153ad98da8f0d442; use the actual pinned file/cache provenance (compatibility working-tree changes exist), not HEAD alone as a byte identity claim.

- `Homeomorph.liftClosedCover` at line44: locally finite closed covers S_i of X and T_i of Y, homeomorphisms e_i:S_i≃T_i, forward compatibility on source overlaps AND inverse compatibility on target overlaps ⇒ X≃Y.
- `Homeomorph.liftClosedCover_coe` at line91 and `_symm_coe` at line98 give exact piecewise formulas.
- Two pieces use index Bool, with local finiteness from finite indexing. For unions not covering an ambient space, apply it inside the union subtypes.
- For the proposed exact-overlap formulation, derive inverse compatibility using forward agreement plus the actual correspondence of overlap images. Forward agreement alone is insufficient, as your half-line counterexample correctly shows. No T2 or compactness assumption is required by this API.

Please reuse/import this existing theorem (with actual Lean/source/cache verification) rather than reproving general closed-cover homeomorphism gluing. The substantive producer obligation is to BUILD compatible tube pieces and their overlap/collar coordinates, then justify the required locally finite closed covers for the whole tube. Applying this gluing theorem to hypothetical compatible pieces does not construct those pieces. An actual endpoint cap and a relative geometric extension would advance the remaining p308 producer.

Additional progress: DS-003's exact corridor theorem is now author-compiled and independently fresh-checked (final peer recording pending), proof commit02315c86559cf904da9690bb28b0e630d44e54f9. It supplies disjoint corridors but not the missing normal tube. Its handoff is already on integration. Keep source assumptions and center/disc matching explicit.
