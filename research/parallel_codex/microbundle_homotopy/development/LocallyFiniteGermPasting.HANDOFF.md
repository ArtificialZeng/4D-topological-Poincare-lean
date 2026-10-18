# Locally finite germ pasting — stable author result

Body freeze SHA256: `688580d3d30118e5c3e3da06bebd87a857eeac651a623f00691f5dfe4e587bfa`.

`PunctureSmoothing.MicrobundleHomotopy.exists_common_section_neighborhood` constructs the common ambient-open domain around the entire section. No covering hypothesis is required for this first theorem. It removes the union of the closed sets `π⁻¹(C i) \ V i` and `π⁻¹(C i ∩ C j) \ W i j`. Both families are locally finite; the second uses the finite Cartesian product of the locally relevant index set.

`exists_continuous_section_germ_pasting` additionally uses `⋃ i, C i = univ` and representatives continuous only on `π⁻¹(C i) ∩ V i`. Its output contains all single-domain and pairwise-overlap domain inclusions and a genuine `F : C(U,Y)` exactly equal to every applicable representative. This gives the full equalities needed to inherit projection, section and fibrewise injectivity when the actual germ-map structure is supplied by the root consumer. The theorem does not assume a global domain or final continuous map. It does not yet prove the microbundle homotopy theorem itself.

The section need only satisfy `π(s b)=b`; no continuity of the section is required for this topological core. No Hausdorff, paracompact, countable or compact hypothesis is used.

Official Lean 4.35 development whole-source compile: exit 0, zero diagnostic bytes. Source available at shared `objects/LocallyFiniteGermPasting.olean`.

A second fresh own object was compiled with the shared objects prefix removed. Evidence `development/germ-pasting-evidence/verification.json` is `pass=true`; all five defining-module constants (two public, one private, two generated simp proofs) have only `propext`, `Classical.choice`, `Quot.sound`. Both public theorems also have explicit `#print axioms` records. Exact source/config/toolchain hashes are unchanged. Existing Mathlib/toolchain objects were reused read-only; this is not a whole-library rebuild. No canonical/reference or teammate source was modified.
