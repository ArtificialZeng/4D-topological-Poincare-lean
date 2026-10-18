# Kan homotopy join

Actual new proof, first official Lean 4.35.0 whole-source build `build/join-01.json`: exit 0, zero diagnostics. Three terminal axiom queries all report exactly `propext`, `Classical.choice`, `Quot.sound`.

Namespace `LashofKanHomotopyJoin`:

- `whiskerLeft (a : W ⟶ X) (H : SSet.Homotopy f g)` constructs an actual homotopy from `a ≫ f` to `a ≫ g`, without a Kan assumption.
- `nonempty_homotopy_of_common_target [KanComplex Y] (Hf : SSet.Homotopy f h) (Hg : SSet.Homotopy g h)` proves `Nonempty (SSet.Homotopy f g)` for arbitrary simplicial source `X`.
- `join Hf Hg` chooses that actual simplicial-interval homotopy.

The proof uses the existing `MappingParameters.homotopyEdge`/`edgeHomotopy` equivalence. The actual Kan instance for the internal hom comes from Mathlib's `AnodyneExtensions.PushoutProduct`. An outer 2-horn produces a genuine edge reversing the second input; an inner 2-horn produces its composite with the first. The output is a specified `SSet.Homotopy`, not just equality in a homotopy category. There is no supplied inverse, composite, or naturality assumption.

Build object: `build/objects/KanHomotopyJoin.olean`. Exact `LEAN_PATH`: `build/environment.json`. Existing flat MappingParameters output is reused; the private `build/inputs/KanSingleEdge.olean` is a recorded read-only link to its existing output. Other dependencies use the already working formal-closed-pasting environment. `INPUTS.json` records direct source/main hashes and control files. No old source was rebuilt, shared cache changed, all-owned old-library audit repeated, Git operation performed, or scheduler touched.

This is the bounded Kan-target homotopy joining tool needed to assemble the point comparison. It does not itself prove the formal-side comparison homotopy, any general spatial S2 statement, DET, or unconditional Poincaré formalization. Independent review/acceptance remains the parent's responsibility.
