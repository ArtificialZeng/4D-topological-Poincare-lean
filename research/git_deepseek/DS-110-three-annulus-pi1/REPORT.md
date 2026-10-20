# DS110 actual three-dimensional annular normal shell and its circle-product pi1

DeepSeek authored one mathematical module, `ThreeAnnulusPi1.lean`, and one all-owned
`Audit.lean`, compiled with official Lean 4.35.0 against the DS109 object bank and the
inherited DS109 environment. No dependency, reference module, toolchain, package, or
other worker's source was rebuilt or edited. `ThreeAnnulusPi1-002` and `Audit-001` both
exit 0 with stable source hashes; the final mathematical log is empty. The Audit covers
all 13 declarations owned by `ThreeAnnulusPi1`, including private and compiler-generated
declarations; every owned dependency set is contained in the standard three
`propext`, `Classical.choice`, `Quot.sound`, with no owned declaration that is unsafe,
partial, or `implementedBy`.

The actual model objects are literal and reuse DS109's ambient space and outer ball:
- `E3 := EuclideanSpace ℝ (Fin 3)` (from DS109);
- `B r := {x : E3 // ‖x‖ < r}` (from DS109);
- `A s r := {x : E3 // s < ‖x‖ ∧ ‖x‖ < r}`, with inputs `0 ≤ s` and `s < r`
  (hence `0 < r`), and arbitrary positive inner radius `s`;
- `inc s r : C(A s r, B r)` is literally `x ↦ ⟨x.1, x.2.2⟩`;
- `tubeInclusion s r : C(A s r × Circle, B r × Circle)` is literally
  `x ↦ (inc s r x.1, x.2)`, keeping the actual `Circle` factor and the actual radii
  without any implicit shrink.

`simplyConnectedSpace_A` proves `SimplyConnectedSpace (A s r)` for every `0 ≤ s < r`.
The proof scales by the positive factor `r⁻¹` to the literal annulus
`{y : E3 // s / r < ‖y‖ ∧ ‖y‖ < 1}`, with the set equality proved in both directions
using the exact inequalities and `r > 0`. The scaled result is the already compiled
reference `DifferentialGeometry.Topology.simplyConnectedSpace_annulus` at inner radius
`s / r`; the smul transport is `isSimplyConnected_smul_set₀_iff`. No subset inference
from the punctured ball, no relabelling of the DS109 model, and no desired simple
connectivity is assumed.

`tubeInclusion_fundamentalGroup_map_bijective` proves, at every actual basepoint
`x : A s r × Circle`, `Function.Bijective (FundamentalGroup.map (tubeInclusion s r) x)`.
The two product projection equivalences `eB` and `eP` are exactly
`fundamentalGroupProdRightEquivOfSimplyConnected`; their underlying monoid homs are the
literal `FundamentalGroup.map ContinuousMap.snd`. The comparison rewrites these with the
DS109 `fundamentalGroup_map_comp`, makes the dependent basepoint explicit by `change`,
and closes `snd.comp tubeInclusion = snd` by `rfl`. The pointwise statement is extracted
by `DFunLike.congr_fun`, and bijectivity follows from injectivity of `eP` and `eB` via
`eP.symm`. No desired bijection, nullhomotopy, group equivalence, or
`SimplyConnectedSpace (A s r)` is a hypothesis.

At inner radius zero, `A_zero_eq_PB` and `inc_zero` record literal agreement with the
DS109 punctured ball and inclusion. The positive-inner case is the mandatory new model.

Guided environment details: `build.py` is the byte-identical DS109 template; its
`LEAN_PATH` is the fresh DS110 `objects` prefix followed by the unchanged DS109
`LEAN_PATH`. `PuncturedThreeBallPi1` is imported, and the direct reference imports
`OpenAnnulus`, `Sphere`, and `Product` are present. The earlier exact fixes persist:
`Continuous.prodMk`, `open scoped Pointwise`, and
`set_option backward.isDefEq.respectTransparency false`; the dependent product proof uses
`DFunLike.congr_fun` rather than a broad simp. One prior success receipt
(`ThreeAnnulusPi1-001`, exit 0) is retained with its two style-linter warnings; the final
`-002` source disables that style linter and has a zero-byte log. No failed mathematical
attempt occurred. Previous objects and receipts are unchanged.

Scope limits: this module supplies only the local annulus `A s r`, its literal inclusion
into DS109's `B r`, the literal circle-product inclusion, the simple-connectivity theorem,
and the literal induced-map bijectivity. The root owns the actual full-tube and complement
coordinates, the `canonical59`/`closedseam85` closed-tube removal, the open-exterior
homeomorphism and projection square, the open-cover VanKampen replacement, the upper
`D² × S²` reattachment, and all global assembly. This module does not assert
`SC(W) ⇒ SC(level)`, global DET, a Poincare theorem, or any acceptance; it makes no
claim about the root consumer. Status: AUTHOR_COMPILED; independent formal semantic
milestone acceptance remains separate.
