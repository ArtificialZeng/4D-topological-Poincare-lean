# RECEIPT — CL-NATIVE-TRANSVERSE-FIELD (root dispatch `391ad82fc341df3e73878ce7e476ecc9dad3e39c`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_transverse_field/`; ACK `2d24a41ef`.

## Read-only sources

- **Reference.** `stable435/.../Morse/Cancellation/Setup/CancelTransverse.lean:18–168` (curve helpers and
  `contMDiffAt_velocity`) and `293–737` (`openChartTube`, `w`, `ζ`, `lev`, `levelDeformation`, `transverseField`,
  and their smoothness, differential and zero identities). These are ported, NOT imported. The reference
  `IndexZeroCancellingPair` is not used.
- **Codex's interior theorem**, called and not reproved: `NormalChartInterior.morseNormalChart_ball_interior`,
  module `NativeNormalChartInterior`, committed in Codex `ed0c88d92`.
  - source sha256 `5e646faf3c47e5accc5636e0ca5a8ab419720e1a6cb870009c95e4c9014d57fb`;
  - olean sha256 `450da59491007c6777db53cafa9565c4c9b20f7164665987bec346f93057e0fb`.
- **Other native APIs**, consumed and not edited:
  - `F.π`, `F.contMDiff_π`, `F.continuous_π`, `F.f_π`, `F.π_flow`, `F.π_eq_self_of_level`
    (`NativeRegularFlowDomain`);
  - `F.f_flow_eq_sub_of_levels` (`NativeGradientRegularTransport`);
  - `F.flow_interior_iff`, `F.smooth`, `F.integral`, `F.continuous_flow_curve`, `F.add`, `F.flow_zero`;
  - the generic `MorseNormalChart` fields `hχ`, `hχsymm`, `hnorm`, `hsrc`, `symm_image_eq`;
  - `ModelField`: `posPartL`, `negPartL`, `recombineL`, `negPart_recombine`, `posPart_recombine`;
  - `recombine_decompose`, `isOpen_morseNorm_lt`, `mem_ball_of_morseNorm_lt`;
  - `DifferentialGeometry.Topology.Morse.tangentTrivializationAt_apply` (generic `RegularLevel.VectorField`).
- **Exact target.** `source/NativeTransverseFieldTarget.lean`, sha256
  `3497435cfcb4215261ca669944ec158d5dafc68f466e6478a4a7292ad4bebe40`. It is byte-identical (`cmp`) to the packet's
  `ExactTarget.lean.txt` at integration `391ad82fc`. Root's build `build/NativeTransverseFieldTarget-001` is exit 0.

## Runtime

- Official Lean 4.35.0.
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `70806f0d6f8bdf3f0188297a86db9dfe4473fa2f8c909d16903fcdbfa2f64841`), with 626
  `LEAN_PATH` entries.
- Self-watchdog: velocity module 7 s, main module 56–65 s, gate 10 s, peak RSS < 4.2 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeTransverseVelocity.lean` | `c3ac47d6bd55588e5a64126c2cd513e995d2a28505226a298003ef3acd7c1526` | `build/NativeTransverseVelocity-002`: exit 0, no messages |
| `source/NativeTransverseField.lean` | `60d7da42c4ef6856e04f5c7ad390d5d532472d8052353882943fe114020ee157` | `build/NativeTransverseField-003`: exit 0, no messages |
| `source/GateNTF.lean` | `01c76e2d648fabbbaf82c89d04dad53dee3ea6f7187bb5a31af983667b6898f2` | `build/GateNTF-001`: exit 0 (first run) |

Objects (not committed):
- `NativeTransverseVelocity.olean`: `963bc1202894a108c8a7048af5c65583b19cfcdb2d21117d8f9028498d3efcb6`;
- `NativeTransverseField.olean`: `41092a69eed385dc83505e5a859dd2d895d18cec10c910b3b91638ceff22582c`.

## Honest attempt history (all receipts kept)

- `NativeTransverseVelocity-001`: exit 1. `IsMIntegralCurve` and `ModelWithCorners.IsInteriorPoint` were unknown,
  because Mathlib imports were missing. `tangentSpaceModelContinuousLinearEquiv_apply` was unqualified; it needs
  `DifferentialGeometry.`.
- `NativeTransverseVelocity-002`: exit 0, clean, after adding `Mathlib.Geometry.Manifold.IntegralCurve.Basic` and
  `Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary` and qualifying the name.
- `NativeTransverseField-001`: exit 1. The single error was "typeclass instance problem is stuck" in `G_mem_tube`, from
  `change … ∈ _` with an undetermined set. There were also unused-variable lints.
- `NativeTransverseField-002`: exit 0, after writing the set explicitly. Unused-binder lints remained in
  `contMDiffOn_Z`.
- `NativeTransverseField-003`: exit 0, clean. This is the final source.
- `GateNTF-001`: exit 0.

## Gate (`build/GateNTF-001.log`)

- The gate is strict. It throws on:
  - a non-std3 axiom;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeTransverseField 41`, `MODULE NativeTransverseVelocity 8`, `MODULE
  NativeTransverseFieldTarget 14` (spec, safety only), `COUNT 63`, `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `nativeTransverseFieldTarget_holds`,
  `contMDiffAt_velocity_of_isInteriorPoint`, `contMDiffOn_Z` and `ζ_flow`.
- `nativeTransverseFieldTarget_holds` has LITERALLY the type `NativeTransverseFieldTargets.nativeTransverseFieldTarget`.
- An independent `example` re-proves the target for arbitrary `P`/`U`/`g`/`a`/`b`, with exactly the target's own
  instance arguments. No `T2Space` is needed anywhere in the proof.
- Neither own source contains `sorry`, `admit` or `axiom`.
