# RECEIPT — CL-NATIVE-RESCALED-STRIP (root dispatch `9f2eb6537b170e4665082679ca178962800e1a52`, amendment `90fe2a21c4e8389e4257fedd5fcf28dea13067e7`)

Author: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Exclusive scope
`research/git_claude/native_rescaled_strip/`; ACK `3fd589065`.

## Read-only reference

The proof ports reference `stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Setup/Isolate.lean:385–550`
(`exists_rescaled`). It does NOT import that module. It imports `NativeBoundaryFlowAvoidance`, the native strip base,
and the generic, Boundaryless-free DG modules `Morse.Rearrangement.Rearrange` and `Morse.Rearrangement.DistinctValues`.
Codex or DeepSeek source is not edited.

## Runtime

- Official Lean 4.35.0 (`lean-4.35.0-darwin_aarch64`, commit `eb6cafb7290e`).
- Root's prepared `environment/build.py` (sha256 `e39968d5ae51d73a5c1db0c202c3399c3455b7f7c2de4f48cf647db4c0ec9190`).
- `environment/environment.json` (sha256 `ece3904ad4b3fced030686bffec50c2fc3d696c9c83e8b89dccf4e73cce1a149`): a
  380-entry `LEAN_PATH` starting with this scope's `objects`.
- Self-watchdog on every run: each build or gate took 4–7 s, with peak RSS < 4.0 GB.

## Source

| file | sha256 | final build |
|---|---|---|
| `source/NativeRescaledStrip.lean` | `796449ad94d18e7324349dd45e74553a875c55fcccd837b5a2e1054fdbb418d9` | `build/NativeRescaledStrip-002`: exit 0, no messages |
| `source/NativeRescaledStripEnds.lean` | `be37b41aac14f239db3fb63757238f64680a9c45dbe73a994bf12185d4553cd7` | `build/NativeRescaledStripEnds-003`: exit 0, no messages |
| `source/GateNRS.lean` | `fdea8daa6cb650c5917179180d451552e393756eae55b7d92ce1a3462c9e8265` | `build/GateNRS-001`: exit 0 |

Each `build/*.json` records the command, its timestamps, the source sha256 before and after, the log sha256, and
the olean sha256.

Objects (not committed):
- `NativeRescaledStrip.olean`: `df99ff2cb8242b74485c9107e9c85059164c10e531a7a77c1eb76be4ebe5c627`;
- `NativeRescaledStripEnds.olean`: `2a79c3b1f1c8e646518bac9b99e56bffc05167653bf5794d952f18887c869a0a`.

## Honest attempt history

- `NativeRescaledStrip-001`: exit 0. This was the first version, with a T2Space unused-section-variable lint
  warning. Its conclusion order differed and it took the input `hσmaps`.
- `NativeRescaledStrip-002`: exit 0, clean. This is the final core. Its conclusion is in the packet's order, and
  `hσmaps` is derived.
- `NativeRescaledStripEnds-001`: exit 1. Error: unsolved goals in `tangentToEnds_of_V_eq_on_ends`. After
  `simp only [toNativeField, hends z hz]`, the two sides printed identically but were not reducibly syntactically
  equal. A scratch test of six variants (not committed) found that `unfold toNativeField; rw [hends z hz]` closes
  the goal.
- `NativeRescaledStripEnds-002`: exit 0, with an unused-`IsManifold` lint warning on that lemma.
- `NativeRescaledStripEnds-003`: exit 0, clean. This is the final CP1.
- `GateNRS-001`: exit 0.

## Gate (`build/GateNRS-001.log`)

- The gate is strict and ALL-owned over `NativeRescaledStrip` and `NativeRescaledStripEnds`.
- It throws on:
  - a non-std3 axiom dependency;
  - an owned axiom;
  - an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeRescaledStrip 4`, `MODULE NativeRescaledStripEnds 5`, `COUNT 9`, `STD3 #[propext,
  Classical.choice, Quot.sound]`.
- `#check @` prints the exact types, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]`, for each of:
  - `exists_native_rescaled_strip`;
  - `exists_native_rescaled_strip_ends`;
  - `rescaled_V_eq_on_ends`;
  - `tangentToEnds_of_V_eq_on_ends`.
- A final packet-literal `example` restates the exact inputs and output and is closed by the kernel theorem:
  - inputs: the numeric `hRn`/`hrmn` and the raw `hconst`;
  - output, in the packet's order: `χ`/`k`/`r₀`/`R'` equal, `R = Rn`, `rm = rmn`, and `∃ φ, Continuous φ ∧ bounds ∧
    D₂.V = φ • D.V`;
  - appended: `ContMDiff φ` and the amendment's `∀ x, φ x = (1 + μ x * (deriv σ (g x) - 1))⁻¹`.
- Neither source contains `sorry` or `admit`, and there is no new axiom.
