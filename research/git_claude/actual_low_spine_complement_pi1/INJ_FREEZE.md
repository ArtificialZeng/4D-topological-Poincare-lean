# Injectivity leaf freeze — CL-ACTUAL-LOW-SPINE-COMPLEMENT-PI1 (continuation, CL-TWO-LIFT-SEMANTIC-CHECK part 2)

- File: `source/CollarInjTarget.lean`, sha256 `91d4893af8802e819b931ac69ae773ed4c926a5ab8b683229d0afc751cabfb0a`.
- Built by `environment/build.py` into `build/CollarInjTarget-001.json`: exit 0, zero warnings, std3.
  - olean `ffba31bfa15abc35ab6f0b473ebd573990e8e9c8185433978902cf6543efdfbb`;
  - environment `4fa1179c…`, unchanged.
- Committed BEFORE any proof of these leaves. The probe of the same text is run `040-InjTargetProbe`.
- Imports:
  - own `CollarSurjectivity`: `CollarFree`, `collarFreeSpine`, `FlatPiece`, `CollarInjObligation`;
  - claude `160623043` `MeridianDisk`: `lemma41_meridian_filling`, consumed, not re-proved;
  - stable435 `FinitePushOffFibers`: `jointPush`, `sourceCenter`.
- Import-closure check: the closure of `MeridianDisk`, `FinitePushOffFibers`, the seam/normal/interior chart modules
  and the DG square/sphere-filling modules resolves to byte-identical oleans under this environment and under
  claude's committed CP2 environment `40494ded…`. That is 6937 modules, 1234 of them outside Mathlib/core, with 0
  byte differences. `MeridianDisk.olean` equals its `160623043` receipt, `167774e8…`.

## Frozen objects (namespace `Poincare4D.ActualLowSpinePi1Proof`)

| name | statement |
|---|---|
| `LoopDead C j V` | any two paths of `↥Cᶜ` with values in `V` and the same ends have homotopic images under `j` |
| `gridPushoffTarget` | (A) the conditions below give: `α ≃ β` in `B` implies `j∘α ≃ j∘β` in `Z`, for `α, β : Path x y` in `↥Cᶜ` |
| `normalCirclePoint r` | `u ↦ r • u` in the actual normal disk |
| `sourceMeridianNullTarget` | (B) every `jointPush` normal circle at a non-centre point of a depth-1 source disk is `Nullhomotopic` in `T₃ − C₁₋₂`, for every radius `0 < r ≤ normalRadius` |
| `collarFreeInclusion T` | the identity on quotient points, `(CollarFree − spine) → T₃ − C₁₋₂` |
| `collarFreeGoodBasisTarget` | (E) inside every open neighbourhood, every collar-free spine point has a `FlatPiece` whose range is `LoopDead` for `collarFreeInclusion` |
| `collarInjTarget` | `∀ T, NoTerminalVertices T → CollarInjObligation T`: exactly the remaining milestone-2 obligation |

Conditions of (A): `IsClosed C`; at every point of `C`, an open `LoopDead` neighbourhood; at every point of `C`,
flat pieces inside every open neighbourhood.

No transversality, intersection-count, framing or homotopy premise is frozen. Meridian nullity alone is not claimed
to give injectivity: (A) is the pasting argument, (E) is the local loop death, and (B) is the only use of CP2.
