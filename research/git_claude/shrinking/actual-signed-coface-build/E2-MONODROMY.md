# E2 window monodromy — exact mapping class (numerical, reproducible; NOT a Lean proof)

Purpose: decide the E2 mapping-class equation before the Lean window construction. A failure would mean the target
statement (framing, chirality or parent marking) is false.

## Setting

- **Model surface.** `F_model = refPants ∪ band`. The band is `S¹_φ × [-1,1]`.
  - `x = -1` is glued to hole I by `φ ↦ 1 + (1/32)e^{iεφ}`.
  - `x = +1` is glued to hole III by `φ ↦ -1 + (1/32)e^{-iεφ}`.
  - Here `ε = ε_S ε_N`, `ε_S = epsS s`, and `ε_N = -1` iff `rN`. These are exactly the `PantsMap` hole markings.
- **Window face traces.** These are the traces of the four planar window faces:
  - `D_A`: `Im q = 0` outside hook A;
  - `D_B`: `Re q = 0` outside hook B;
  - `C_∩'`: `Im q = 0` inside hook A;
  - `C_∪'`: `Re q = 0` inside hook B.
- **Floor traces** (`θ = 2π - 1/4`) are mapped by the actual `levelNormal`.
- **Ceiling traces** (`θ = 1/4`) are mapped by the actual `levelNormal`, including `innerRot` and both `holeTwist`
  angles `ω_I` and `ω_III`.
- **Tube rims** use the zero-framed coface `z = ±2e^{2iu}` (`signedTubeParam₀`, `rL = true`).
- **Checks.** All hole junctions close up exactly, in all four `(ε_S, ε_N)` cases.
- **Computation.** The π₁ words are computed with a generic cut system and base point `b₀` on `∂F_model`. Scripts and
  output are in `e2-monodromy/`; `run_check_output.txt` is produced by `run_check.py`.

## Result (all four sign cases)

**The window monodromy Y.** Y sends the ceiling traces to the floor traces, so `Y = T_ref⁻¹` in
`Ψ₁ T_ref⁻¹ N̂_ceil = N̂_floor`.

- Y fixes the boundary word exactly. So it is a mapping class rel `∂`, and the parent boundary-twist count is `k = 0`.
- Y equals EXACTLY one Dehn twist, along the curve `C` = (floor `C_∩'` trace) + `ε_N` extra band turn. The check is
  exact equality of the based words of both `D_A` and `D_B` arcs, plus conjugacy for both closed traces.
- The twist is right-handed for `ε_S = 1` and left-handed for `ε_S = -1`, in the model orientation.

| `(ε_S, ε_N)` | Y on generators | twist curve | handedness |
|---|---|---|---|
| (1, 1) | `a↦ab, b↦b` | `c₁ + 1 turn` | right |
| (1, −1) | `a↦ba, b↦b` | `c₁ − 1 turn` | right |
| (−1, 1) | `a↦ABa, b↦bba` | `c₁ + 1 turn` | left |
| (−1, −1) | `a↦B, b↦bab` | `c₁ − 1 turn` | left |

## Source side: chirality and the forced gauge bit (hand computation from library definitions)

- **The twist.** The library time-2π map τ acts on the local Hopf annulus by `(σ,a) ↦ (σ, a + 2π·epsilon(s)·w(σ))`.
  This uses `physicalAction` and `angleMap`.
- **The orientation.** The pants map is orientation-preserving at the outer circle, where it is the base scaling. So
  its orientation is the outside base orientation `O_base`.
- **Fixing `O_base`.** The port gluings fix `O_base = dσ ∧ da` on the Hopf annulus, for both signs. They are:
  - `gamma_zero` and `gamma_one`;
  - `signedSwap`;
  - `positiveBaseHomeomorph` and `negativeBaseMap`.
- **Consequence for τ.** τ is right-handed for `s = false` and left-handed for `s = true`, w.r.t. `O_base`.
  - Required: `T_ref` is left iff `ε_S = 1`, i.e. iff `s = true`.
  - **Both signs match.** This confirms the chirality convention `xor s true` of the target statement.
- **The gauge bit.** The band orientation `ε·dφ∧dx` must equal `O_base`. This forces `ε_N = -ε_S`, i.e.
  **`rN = s`** for both signs. This is forced, but NOT proved in Lean: the Lean gauge remains existential through
  `chosenRN`.

## Consequences for the construction

- The E2 window extension exists for a pants map whose class is pinned by `Λ̂⁻¹(c) ≃ C` (c = the library Hopf core).
  The receipt 57 Λ has an unspecified class. So a normalized Λ with the same markings is required.
- The coface framing (H₁ part), the parent framing (`k = 0`) and the chirality are all consistent.
- **Not claimed:** any Lean statement. The construction (normalized Λ, explicit isotopy, cells, Alexander) remains to be
  formalized.
