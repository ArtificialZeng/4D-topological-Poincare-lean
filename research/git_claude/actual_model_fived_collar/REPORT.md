# CL-ACTUAL-MODEL-FIVED-COLLAR — report

- **Lane.** Claude-Q author.
  - Contract: integration `2e90a5c61` (`coord/lead/tasks/CL-ACTUAL-MODEL-FIVED-COLLAR/TASK.md`).
  - Frozen target: `ModelFiveDCollarTarget.lean` `562fe2cb…` in the same task directory. Root compiled it as codex-desk `actual_model_fived_collar_spec/build/ModelFiveDCollarTarget-002`; that directory is untracked there and read only.
  - Worktree `claude-q`, branch `agent/claude-q`, new exclusive scope `research/git_claude/actual_model_fived_collar/`.
  - The original-radius packet `4afc1d6c1`/`9781d0ee9` is consumed, not repeated. All 27 freeze files re-check OK.
- **Result: the frozen target is PROVED**, std3 only. `Poincare4D.ActualModelFiveDCollar.modelFiveDCollarTarget`, by `Poincare4D.ActualModelFiveDCollarProof.modelFiveDCollarTarget_holds`.
- **Commits and gate.**
  - Git ACK: `ac7f92f57`.
  - Freeze: `e3f693d15`.
  - Proof: `a2bef042a4ec6e53ff6453c87e3193bc6c18875b`.
  - **GateModelFiveDCollar-001 passes: ALL112, std3, zero warnings.**

## Source / object / receipt binding

- **Target.** `ModelFiveDCollarTarget.lean` `562fe2cb…` is byte-identical to the integration copy and to its `TARGET_FREEZE.json`. Its object `fafac61b…` equals the root spec object.
- **Sources and objects.**

  | source | sha256 | object |
  |---|---|---|
  | `MobiusCollar.lean` | `c23ff054…` | `47e0be04…` |
  | `ModelFiveDCollar.lean` | `b050eae6…` | `0a7e3903…` |
  | `GateModelFiveDCollar.lean` | `eac637ff…` | `1ffaf228…` |

- **Builder.** The root's bounded builder, byte-identical (240 s / 5 GiB).
- **Environment.** Own objects, then the EXACT root spec `LEAN_PATH` minus the spec objects directory (776 entries). No supplier was rebuilt.
- **Direct suppliers.** `CollarCore` (`isClosed_S`, literal `modelFrontier`/`modelFaces`), `ReferencePairModel` (`φ2`/`φ3` into `H2`/`H3`), and the standard pair definitions. All are pinned.

| receipt | result | peak RSS |
|---|---|---|
| `ModelFiveDCollarTarget-001` (freeze) | exit 0, zero warnings | 4.10 GB |
| `MobiusCollar-001` | exit 0, zero warnings | 2.84 GB |
| `ModelFiveDCollar-001` | exit 0, zero warnings | 4.09 GB |
| **`GateModelFiveDCollar-001`** | **exit 0, ALL112** (36 private or generated), std3, zero warnings | 4.44 GB |

Gate counts: `ModelFiveDCollarTarget` 3, `MobiusCollar` 107, `ModelFiveDCollar` 1, `GateModelFiveDCollar` 1. `collectAxioms` is transitive, so every supplier declaration used is covered. Per the contract, no old gate is repeated.

## The construction (`MobiusCollar.lean`): ONE explicit flow on the literal model

The model is unchanged: `Pt = (E2 × E2) × ℝ`, `slab Base = {-1 ≤ t ≤ 0}`, `H2 = {t ≥ 0, 1 ≤ ‖a‖ + t ≤ 2, ‖c‖ ≤ 2 − t/2}`.
- At the inner wall `u = ‖a‖ + t = 1` the lower region is on the side `u ≥ 1`.
- At the outer wall `u = 2` it is on the side `u ≤ 2`.
- At the slab top and the cavity floor `t = 0` it is below. At the side wall it is inside.

So no single translation or homothety is transverse everywhere: a vertical shift is wrong at the inner apex, and a homothety toward the cavity is wrong at the outer wall. The construction instead uses one flow with an attractor and a repeller.

1. **The one-dimensional Möbius flow.** `ψ_E(x) = 1/2 + (x − 1/2)/D_E(x)`, with `D_E(x) = 1 + (E − 1)(3/2 − x)`.
   - It satisfies `ψ − 1/2 = (x − 1/2)/D` and `ψ − 3/2 = E (x − 3/2)/D`.
   - The group law is `ψ_{E'} ∘ ψ_E = ψ_{E'E}`, from `D_{E'}(ψ_E x) · D_E(x) = D_{E'E}(x)`.
   - Its attractor is `1/2` and its repeller `3/2`. So `t = 0` moves up, `u = 1` moves down and `u = 2` moves up, all at once.
2. **The five-dimensional flow.** `flow E ((a, c), t) = ((λ a, κ c), ψ_E t)`.
   - `λ = E/(D_E(u) D_E(t))` is the closed-form difference quotient of `ψ_E` on `(u, t)`. It is continuous on the axis `a = 0`, and gives `u ∘ flow E = ψ_E ∘ u`.
   - `κ` makes `‖c‖/(2 − t/2)` multiply by `E`.
   - The group law is `flow_comp`.
3. **The exact time function** `TT = X/max(1, X·H)`, with `X = max(P(u), W)`.
   - `H(t) = 3(1/2 − t)₊/max(3/2 − t, 1)` is the reciprocal floor/slab-top time.
   - `P(u) = g(u)/max(u − 1/2, g(u)/2)`, with `g(u) = max(3/2 − u, 3u − 9/2)`, is the inner/outer wall time, clamped near the attractor.
   - `W = ‖c‖/max(2 − t/2, 1/2)` is the side wall.
   - Every function is globally continuous; `TT` is continuous.
   - On `-1 ≤ t ≤ 3`: `slab ∪ H2 = {TT ≤ 1}` (`mem_S_iff`).
   - Explicit bounds give exact scaling, `TT (flow E p) = E · TT p` (`TT_flow`), for `E, TT p ∈ [9/10, 11/10]`. The clamp is shown inactive there.
   - The literal frontier with `t ≥ 0` is `{TT = 1}` (`frontier_TT`, `mem_frontier_of_TT`). The second direction uses the flow itself: the point leaves the lower region immediately.
4. **The collar** (`exists_bicollar`).
   - `Ω` is the given `Ω₀` cut down by the explicit open box `{-1/5 < t, u < 11/5}`. The box contains both WHOLE marked faces, since `φ2` lands in `H2` and `φ3` in `H3`.
   - `C(τ, x) = flow (1 + τ) x` on `(−1/20, 1/20) × Ω`.
   - `V = {y ∈ box₂ : |TT y − 1| < 1/20, flow (TT y)⁻¹ y ∈ O ∩ box₁}` is open in the FIVE-dimensional `Pt`, as a preimage under a map that is continuous on an open set.
   - The inverse is explicit: `y ↦ (TT y − 1, flow (TT y)⁻¹ y)`.
   - `C(0, x) = x` literally. `C(τ, x) ∈ slab ∪ H2 ↔ 1 + τ ≤ 1 ↔ τ ≤ 0`.
   - Every domain fact is an explicit inequality: positive denominators `≥ 9/10`, displacements `< 1/5`, `t` kept in `(−1, 3)`.

`ModelFiveDCollar.lean` closes the frozen target: its literal sets ARE the core's, definitionally.

### The gate's expanded raw consumer (`modelFiveDCollar_consumer`)

It USES the proved target. For EVERY open `Ω₀` of the literal intermediate frontier containing both whole marked faces, it gives everything in the target and, in addition:
- every marked-face point `m` is the zero-time point of a collar fibre;
- `V` is a five-dimensional neighbourhood of `m` in `Pt`;
- along that fibre the point lies in `slab ∪ H2` exactly for `τ ≤ 0`;
- **the literal frontier inside `V` is EXACTLY the zero-time slice.** A collar point on the frontier has time `0`: the images of the negative and the positive time half-spaces are open in `Pt`, and lie inside and outside the lower region. Every zero-time point is a frontier point with `t ≥ 0`.

## Probe provenance

- 15 development runs, all archived by the runner BEFORE running, in `build/probes/`. 8 failed and 7 exited 0. Run `002` exited 0 with two lints and is marked as not clean.
- The two failing gate runs (`013`, `014`) show the strict audit THROWING on the `sorryAx` left by a compiler error, as designed.
- `PROBE_PROVENANCE.md` gives each run's cause from its own log.
- No official `build.py` attempt failed.

## Boundaries kept explicit (NOT claimed)

- **What `C` is.** `C` is a homeomorphism onto an open set of the MODEL `Pt`; no smoothness is claimed. It is neither a statement about the actual `W` nor the pull-back through `Nb`.
- **Not claimed:** the later original consumer (`Ω` pulled back by the SAME `Nb.equiv` and restricted SAME `B₃` flow), the five-dimensional relative collar/adjunction, the lower/vertical squares, remote protection, N5, cancellation, DET, embedded Whitney disks, the Poincaré theorem.

| remaining leaf | status |
|---|---|
| genuine five-dimensional two-sided collar of the literal model frontier around both whole marked faces | **PROVED here** |
| original consumer: `Ω` pulled back by the SAME `Nb.equiv`, SAME `B₃` flow, `Q` zero marks and `g ≤ s` side | OPEN (separate exact consumer) |
| lower and vertical/support squares; remote-cell protection | OPEN |
| N5 Whitney/DET singleton producer | OPEN (owned elsewhere) |
| actual cancellation, same-`W` product, original 4D theorem | OPEN |

## Discipline

- No push.
- No foreign file edited; the task target and the root builder are copied, not modified.
- No model, agent or session started.
- No account, payment or security change.
- Earlier frozen bytes are unchanged.
- Every commit was made after an empty-index check.
