# CL-RESUME-FULL-LOCAL-ARC-FORMULA: report

## Header

- Contract: integration `7c07d4fa4`. ACK `d8bca2739`. Freeze `c76b75aec`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>` (per-command `-c`).
- Owner: Claude-Q, same session and model. No new model, no other author's scope, no push.
- Not duplicated: Codex-4's positive time-zero cross-chart image cover, and Codex-3's same-sphere reflection enumeration.
- Source: Freedman 1982, printed pp. 385 and 388 (the original C3 tube and SDR) in the current actual topological model.

## Result

`Poincare4D.ActualFullLocalArcFormula.fullLocalArcFormulaTarget_holds : fullLocalArcFormulaTarget` is PROVED. The literal raw consumer gives `fullLocalArcFormula_exact`. Both parts have named producers with their exact frozen types: `fullLocalArcTarget_holds` and `localArcPiecesTarget_holds`.

### 1. The exact SDR polar formula on the ENTIRE closed local arc (`fullLocalArcTarget`)

**Setting.** Take every original `T`, `w`, BOTH plumbing signs, EVERY `τ ∈ Icc 0 (1/2)` (CLOSED: `τ = 0` and `τ = 1/2` included, no endpoint extension needed) and EVERY `t : I` (`t = 0` and `t = 1` included). With
- `s` the parent port sign;
- `L = lineMap (leftParameter s) (rightParameter s) (2τ)`;
- `(σ, θ₁, θ₂) = localCoordinates s (L, 0, 0)`;
- `ρ = (1 - t)/8`,

there is `p : LocalPatch s` such that:
- `thirdCoreTrack T w t ((circleCoordinate m).symm τ) = blockIn T 1 v (localInclusion (T.sign 1 v) j p)`;
- `closedRealization s p = ((ρ + (1+t) max σ 0) • e^{iθ₁}, (ρ + (1+t) max (-σ) 0) • e^{iθ₂})`.

There is no readout, realization or polar-form premise. The old `radialSource` window producers are NOT used: the gate shows `negativeCornerTarget_holds`, `cornerFormulaTarget_holds` and `radialSource` absent from the closure.

**Proof chain** (my `CornerFormula`/`NegativeCorner` chain, with GENERIC `σ`):
1. **Core circle (`original_coreCircle_arc`).** `coreCircle_apply`, then `periodicFamily_interval`, then `closedPath = Path.trans`. For `τ ≤ 1/2`, INCLUDING `τ = 1/2`, this is the FIRST half at `2τ`: `localBoundaryPoint`, i.e. `polarMap (localCoordinates s (longitudinal s (2τ), 0, 0))`. Here `longitudinal s (2τ) = L` by definition.
2. **Attach (`original_attach_arc`).** `explicitAttach_core_eq_block` and `circleCoordinate ∘ circleCoordinate.symm = id`.
3. **Generic SDR (`generic_track`).** For ANY `σ` with `|σ| ≤ 1/8` and ANY phases `θ₁`, `θ₂`:
   - `polarMap` gives radii `(1/8 + max σ 0, 1/8 + max (-σ) 0)`;
   - the clipped SDR `homotopyAmbient C` (`C = 2`) has retraction `((2σ) e^{iθ₁}, 0)` for `σ ≥ 0` and `(0, (-2σ) e^{iθ₂})` for `σ ≤ 0`, via the coefficients `2σ/(1/8+σ)` and `-2σ/(1/8-σ)` (each `≤ 1` exactly because `|σ| ≤ 1/8`);
   - so the radii are `(1-t)(1/8 + σ) + 2tσ = ρ + (1+t)σ`, and symmetrically. This ONE lemma replaces the duplicated branch computations.
4. **Bound (`sigma_bound`).** `|σ| ≤ gap = 1/8` on the whole arc, for both signs, from the ORIGINAL definitions.

### 2. The actual pieces (`localArcPiecesTarget`)

| sign | arc `L ∈` | piece | `(σ, θ₁, θ₂)` |
|---|---|---|---|
| positive (`false`) | `[-1/8, 1/8]` | ONE piece, every `L` | `(-L, π/2, π/2)` |
| negative (`true`) | `[π/2 - 1/8, 3π/2 + 1/8]` | LEFT, `L ≤ π/2` | `(π/2 - L, π/2, π/2)` |
| negative | | MIDDLE, `π/2 ≤ L ≤ 3π/2` | `(0, L, L)` |
| negative | | RIGHT, `L ≥ 3π/2` | `(3π/2 - L, 3π/2, 3π/2)` |

- The values come from the ORIGINAL `angleMap`, `epsilon`, `phaseConstant` and `graph_left`/`graph_middle`/`graph_right`, through my `localCoordinates_true_axis`.
- Substituting each piece into the main formula gives the actual polynomial/angle branches of the track below. These instantiated track formulas are hand substitutions using `max σ 0`/`max (-σ) 0` on each piece; they are NOT separately stated as Lean theorems:
  - **negative LEFT:** `((ρ + (1+t)(π/2 - L)) e^{iπ/2}, ρ e^{iπ/2})`. The first radius grows toward the left endpoint, and the angles are fixed.
  - **negative MIDDLE:** `(ρ e^{iL}, ρ e^{iL})`. The radii are equal and the angle moves. This is the whole middle segment, which the old window covered only near `3π/2`.
  - **negative RIGHT:** `(ρ e^{i3π/2}, (ρ + (1+t)(L - 3π/2)) e^{i3π/2})`. This is the old right corner.
  - **positive:** `((ρ + (1+t) max (-L) 0) e^{iπ/2}, (ρ + (1+t) max L 0) e^{iπ/2})`.
- In τ, the negative arc has `L = π/2 - 1/8 + 2τ(π + 1/4)`. The old window `0 < r < 1/4` is only the part with `L > 3π/2 - 1/8`. The whole negative arc is NOT the right corner.

## Receipts

All receipts: Lean 4.35, environment `afb68b625184…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| FullLocalArcTarget-001 (frozen) | 0 | 666ce69d14b1 | 6a04c9787e1c | 3.84 GB |
| FullLocalArc-001 | 0 | f45ac6cc2f95 | db2d57e3660c | 4.34 GB |
| AuditFullLocalArc-001 | 0 | 62a961ced0a6 | b3b626a2a720 | 4.70 GB |

- **Gate.**
  - ALL39 (10 + 28 + 1; 10 of them generated, 0 private), std3, owned and transitive safety, closure 38514.
  - SUPPLIED ×4 with exact frozen types: the full target by its producer and by its exact consumer, plus both parts.
  - FORBIDDEN and confirmed unused: `negativeCornerTarget_holds` (in the environment), `radialSource` (in the environment), and `cornerFormulaTarget_holds` (not imported).
- **USES (15 direct suppliers, all in the producer closure).**
  - Attach and core circle: `explicitAttach_core_eq_block`, `coreCircle_apply`, `periodicFamily_interval`, `Path.trans_apply`.
  - Local boundary: `localCoordinates`, `polarMap`, `graph_left`, `graph_middle`, `graph_right`, `localCoordinates_true_axis`.
  - SDR: `homotopyFun_local`, `localHomotopy`, `homotopyAmbient`, `coefficient`.
  - Track: `thirdCoreTrack`.
- **Environment.**
  - My objects directory, then root's COMMITTED `actual_local_track_branch_readout` LEAN_PATH verbatim (1108 entries).
  - Imports: the target only `ThirdCoreRadialMain`; the proof adds my `NegativeCorner`, but only for `norm_smul_exp` and `localCoordinates_true_axis`.
  - No library was rebuilt.
  - **Object/import location.** Prepend `research/git_claude/actual_full_local_arc_track_formula/objects`, then `import FullLocalArc`, namespace `Poincare4D.ActualFullLocalArcFormula`.
- **Probes.** See `PROBE_PROVENANCE.md`: 8 runs, four failed (a reserved `σ` token, one wasted unchanged rerun, two simp-shape issues). The frozen target was never changed.

## Scope (NOT claimed)

- This is the exact pointwise formula and its piece decomposition on the local arc `τ ∈ [0, 1/2]`. The other half of the core circle (`τ ∈ [1/2, 1]`, the outside path) is not part of this target.
- Not claimed: a full smooth immersion, a global or finite image cover (the pieces are inputs for one), Whitney/DET, the original theorem. The original theorem remains OPEN.
