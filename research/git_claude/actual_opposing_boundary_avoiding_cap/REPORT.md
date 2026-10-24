# CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP: report

## Header

- Contract: integration `7ecbdc2a0`. ACK `44f8fe357`. Freeze `75b29a928`.
- This is the LAST task under `STOP_AFTER_CURRENT` (integration `e2c65c0d7`).
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>`.
- Owner: Claude-Q, same session and model. No other scope, no new model, no push.

## Result

`Poincare4D.ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapTarget_holds : opposingBoundaryAvoidingCapTarget` is PROVED. The literal raw consumer gives `opposingBoundaryAvoidingCap_exact`.

**Setting.** Fix the ORIGINAL `T`, `hT : NoTerminalVertices T` and `w`, with the native `lChartedSpace` / `lIsManifold` on `ieSet T (children 1 w).1`. Let `S = closedBall 0 1`, `K = OriginalExpandedDisk T w = closedBall 0 R` and `R = (1 + t₁) * outerRadius (kinkCount 2 w)`.

**Inputs.**
- ANY globally smooth `g`.
- ANY globally smooth cap `d` with injective `mfderiv` and native interior values on `S`, `NativeSelfTransverse d S` and `selfTriples d S = ∅`.
- ANY `ε > 0` with `|‖z‖ - 1| < ε → ∀ y ∈ K, d z ≠ g y`, the actual collar output of the preceding producers.

**Output.** There exist `a` with `0 < a`, `a < ε`, `a < 1`, and ONE `β` such that:
1. `β` is globally smooth, has injective `mfderiv` and interior values on `S`, `NativeSelfTransverse β S` and `selfTriples β S = ∅`;
2. `RelativeReplacement d β (ball 0 (1 - a/2))`;
3. on the genuine annulus `|‖z‖ - 1| < a/2`, `β z = d z`, and `β z ∉ g(K)`;
4. on the wider closed outer band `1 - a ≤ ‖z‖ ≤ 1`, `β z ∉ g(K)`;
5. **`Disjoint (β '' S) (g '' sphere 0 R)`**: the new cap avoids the WHOLE original opposing boundary.

All clauses concern the SAME `β`.

## Proof

1. **Margin.** `a = min ε 1 / 2`. Set `U = ball 0 (1 - a/2)` and `A = ∅`, so no protected injectivity is needed.
2. **Single fixed curve** (from my `b8c1bd4b3`). Take `κ = Unit`, `c = boundaryCurve T w g` (`ContMDiff 𝓘(ℝ, ℝ) JFour ∞`) and `K₀ = Icc 0 (2π)` (compact).
   - The fixed-side hypothesis `∀ z ∈ S \ U, ∀ t ∈ K₀, d z ≠ c t` holds for two reasons. First, `R e^{it} ∈ sphere 0 R ⊆ closedBall 0 R = K` (`circle_image`). Second, `z ∈ S \ U` gives `1 - a/2 ≤ ‖z‖ ≤ 1`, hence `|‖z‖ - 1| < ε` (`collar_of_outside`). The actual collar input then applies.
3. **Open control.**
   - `B = closedBall 0 1 ∩ {1 - a ≤ ‖z‖}` is compact.
   - `O = (g '' K)ᶜ` is open: `g` is continuous, `K` is compact and the space is T2.
   - `MapsTo d B O` follows from the collar input (`collar_of_band`).
4. **Codex-4.** Apply `fixedCurveCapAvoidanceTarget_holds` to the native space with these data. It returns ONE `β` with clause 1, `RelativeReplacement d β U`, `Disjoint (β '' S) (c '' K₀)` and `MapsTo β B O`.
5. **Read-back.**
   - Clause 5 comes from the exact image `c '' K₀ = g '' sphere 0 R` (my producer).
   - Clause 3: `RelativeReplacement` gives a compact `C ⊆ U` off which `β` is eventually equal to `d`. The annulus misses `U` (`annulus_facts`), so `β = d` there (`EventuallyEq.eq_of_nhds`), and the collar input applies.
   - Clause 4 is `MapsTo β B O`.

## Receipts

All receipts: Lean 4.35, environment `277ef0189409…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| BoundaryAvoidCapTarget-001 (frozen) | 0 | 90c55ad4c30e | f3b040507a97 | 4.30 GB |
| BoundaryAvoidCap-001 | 0 | 75776663ff13 | 0b382bf3d605 | 4.34 GB |
| AuditBoundaryAvoidCap-001 | 0 | e50cbbc20be1 | 64ddfa83cb06 | 5.07 GB |

- **Gate.**
  - ALL11 (5 + 5 + 1; 3 generated, 0 private), std3, owned and transitive safety, closure 88928.
  - SUPPLIED ×2 with the exact frozen type.
  - 18 USES, all in the producer closure:
    - my `opposingBoundaryCurveTarget_holds`, `circle_image` and `boundaryCurve`;
    - Codex-4's `fixedCurveCapAvoidanceTarget_holds`;
    - `OriginalExpandedDisk` and `RelativeReplacement`;
    - Mathlib's `EventuallyEq.eq_of_nhds`, `ProperSpace.isCompact_closedBall`, `IsCompact.image`, `IsCompact.isClosed`, `IsClosed.isOpen_compl`, `IsCompact.inter_right`, `isClosed_le`, `CompactIccSpace.isCompact_Icc`, `isCompact_empty`, `sphere_subset_closedBall`, `mem_closedBall_zero_iff` and `mem_ball_zero_iff`.
  - CONSUMES ×8: the target consumes both suppliers, `circle_image` and the three collar lemmas; the exact consumer consumes the raw consumer and the producer.
  - ENVIRONMENT clause: 0 constants from differing modules.
- **Environment.** See `ENV_COMPATIBILITY.md`: a one-symlink overlay, then Codex-4's committed path verbatim, then my remaining dirs. It is certified constant by constant against both committed environments (RESULT PASS).
- **Probes.** See `PROBE_PROVENANCE.md`: 7 archived runs, 3 failed (an import collision, a name lookup, a gate name).

## Scope (NOT claimed)

- Not claimed: that the OLD finite-hit ledger survives this change. Later perturbation (Codex-4's finite open controls) must re-establish finite hits while keeping this open control.
- No cross preparation or paired source geometry.
- Not claimed: that `g` is embedded or self-transverse. Not claimed: Whitney/DET, the theorem.
- The original theorem remains OPEN.
