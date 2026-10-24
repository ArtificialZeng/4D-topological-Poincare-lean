# CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE: report

## Header

- Contract: integration `a6eb93bc3`. ACK `823f51d2f`. Freeze `a5ab2183f`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>`.
- Owner: Claude-Q, same session and model. No other scope, no new model, no push. The OLD map's ledger is NOT reused: the statement holds for ANY smooth `g`, in particular root's new `g`.

## Result

`Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds : opposingBoundaryCurveTarget` is PROVED. The literal raw consumer gives `opposingBoundaryCurve_exact`.

For every original `T`, `hT`, `w` with the native `lChartedSpace`/`lIsManifold`, let `R = (1 + t₁) * outerRadius (kinkCount 2 w)` and `γ t = g ((R : ℂ) * Complex.exp (t * I))` (`boundaryCurve`).
1. `OriginalExpandedDisk T w = closedBall 0 R` (by `rfl`) and `0 < R`.
2. **The retained ORIGINAL point is interior.** `‖↑(originalDiskGluing T w (originalHit T w))‖ = (1 + 1/8) R₀ < R` (`hit_norm`), because `originalHit` is the track point at time `1/8` on the circle of radius `R₀`. This comes from the actual original geometry, not a premise.
3. For EVERY `g : ℂ → ieSet T v` with `ContMDiff IPlane JFour ∞ g`:
   - `γ` is `ContMDiff 𝓘(ℝ, ℝ) JFour ∞` on ALL of `ℝ`;
   - `γ '' Icc 0 (2π) = g '' sphere 0 R` exactly (`circle_image`, with both endpoints);
   - `g '' sphere 0 R` is compact and closed;
   - **Avoidance.** If `g` restricted to `OriginalExpandedDisk` has the ORIGINAL full `OriginalSingleTorusIncidence` (root-produced, same angles and `originalHit`), then `Disjoint (g '' sphere 0 R) (ieMarkedChart '' unitTorus)`. This is the WHOLE marked torus, the same `unitTorus` as my `6ba8eb8cb`.

## Proof

- **`circle_image`.** `‖R e^{it}‖ = R`. Conversely `z = ‖z‖ e^{i arg z}` (`norm_mul_exp_arg_mul_I`), with `arg z ∈ (-π, π]`. Take `t = arg z ∈ [0, π]`, or `t = arg z + 2π ∈ (π, 2π)` using `e^{2πi} = 1`.
- **Smoothness.** `t ↦ R e^{it}` is `C^∞` (`Complex.contDiff_exp`), so `γ = g ∘ (R e^{i·})` by `ContMDiff.comp` with `ContDiff.contMDiff`.
- **Image.** `Set.image_comp` with `circle_image`. It is compact by `isCompact_sphere.image` (`g` continuous), and closed because the space is `T2`.
- **Avoidance.** If `g z = c q` with `‖z‖ = R` and `q` on the torus, then `z ∈ K` (`sphere_subset_closedBall`). The incidence's uniqueness gives `z = z0`, so `‖z0‖ = R`, contradicting `hit_norm`.

## Consumer fit

Codex-4's `fixedCurveCapAvoidanceTarget` takes `c : κ → ℝ → X` with each `ContMDiff 𝓘(ℝ, ℝ) JFour ∞`, compact `K i ⊆ ℝ`, and the hypothesis `∀ i, ∀ z ∈ S \ U, ∀ t ∈ K i, d z ≠ c i t`.
- With `κ = Unit`, `c = γ` and `K = Icc 0 (2π)` (compact), `γ '' K` is EXACTLY the original boundary image `g '' sphere 0 R`. Its conclusion `Disjoint (β '' S) (γ '' K)` therefore keeps the new cap off the ORIGINAL opposing boundary.
- This scope supplies the curve, the image equality and the torus avoidance of the boundary. The cap-side hypotheses are root's and Codex-4's.

## Receipts

All receipts: Lean 4.35, environment `87817bf70793…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| OppBoundaryTarget-001 (frozen) | 0 | 8eeb5c3f424f | 49dcd1c4c336 | 4.05 GB |
| OppBoundary-001 | 0 | a91498e150e9 | 18e9ac41e8ca | 4.09 GB |
| AuditOppBoundary-001 | 0 | b361b0185af7 | b2e0560e4f4b | 4.79 GB |

- **Gate.**
  - ALL12 (7 + 4 + 1; 3 of them generated, 0 private), std3, owned and transitive safety, closure 83120.
  - SUPPLIED ×2 with the exact frozen type.
  - CONSUMES: target → `circle_image`, target → `hit_norm`.
- **USES (18 direct suppliers, all in the producer closure).**
  - Original: `originalDiskGluing`, `originalHit`, `crossingSource`, `outerRadius_pos`, `ieMarkedChart`.
  - Polar form: `Complex.norm_mul_exp_arg_mul_I`, `Complex.exp_two_pi_mul_I`, `Complex.neg_pi_lt_arg`, `Complex.arg_le_pi`, `Complex.norm_exp_ofReal_mul_I`.
  - Smoothness: `Complex.contDiff_exp`, `ContMDiff.comp`, `ContDiff.contMDiff`.
  - Compactness and images: `isCompact_sphere`, `IsCompact.image`, `IsCompact.isClosed`, `Set.image_comp`, `Metric.sphere_subset_closedBall`.
- **Environment.**
  - My objects directory, then my committed `actual_original_torus_compact_incidence` path: its objects, then root's COMMITTED `actual_original_disk_foldback` path (844 entries). No library was rebuilt.
  - **Object/import location.** Prepend `research/git_claude/actual_original_opposing_boundary_curve/objects`, then `import OppBoundary`, namespace `Poincare4D.ActualOriginalOpposingBoundaryCurve`.
- **Probes.** See `PROBE_PROVENANCE.md`: 3 runs, none failed.

## Scope (NOT claimed)

- Not claimed: that the boundary of `g` is embedded or that `γ` is injective, a boundary-fixed regularisation, the cap preparation itself, Whitney/DET, the theorem. The original theorem remains OPEN.
