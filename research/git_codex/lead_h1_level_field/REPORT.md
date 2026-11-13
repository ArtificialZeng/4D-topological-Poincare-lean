# LEAD-CX-H1-LEVELFIELD report

Status: **AUTHOR_VERIFIED** for the exact frozen supplier 1 targets. Claude remains lead; independent review and integration have not been performed. The original `poincare_4d_topological` theorem is **INCOMPLETE**.

## Proved

In `Poincare4D.H1.Handle`, for `{P : Type}` with the target's `TopologicalSpace`, `T2Space`, `ChartedSpace Euclidean4`, and `IsManifold 𝓘(ℝ,Euclidean4) ∞` instances, and arbitrary `{U : Opens P}`:

- `ha_localLevelFieldTarget_holds : ha_localLevelFieldTarget U` (`HLFLocal`).
- `ha_glueLevelFieldTarget_holds : ha_glueLevelFieldTarget U` (`HLFGlue`).
- `ha_levelFieldTarget_holds : ha_levelFieldTarget U` (`HLFMain`).
- `hcCompactLevelCollarsTarget_holds : hcCompactLevelCollarsTarget U` (`HLFMain`).

The first, third, and fourth results have no extra analytic-supplier hypotheses. The second has precisely the frozen implication S1-L → S1-F. No target definition was changed.

## Construction

At interior points, negate the existing chart-based unit-speed local field. At a bottom point, use `exists_local_horizontal_transport` for the bottom clock with zero height term; at a top point use the product of the open-subtype chart of U and the interval chart, followed by the capped-cylinder chart. A horizontal vector at an end lies in the derivative range of that end inclusion, so its rho derivative equals its clock derivative. Shrink to the open set where the rho derivative is negative and divide by it. The local clock derivative is then strictly positive. Neighborhoods have the exact height and U restrictions of the frozen S1-L.

For S1-G choose one smooth bump with support in each local domain. Compactness extracts finitely many interiors of the sets where bumps equal 1. Put D = sum of these bumps, theta = smoothTransition(4 D - 1), and g = theta / (D + 1 - theta). The denominator is positive everywhere; g D = 1 on {D > 1/2}, which contains K. Each bump-weighted field is globally smooth, the finite sum is tangent to both ends, and its support is contained in the finite union of the compact bump supports. Normalize this sum by g.

Small simplification to the SPEC: the bottom and top clock neighborhoods are chosen *after* gluing from positive-rate sets. At points of K on either end, tangency and d rho(Z) = 1 give clock derivative 1. Smoothness and continuity make the positive-rate sets open (for the top, relative to the open set over U). This avoids subtracting interior bump supports while retaining every frozen output field. No sigma compactness assumption is used.

The compact-collar result applies the existing `hcCompactLevelCollarsTarget_of_levelField` from frozen `HA3Collar`. This work proves supplier 1 only; it does not prove the remaining tubular supplier or the original Poincare theorem.

## Official verification

Every source was successfully probed with `python3 dev/probe/run.py dev/probe/<Module>.lean` before its official command `python3 environment/build.py <Module>`. All official builds used the provided Lean 4.35.0 environment and 240 s / 8 GiB caps. All eight passed on attempt 001; no official strikes or watchdog kills.

| Module | Official receipt | Exit |
|---|---|---:|
| HLFLocalBase | `build/HLFLocalBase-001.json` | 0 |
| HLFLocalNormalize | `build/HLFLocalNormalize-001.json` | 0 |
| HLFLocal | `build/HLFLocal-001.json` | 0 |
| HLFGlueClocks | `build/HLFGlueClocks-001.json` | 0 |
| HLFGlueScalar | `build/HLFGlueScalar-001.json` | 0 |
| HLFGlue | `build/HLFGlue-001.json` | 0 |
| HLFMain | `build/HLFMain-001.json` | 0 |
| HLFAudit | `build/HLFAudit-001.json` | 0 |

`HLFAudit` throws on exact-type mismatch, missing owned modules, forbidden owned declarations, or any nonstandard transitive axiom. It checked four exact unconditional target types, all 14 declarations owned by the seven proof modules, and a complete closure of 52,611 constants. Its axiom set is exactly `Quot.sound`, `Classical.choice`, `propext`. The audit module introduces no mathematical declarations. It includes generated/private constants if present through module ownership enumeration.

Only ordinary unused-section-variable linter warnings occurred in helper modules. No admissions, new axioms, unsafe declarations, native decision procedures, partial definitions, or implemented-by overrides were introduced. Audit code inspects the forbidden declaration flags.

`PROVENANCE.json` records hashes of local sources, objects, receipts, environment, and the read-only HA upstream sources/objects. `dev/finalize.py` checked official source/snapshot/log/object hashes against the current files. Upstream objects were reused exactly as authorized; they were not rebuilt. No Git state changes, installs, network calls, subagents, or writes outside this scope were made.
