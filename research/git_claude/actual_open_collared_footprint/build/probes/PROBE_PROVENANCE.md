# Development probe provenance — CL-ACTUAL-OPEN-COLLARED-FOOTPRINT

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - `OriginalCollaredFootprintTarget-001`;
  - `CollarCore-001`, `CollarPackage-001`, `CollarAssembly-001`;
  - `CollaredFootprint-001`;
  - `GateCollaredFootprint-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All 51 runs are here unchanged; none is reconstructed or renumbered.
- Each log ends with the runner's own `### exit=… reason=… peak=… time=…` line.
- Results: 27 exited with errors, 24 exited 0. None was killed by the watchdog, and root killed nothing.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-M1` | CP1 model frontier | 3 errors: an `isClosed_H2` nesting mismatch; two `rw` misses on beta-unreduced `(fun p => …) (N, y)` goals |
| `002-M1` | same | 3 errors: application mismatches in the curve lemmas (missing `_hδ1`); a stray step after "No goals" |
| `003-M1` | same | exit 0 |
| `004-M1` | frontier ∩ gauge | 2 errors: `hp.2` elaborated as `p ∈ {p \| 0 ≤ p.2}` |
| `005-M1` | same | 4 errors: `le_or_lt` unknown (now `le_or_gt`), with cascades |
| `006-M1` | same | exit 0 |
| `007-M1` | model collar | exit 0, **with a `sorry` placeholder** in `faces_inter_collar` (warning in the log). Not a pass |
| `008-M1` | same, placeholder replaced | exit 0 |
| `009-B1` | abstract two-tube collar, first part | exit 0 |
| `010-B1` | `σ`/`ω` profile | 8 errors: `linarith` failures in `σ_pos` (`field_simp` ordering), unsolved goals, a parse error |
| `011-B1` | same | 2 errors: an `ω_inj` `rw` miss; `Continuous.smul` against a lambda goal |
| `012-B1` | same | exit 0 |
| `013-B1` | push lemmas | 6 errors: `norm_push` does not take `T` (it was called as `T.norm_push`) |
| `014-B1` | same | exit 0 |
| `015-B1` | fibres | exit 0 |
| `016-B1` | corner fibres | 1 error: `subst` failed (`'u' occurs at` …) |
| `017-B1` | same | 2 errors: `rw` misses on unreduced projections |
| `018-B1` | same | exit 0 |
| `019-B1` | `ω_solve` | 1 error: unsolved goal after `field_simp` |
| `020-B1` | same | exit 0, with 1 unused-variable lint (`hr`) |
| `021-B1` | seam norm bounds | 4 errors: `linarith` without `one_add_ell_lt` |
| `022-B1` | same | exit 0 |
| `023-B1` | `continuous_Φ` | 3 errors: heartbeat timeouts (match-defined maps; `T.ω` unfolding) |
| `024-B1` | same | 4 errors: `whnf`/`isDefEq` timeouts |
| `025-B1` | same | 3 errors: a `whnf` timeout in `continuous_ω_comp`; its kernel cascade |
| `026-B1` | `Sum.elim` maps; structural `continuous_ω_comp` | exit 0 |
| `027-G1` | merged light module | exit 0 |
| `028-G1` | `exists_range_homeomorph` | 3 errors: a `Homeomorph` structure-literal parse error, with cascades |
| `029-G1` | same | exit 0 |
| `030-G1` | `colQ` glue pieces | 1 error: `rw` "motive is not type correct"; also an unused section-variable lint |
| `031-G1` | same | exit 0 |
| `032-T1` | name check | 1 error: `ContinuousOn.union_isClosed` unknown |
| `033-T1` | `exact?` search for the pasting lemma | exit 0 (found `ContinuousOn.union_of_isClosed`) |
| `034-G1` | `exists_glue`, first half | 10 errors: `Decidable` for `dite` (no `classical`); `rw` on `⟨q, rfl⟩` membership terms |
| `035-G1` | full `exists_glue` | 7 errors: untyped `hHinv` arguments; `hz.2` set form; deprecated `restrict` names |
| `036-G1` | same | 2 errors: implicit `Subtype` arguments in the inverse laws; deprecated `dif_pos`/`dif_neg` warnings |
| `037-G1` | same | **exit 0, zero warnings**. It equals `source/CollarCore.lean` minus its module docstring |
| `038-G1ax` | 037 plus `#print axioms` | exit 0; std3 |
| `039-K1` | enlarged-radius package | 1 error: parse error (one parenthesis too many) |
| `040-K1` | same | exit 0, first full run |
| `041-A1` | API name probe | 2 errors: two guessed lemma names unknown (expected; the probe only looked up names) |
| `042-K1` | `exists_tubes` | 1 error: `rw` with a subtype-topology instance mismatch (`↑e.target` vs `↑e.symm.source`) |
| `043-K1` | same | **exit 0, zero warnings**. It equals `source/CollarPackage.lean` minus its module docstring |
| `044-A2` | assembly | 5 errors: `ClosedCell 2` membership is `‖x‖ ≤ 1`, not ball membership |
| `045-A2` | same | 2 errors: implicit face arguments of `h₂`/`h₃` not inferable |
| `046-A2` | same | 2 errors: `N.property.le` on a `≤` proof |
| `047-A2` | same | **exit 0, zero warnings**. It equals `source/CollarAssembly.lean` minus its module docstring |
| `048-CF1` | producer | 10 errors: `κ₂`/`κ₃` are not local names in the telescope (literal radii needed) |
| `049-CF1` | same | **exit 0, zero warnings**, 4.47 GB, 68 s. It equals `source/CollaredFootprint.lean` minus its module docstring |
| `050-CF1ax` | 049 plus `#print axioms` | exit 0; std3 |
| `051-GateCollaredFootprint` | strict gate with the expanded consumer | exit 0, ALL1114 (423 private or generated), std3. Byte-identical to `source/GateCollaredFootprint.lean` |

## Other files

- `dev-probe-runner.py` is the runner (`probe.py` in scratch, renamed).
- `gen_gate.py` generates the gate from `gate_body.txt`. It splices the FROZEN target's own lines; nothing is
  retyped. The single change is that the bare `Nonempty (LevelFaceNeighborhood …)` becomes `∃ Nb, …`, with the
  expanded content.
