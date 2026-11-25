# HANDOFF.md — LEAD-R18-E (H2 row B1 on layout R2)

Date: 2026-11-25. Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_h2_b1_n`.
Status of main target `Poincare4D.H2N.b1_on_jointR2`: **REDUCED** (open leaves: 3 → 2).

## 1. Officially built gate roots and supporting theorems (PROVED)

Every module in `source/` (8 modules, all ≤ 292 lines, 1 official build each) built with exit 0 and matching SHA-256 receipt in `build/`, zero forbidden tokens, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`:

| Theorem | Module | Official Receipt | Brief Clause |
|---|---|---|---|
| `Poincare4D.H2N.faceMaps_on_jointR2` | `H2PFaceMaps` (via `H2PCornerRetract`) | `build/H2PFaceMaps-001.json`, `build/H2PCornerRetract-001.json` | **(a) PROVED** (every `O`, `B`, `X`, every `i : ℕ` including `0`) |
| `Poincare4D.H2N.b1_on_jointR2_of` | `H2PReduction` | `build/H2PReduction-001.json` | **(d) PROVED** (full reduction on canonical windows) |
| `Poincare4D.H2N.ShellChartBall.exists_in_open` | `H2PPunchBall` | `build/H2PPunchBall-001.json` | Refutation infrastructure (interior 5-ball chart with double collar) |
| `Poincare4D.H2N.ShellChartBall.frontier_sdiff_openBall`, `ShellChartBall.neatPuncture` | `H2PPunchNeat` | `build/H2PPunchNeat-001.json` | Refutation infrastructure (`NeatFrontier` preservation under 5-ball puncture) |
| `Poincare4D.H2N.ballRadialRetract` (+ `mem_sphere`, `fixes_sphere`, `continuousOn`) | `H2PRadialRetract` | `build/H2PRadialRetract-001.json` | Refutation infrastructure (radial retraction onto `S⁴`) |
| `Poincare4D.H2N.exists_grid_approx_avoid` | `H2PGridAvoid` | `build/H2PGridAvoid-001.json` | Refutation infrastructure (2D bilinear grid avoidance in `ℝ⁵`) |
| `Poincare4D.H2N.unitSphereE5_simplyConnected` | `H2PSphereSC` | `build/H2PSphereSC-001.json` | Refutation infrastructure (`SimplyConnectedSpace S⁴`) |

Audit probe: `dev/probe/AuditH2P.lean`, run `dev/probe/runs/044-AuditH2P/log.txt` (exit 0, 97s: `AUDIT PASSED: 8 modules, 275 constants checked, 0 issues`; all reported theorems use only `[propext, Classical.choice, Quot.sound]`).

## 2. Non-vacuity and producers

- `faceMaps_on_jointR2` and `b1_on_jointR2_of` quantify over `O : AnchoredOutput seed` (= `H1.H1Output (anchoredOriginalRealization seed)`), `B X : ℕ → RelTriad U`, and `i : ℕ`, in the exact canonical variable context of `H2NA2R2.a2_on_jointR2` on `jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X`.
- **Producer of `seed : OriginalRealization U`**: `Poincare4D.H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition` (`H1FAnchoredRealization`).
- **Producer of `O : AnchoredOutput seed`**: `Poincare4D.H1.Handle.H1FC.h1Target_of_i3_i4_i5` (`H1FCMain`), which is **CONDITIONAL** on the open H1 leaves `i3GeometryW`, `i4GeometryWR21`, `i5GeometryW` (so `AnchoredOutput seed` is not yet unconditionally inhabited in the project; both `a2_on_jointR2`, `a3_on_jointR2`, `faceMaps_on_jointR2`, and `b1_on_jointR2_of` share this same upstream H1 input).
- **Non-vacuity of `faceMaps_on_jointR2` across cases**: proved uniformly for all `i : ℕ`, handling both `i = 0` (`highBand = emptySideBand`, `crop = ∅`) and `i > 0` (`highBand` non-empty bevel strip), and both end orientations (`lowerSide` / `upperSide`).

## 3. REDUCED results and exact remaining open hypotheses

Combining `Poincare4D.H2N.b1_on_jointR2_of` with `Poincare4D.H2N.faceMaps_on_jointR2` reduces the gate root `Poincare4D.H2N.b1_on_jointR2` on `jointLayoutR2 O B X` to exactly TWO open hypotheses (open leaves: 3 → 2):
1. `(hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))` — clause (b), **NOT BUILT**.
2. `(hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i))` — clause (c), **NOT BUILT**.

## 4. REFUTED statements

None formally compiled yet (see §5 and `TRUTH.md`). **However, clauses (b), (c), and T1 are mathematically FALSE on `jointLayoutR2` as frozen** — see `TRUTH.md` §3 for the full proof of the interior 5-ball puncture counterexample `O' : AnchoredOutput seed` failing `Pi1Data.lower_meets` at every `i : ℕ` (including `0`) for both `Yplus i` and `Qplus i`, plus the secondary `S¹ × D³` π₁ obstruction.

## 5. NOT BUILT material (preserved in `dev/refutation_wip/`)

The remaining 8 modules needed to turn the 5-ball puncture into a compiled `REFUTED` theorem (exporting `exists_output_not_pi1Data_on_jointR2`, `not_all_yplus_pi1Data_on_jointR2`, `not_all_qplus_pi1Data_on_jointR2`, `not_all_b1_on_jointR2`) were drafted (0 sorries, all ≤ 250 lines) and moved out of `source/` into `dev/refutation_wip/` before the time cap so `source/` stays 100% gate-clean:
- `dev/refutation_wip/H2PPunchInv5.lean` (rewritten to avoid `infer_instance`/`FundamentalGroup.map` unfolding; ready to probe)
- `dev/refutation_wip/H2PPunchInv1.lean` (`Inv1` preservation; ready to probe once `Inv5` builds)
- `dev/refutation_wip/H2PPunchInv2.lean` (`Inv2` preservation; ready to probe once `Inv5` builds)
- `dev/refutation_wip/H2PPunchInv3.lean` (`Inv3` preservation; last probe `040-H2PPunchInv3` had only 4 trivial `split_ifs` lines left at `map_zero_left`/`map_one_left`/`prop'`)
- `dev/refutation_wip/H2PPunchInv4Excision.lean` (radial annulus homotopy equiv + closed excision; last probe `041-H2PPunchInv4Excision` had only 2 trivial lines left in `hleft`/`map_one_left`, and the entire `relHomologyPunchIso` compiled cleanly in 53s)
- `dev/refutation_wip/H2PPunchInv4.lean` (`Inv4` preservation via 6-line LES diagram chase + `singularHomologySigmaIso`; ready to probe once `Inv4Excision` builds)
- `dev/refutation_wip/H2PPunchOutput.lean` (`buildPunchedOutput O : PunchedOutputData O`; ready to probe)
- `dev/refutation_wip/H2PRefutation.lean` (compiled refutation of (b), (c), T1 at every `i : ℕ`; ready to probe)

## 6. Next steps and what the lead must decide

- **Next step (short follow-up, ~30–40 min)**: Move the 8 modules from `dev/refutation_wip/` back into a follow-up scope built on this accepted scope, fix the ~6 remaining trivial tactic lines in `H2PPunchInv3` and `H2PPunchInv4Excision`, probe/build all 8, and obtain the compiled `REFUTED` theorems for (b), (c), and T1.
- **What the lead must decide** (see `TRUTH.md` §4):
  1. Whether to adopt the compiled reduction + `faceMaps_on_jointR2` now and commission the 30-min follow-up to formally compile the 5-ball refutation from `dev/refutation_wip/`.
  2. How to repair the frozen H1/H2 contract consumed by `B2CStatementsR3b` (`B2S3R3b`, `B2S6R3b`, `B2S8R3b`, `B2R3b` all require `Pi1Data (Yplus i)` and `Pi1Data (Qplus i)`): either strengthen `H1Output`/`ImprovedEnds` to supply complementary-shell connectivity and face `Pi1Iso` (ruling out interior 5-ball cavities and non-π₁-injective faces), OR revise both H1 (no interior cavities) and layout R2 → R3 (actually attach the slabs to the chambers rather than taking a disjoint union).
