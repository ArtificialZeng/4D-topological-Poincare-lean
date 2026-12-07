# AGY #58 Adversarial Attack Report: Refutation of `SwarmW12WhitneyDualDisjointHyp`

**Date**: 2026-12-06  
**Owner**: AGY #58 (`gemini-4-neon-xhigh`)  
**Target**: `Poincare4DModern.Core.SwarmW12WhitneyDualDisjointHyp` (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_Final4D.lean:179-188`)  
**Verdict**: **REFUTED UNCONDITIONALLY** — primary goal achieved in full:

```lean
theorem Poincare4DModern.Core.swarmW12_not_whitneyDualDisjointHyp :
    ¬ Poincare4DModern.Core.SwarmW12WhitneyDualDisjointHyp
```

- **Build**: `lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj4D` → `exit=0`, `0` errors, `0` local warnings across all 7 modules.
- **Root Kernel Gates**: **3/3 PASSED** (`sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`, axioms strictly `[propext, Quot.sound, Classical.choice]`).
- **Write Domain**: Strictly restricted to `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj*.lean` (every file `< 800` lines) and this report; `git diff --name-only` is empty (`0` frozen or tracked files modified).

---

## 1. Mathematical Obstruction & Counterexample Architecture

`SwarmW12WhitneyDualDisjointHyp` asserts that for *every* `(η_fill, M, r, K, ι, P, A)` where `P` is a `TwoScaleGenuineSmoothCInfDETInput` and `A` is a `Stage3CassonGeometricData P _`, there exists `B : SwarmW12PreparedStage3Bundle η_fill P A` whose Whitney disc cores `Set.range (B.S3.S.whitney l).core` are disjoint from *all* dual sphere cores `Set.range (A.G i).core`.

### Why `Fin 2` Can Escape, While `Fin 3` Forces Linking Unconditionally
- With only 2 discs `(F 0, F 1)` and 2 dual spheres `(G 0, G 1)` in `ℝ⁴`, a Whitney arc on `F 0 \ {q_0}` can wind around the transverse hit `q_0 = F 0 ∩ G 0` to adjust its linking number with `G 0` to `0` (and similarly on `F 1` for `G 1`).
- With **3 discs** `(F 0, F 1, F 2)` and **3 dual spheres** `(G 0, G 1, G 2)` on `M = Euc4`, `r = shellControlAt 250`, `K = ∅`:
  1. `F 0 = witnessDisc0` (`(u₀, u₁, 0, 0)`) and `F 1 = witnessDisc1` (`(u₀, u₁, u₁² - 1/4, u₀)`) intersect transversely at the two opposite-sign double points `xPosEuc4 = (0, -1/2)` (`+1`) and `xNegEuc4 = (0, +1/2)` (`-1`), with small round dual spheres `G 0, G 1` meeting `F 0, F 1` transversely at `(1/2, 0)` with sign `+1`.
  2. `G 2` is the round 2-sphere of radius `999/10` in the hyperplane `{x₁ = 1/4}` centered at `(0, 1/4, -100, 0)` (with normal tube radius `1/32768`), pierced transversely at a single point `(0, 1/4, -1999/10, 0)` with sign `+1` by the flat disc `F 2 = atkDisc2`, which stays strictly in `{x₂ ≤ -199}` and is completely disjoint from `F 0, F 1, G 0, G 1`.
  3. The polynomial linking map `swarmW12LinkMap : Euc4 → ℂ`,
     `swarmW12LinkMap x = ⟨x 0 ^ 2 + (x 2 + 100) ^ 2 + x 3 ^ 2 - (999 / 10) ^ 2, x 1 - 1 / 4⟩`,
     vanishes **precisely** on `Set.range (A.G 2).core`.
  4. On `F 0 = witnessDisc0.core`, `Re(swarmW12LinkMap) ≥ 100² - 99.9² > 0` everywhere (strict right half-plane). On `F 1 = witnessDisc1.core`, whenever `Im = 0` (`x₁ = 1/4`), `Re ≤ 2 + 99.8125² - 99.9² < 0` (avoids `[0, ∞)`). Meanwhile `xPosEuc4` has `Im = -3/4 < 0` and `xNegEuc4` has `Im = +1/4 > 0`.
  5. By elementary discrete winding number invariance in `ℂ \ {0}` (using `Complex.arg` cocycle telescoping on `[0, 1]²`, no singular homology machinery needed), *every* continuous nullhomotopy of *any* Whitney circle on `F 0 ∪ F 1` joining `xPosEuc4` and `xNegEuc4` must hit `swarmW12LinkMap = 0`, i.e., `Set.range (A.G 2).core` (`swarmW12_model_whitney_disc_hits_linking_sphere`).

### Exact Collar-to-Whitney-Circle Transfer on `SwarmW12PreparedStage3Bundle`
Given any `B : SwarmW12PreparedStage3Bundle η_fill P A`:
- The non-empty double-point set `F 0 ∩ F 1 = {xPosEuc4, xNegEuc4}` forces a Stage 3 pair `k : B.S3.S.κ` pairing `(0, 1)` (or `(1, 0)`) at `{xPosEuc4, xNegEuc4}` (since `F 2` is injective and disjoint from `F 0, F 1`).
- On `∂D²`, `(B.S3.S.whitney k).core` equals `Φ_col k (topTwistDiffeo m (mkEuc4 0 (close2Psi2 r_e ((1/8) • u) 0) (close2Psi2 r_e ((1/8) • u) 1) 0))`.
- Radially expanding from `1/8` to the parabolic-lens boundary `close2RhoLens (Real.sin θ)` stays in `{‖w‖ ≥ 1/8 ≥ 3/128}`, so its image under `close2Psi2 r_e` lies in `Metric.thickening r_e parabLensBdry4D`, hence under `Φ_col k ∘ topTwistDiffeo m` stays inside `interior (B.setup.C.F.N k)` which is disjoint from `⋃ i, Set.range (A.G i).core` (`N_avoid`).
- On the outer boundary of the radial collar, the image lands on `parabSheetF ∪ parabSheetG` (fixed pointwise by `topTwistDiffeo m`), mapping the two halves into `F 0` and `F 1` and the two corners `(±√(1/2), -1/2)` to `{xPosEuc4, xNegEuc4}`.
- Gluing this collar homotopy to `(B.S3.S.whitney k).core` produces a continuous nullhomotopy of a Whitney circle on `F 0 ∪ F 1` avoiding `A.G 2`, contradicting `swarmW12_model_whitney_disc_hits_linking_sphere` (`swarmW12_no_dualDisjoint_bundle_of_linking_model`).

---

## 2. Impact on Frontier #2 Gap Ledger

- `SwarmW12WhitneyDualDisjointHyp` is **formally false** (`¬ SwarmW12WhitneyDualDisjointHyp`).
- Therefore, **no** construction can discharge the frozen `P1AWhitneyCompletionHyp_v4_canon` by proving `SwarmW12WhitneyDualDisjointHyp` via `swarmW12_p1aWhitneyCompletionHyp_v4_canon_of_whitneyDualDisjoint`.
- Any unconditional Stage 4 completion of the Disk Embedding Theorem must genuinely handle non-empty `W_l ∩ A.G i` intersections — e.g. via the symmetric contraction / `v5` interface (`SwarmW12WhitneyCompletionHyp_v5`, already proved unconditionally in `SwarmWhitney12_ThinFToSeal_Final4D.lean`) rather than demanding globally dual-sphere-disjoint Whitney discs.

---

## 3. Module Inventory, Line Counts & SHA-256 Hashes

All files live under `Poincare4DModern/Core/` with prefix `BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj`:

| Module Suffix | Lines | Source SHA-256 | Role |
| :--- | ---: | :--- | :--- |
| `_Winding4D.lean` | 602 | `c823e254196f3aba3504d0c95e28415b8b5d5f13efdaccc4b86abc9f4d6fa960` | Discrete `Complex.arg` winding obstruction, `swarmW12LinkMap`, and standalone 4D linking counterexample `swarmW12_model_whitney_disc_hits_linking_sphere` |
| `_Bundle4D.lean` | 677 | `b51c9616f6097ca0f281242ab43d25918aa1e30da3e1d54556c95cbc2220e72e` | Collar-to-Whitney-circle radial homotopy and bundle obstruction `swarmW12_no_dualDisjoint_bundle_of_linking_model` |
| `_Model1_4D.lean` | 773 | `5195b6fdc2aa7f28a6a6865df97515cc4977f4bf07abb87d8acb5e02c574832c` | `Fin 3` framed discs `atkDisc`, dual spheres `atkDual`, smooth immersion certificates, `atkDual2_range_core_eq`, and `ball 250` containment |
| `_Model2A_4D.lean` | 528 | `2beddad4150e03383d9cb3d74952c3dc342b7a6099b9767386e03ea415f96a3f` | Pairwise boundary/disc/dual disjointness and exact unique diagonal intersections `atk_diag_unique` |
| `_Model2B_4D.lean` | 404 | `d512f7d696da0767429a1f781e5c3a9c4309b1a0fcde04af747de82a51207186` | Exact orientation signs (`atk_diag_sign_eq_one`, `atk_disc0_disc1_signs`) and `SmoothTransverseChart` construction (`atk_exists_diagChart`) |
| `_Model2C_4D.lean` | 436 | `58ffa8b7b5516f59ce34fc09c88d17de0f9238bf2b46449f1b69766996b85dd2` | Universal two-scale complement `1`-connectedness `atk_one_connected_compl_all` via codim-3 circle-tube avoidance |
| `4D.lean` | 327 | `f771496a7df015d07e893b503100dc3991ef0f520b06a4ba66284be6e86304c3` | Assembles `atkDETInput`, `atkCassonData`, and proves `swarmW12_not_whitneyDualDisjointHyp` |

---

## 4. Verification & Root Kernel Gate Output

### Single-Target Build & Warning Audit
```text
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj4D
Build completed successfully (3883 jobs).  # exit=0, 0 errors, 0 local warnings
```

### Root Kernel Gates (`coord_lead/tools/gate_file.sh`)
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj4D.lean 20:28:22Z sha256=f771496a7df015d07e893b503100dc3991ef0f520b06a4ba66284be6e86304c3
WALK root=Poincare4DModern.Core.swarmW12_not_whitneyDualDisjointHyp visited=54077
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmW12_not_whitneyDualDisjointHyp : ¬Poincare4DModern.Core.SwarmW12WhitneyDualDisjointHyp
exit=0 20:28:37Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Winding4D.lean 20:28:22Z sha256=c823e254196f3aba3504d0c95e28415b8b5d5f13efdaccc4b86abc9f4d6fa960
WALK root=Poincare4DModern.Core.swarmW12_model_whitney_disc_hits_linking_sphere visited=34494
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 20:28:29Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Bundle4D.lean 20:28:22Z sha256=b51c9616f6097ca0f281242ab43d25918aa1e30da3e1d54556c95cbc2220e72e
WALK root=Poincare4DModern.Core.swarmW12_no_dualDisjoint_bundle_of_linking_model visited=52281
WALK axioms=[Quot.sound, propext, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 20:28:41Z
```

### Hygiene & Write-Domain Scan
- Comment-stripped scan across all 7 files for `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `opaque`, `instance`: **0 matches**.
- Only `set_option` directives: `set_option autoImplicit false` and scoped `set_option maxHeartbeats 800000 in`.
- `git diff --name-only`: empty (`0` tracked/frozen files touched).
