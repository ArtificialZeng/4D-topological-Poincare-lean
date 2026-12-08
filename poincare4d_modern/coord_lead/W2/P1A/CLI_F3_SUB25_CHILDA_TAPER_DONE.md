# `CLI_F3_SUB25_CHILDA_TAPER` — Completion & Formal Audit Report

- **Lane**: `CLI_F3_SUB25_CHILDA_TAPER` (exclusive Lean prefix `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_*.lean`)
- **Toolchain**: Lean `4.35.0` (`poincare4d_modern`)
- **Build Queue Compliance**: 100% of `lake build` and `lake env lean` invocations executed through `zsh ../tmp/lean_slot_exec.sh`
- **Exclusive Write Compliance**: ZERO modifications to `Inv2 = V0CanonicalInv2V3`, `V0_03*`, `Frontier_Swarm_*`, `R2B_*`, `Cdx25P1_*`, `CdxUltra25_*`, `CdxAstra25_*`, `Sub25Seal_*`, `lakefile.toml`, or any other file (`git diff --name-only` is empty).

---

## 1. Architecture Summary: Normal-Shrink-First 4D L-Taper Map (ZERO Vertical `τ`-Slab)

We constructed the explicit smooth 4D L-tapered model map `F_cap : Euc4 → Euc4` using a **normal-shrink-first-inside-collar** architecture that is **strictly stronger** than `R2B_09C`:

1. **Outer Collar Entry & Blend (`ChildATap_01A` → `01B` → `01C1` → `01C2` → `01C3` → `01C4`)**:
   - Shrinks the normal fiber from `childA_wIn` (`r ≥ 248/256`) down to constant width `σ_tiny` (`r ≤ 244/256`) **while still inside the collar transition image `childATap_H_entry`**, BEFORE blending radially to the product collar `childATap_P_tiny` on `[233/256, 236/256]`.
   - Proves global `ContDiffOn ℝ ∞`, radial/normal bounds, own-shell disjointness on `[236/256, 1)` (with exact `torusThickInvV` norm in `(1 + (15/16) ε_s, 1 + (25/16) ε_s)`), global 2D core injectivity (`childATap_Q_out_core_inj`), and full 4D `fderiv` bijectivity (`childATap_Q_out_bijective_fderiv`) across all three subzones (`(248/256, 1]` upper-triangular, `(236/256, 248/256]` lower-triangular, `[29/32, 236/256]` radial cone + compact collar perturbation bounds).
   - Instantiates directly on `cdx25p1_fixedBandTransition tr` (`Cdx25P1_16`), simultaneously matching and avoiding BOTH `cdxUltra25_bumpedPinchedA` (`CdxUltra25_17`) and `cdxUltra25_widePinchedA` (`CdxUltra25_26`) inside the fixed band `|torusThickInvV (tr.H q) 1| < 1/4` (`childATap_bumpedCaseA_outer_package`).
2. **Constant-`σ_tiny` Inner Taper & Gluing (`ChildATap_01` → `01D`)**:
   - `childATap_Fin` keeps fiber width constant at `σ_tiny` on ALL `{‖x‖ < 61/64}` (eliminating the fiber re-expansion annulus completely!), gluing pointwise identically with `childA_A_par ∘ childATap_Q_out` on `[29/32, 233/256]` and extending globally via `r2b_09c_exists_global_extension`.
   - Discharges `Z_body` clearance on `{19/32 < ‖x‖ < 1}` using **ONLY TWO zones**:
     - **Zone I (`19/32 < ‖x‖ ≤ 236/256`)**: ENTIRELY inside the `δ_cor`-thickened 3-leg `C`-curve corridor `r2bChildACCurve2D`.
     - **Zone II (`236/256 < ‖x‖ < 1`)**: outer radial-gap entry avoiding own shell.
   - Requires **ZERO vertical `τ`-slab clearance** (`hVerticalSlab_clear_body`), ZERO `δ_τ`, ZERO `η_ext`, and ZERO `R2BChildAEntryBundle`!
3. **Unconditional `k = 0` Concrete `ChildA` Closures (`ChildATap_02`)**:
   - Plugs directly into compiled `r2b_08c_childA_piece2_uncond` (`R2B_08C`) to prove literal `Nonempty (Extra05ESub25ChildAData Body)` (`k = 0`) on BOTH:
     - **`ChildATapShellSpec`** (standard `s2bShellPinched`, strictly weaker than `R2BSub25ChildAShellSpecV2`), and
     - **`ChildATapBumpedCaseASpec`** (bumped `cdxUltra25_bumpedPinchedA` and wide `cdxUltra25_widePinchedA` Case-A shells via `Cdx25P1_16`).
   - Exports `Sub25SealConcreteChildAFactory` instances for both families plus direct `Sub25Seal_01.sub25Seal_v3_of_concreteSpec` integration into literal untouched `V0Sub2_5_Stage2GropeResolution_V3`.

---

## 2. Honest Formal Obstruction & Scope Audit (Zero Overclaiming)

Verified formally in `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02A_ObstructionAudit4D.lean`:

1. **Unmodified `R2BChildAPiece1_ModelTaperMap` (`R2B_09A`) Is Formally Obstructed**:
   - **`childATap_obstruction_modelTaper_empty_of_cBound_lt_dt`**: For ANY `Spec : R2BSub25ChildAShellSpec Body`, any Case-A puncture `(x, j)` (`isRight = false`), and any `0 < δ_t` with `Spec.c_bound x j < δ_t`, we prove **`IsEmpty (R2BChildAModelTaperData Spec x j δ_t δ_w)`** by continuity of `‖euc4SndCLM (F_cap (u, 0))‖` across `‖u‖ = 19/32`.
   - Because unmodified `R2BSub25ChildAShellSpec` imposes no bound `δ_t_max ≤ c_bound` (and also omits collar smallness `ε_s + 4 ε_t0 ≤ cb.δ_H`, corridor alignment, and Case-A sign room `o_y ± ρ_y w 1 < 0`), literal unmodified `R2BChildAPiece1_ModelTaperMap` cannot be inhabited unconditionally without those margin fields.
   - Our **`ChildATapShellSpec`** supplies ONLY the minimal 5 normal-shrink-first margin inequalities (NO vertical `τ`-slab!) and closes `R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w` unconditionally (`childATap_piece1_modelTaper_of_shellSpec`).
2. **Unconstrained `Sub25SealOutCorBodyCert` (`sub25SealOutCorSpec`, V13 Slot #3) Scope Audit**:
   - `Sub25SealOutCorBodyCert Body` enforces only `hBody_union_cl`, `hBA_sub_Mopp`, `V_inj`, and `U_mer`, omitting longitude collar/corridor clearance and zero-linking conditions.
   - **`childATap_audit_outCor_childA_empty_of_coreRoom_projection`**: Proves that even WITH `Cert : Sub25SealOutCorBodyCert Body`, any degree-one `S¹`-retraction on the allowed core room `((cdx25p1_childCoreObstacle Body x)ᶜ ∪ Set.range ((Body.branch x).bA j).map) ∩ Set.range M_opp.disc.framing` forces `IsEmpty (Extra05ESub25ChildAData Body)`.
   - **`childATap_audit_outCor_childA_inter_even_and_zero_alg`**: Proves that EVERY `D : Extra05ESub25ChildAData Body` forces every intersection set `S = {p | (D.CA x j).disc.core p.1 = (sep.M_B1 m).disc.core p.2}` to be finite, have **even** cardinality (`Even (Nat.card S)`), and have **zero algebraic intersection sum** (`∑ p ∈ hFin.toFinset, sgn p = 0`), an algebraic linking invariant not constrained by `Sub25SealOutCorBodyCert`.
   - Accordingly, we claim unconditional `k = 0` concrete `ChildA` closure on **`childATapShellSpecFamily`** and **`childATapBumpedCaseASpecFamily`** (and NOT on arbitrary unconstrained `sub25SealOutCorSpec` bodies).

---

## 3. Delivered Modules, Line Counts (<600), & Fresh Post-Build SHA256s

All 10 files are strictly `< 600` lines (total `4586` lines, max `597` lines) and pass `lake build`, `lake env lean`, and comment-stripped banned-token scanning (`TOTAL_BANNED_HITS=0`):

| Module (`Poincare4DModern/Core/...`) | Lines | SHA256 |
| :--- | :---: | :--- |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01A_ScalarAndFiberProfiles4D.lean` | 597 | `5a50955fd6ce4df90199a99052d47a2a5f08ac101f81406148c37bbc6aba1a27` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01B_CollarCompactBounds4D.lean` | 521 | `8d6029c5625b62ce3731a84f2cfdad51893e882f8f8f8c69e8554508b4f4464b` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C1_OuterBlendAndShellDisj4D.lean` | 593 | `41b78379bb17452522301c964065e427f73b80d8921eaeacc18b365c560dd678` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C2_PhiBlendDerivAndCoreInj4D.lean` | 595 | `defb6127eb5b5f80b22f8220be060c187608e78a8082918a3a79a151c6bbe7ce` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C3_OuterFDerivBijAndBumped4D.lean` | 596 | `9909bd01cb2410b2560de7c5de197ec613fcbc7b5ae9e77be04bb2a2c046969c` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C4_BumpedCaseAOuter4D.lean` | 116 | `8c46de7a7cdccead20bf76d922ca0a80148046d96913e557e1847d1dacf903b0` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01_SmoothTaperMap4D.lean` | 402 | `0d9ef4ede8461acdfc79f4be2fad7fb367b083955607adf17f35cce97051d291` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01D_ModelTaperBuilder4D.lean` | 422 | `71023995e1fa3c925540746b627b459c484257cd8175ed036c45882a8f4005a2` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02A_ObstructionAudit4D.lean` | 208 | `e335d1822976aeed0d8ffbc5a80a72d6bf51362cdf8a0598deb628aaec1bb84b` |
| `BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02_CloseChildAPiece1_4D.lean` | 536 | `a8c335a9c8dc5a5e836928e3e60b05bf16f4c5ad336f93576ae1b645e5742397` |

---

## 4. Key Exported Declarations

- `Poincare4DModern.Core.childATap_Q_out_bijective_fderiv` (`ChildATap_01C3`)
- `Poincare4DModern.Core.childATap_bumpedCaseA_outer_package` (`ChildATap_01C4`)
- `Poincare4DModern.Core.ChildATapGluedMap` & `Poincare4DModern.Core.childATap_exists_glued_taper_map` (`ChildATap_01`)
- `Poincare4DModern.Core.childATap_modelTaperData_of_margins` (`ChildATap_01D`)
- `Poincare4DModern.Core.childATap_obstruction_modelTaper_empty_of_cBound_lt_dt` (`ChildATap_02A`)
- `Poincare4DModern.Core.childATap_audit_outCor_childA_empty_of_coreRoom_projection` (`ChildATap_02A`)
- `Poincare4DModern.Core.childATap_audit_outCor_childA_inter_even_and_zero_alg` (`ChildATap_02A`)
- `Poincare4DModern.Core.ChildATapShellSpec` & `Poincare4DModern.Core.childATap_piece1_modelTaper_of_shellSpec` (`ChildATap_02`)
- `Poincare4DModern.Core.childATap_sub25_childA_concrete_uncond` (`ChildATap_02`)
- `Poincare4DModern.Core.childATapShellSpecFamily` & `Poincare4DModern.Core.childATap_sub25Seal_concreteChildAFactory` (`ChildATap_02`)
- `Poincare4DModern.Core.ChildATapBumpedCaseASpec` & `Poincare4DModern.Core.childATap_sub25_childA_bumpedCaseA_uncond` (`ChildATap_02`)
- `Poincare4DModern.Core.childATapBumpedCaseASpecFamily` & `Poincare4DModern.Core.childATap_sub25Seal_concreteChildAFactory_bumpedCaseA` (`ChildATap_02`)
- `Poincare4DModern.Core.childATap_sub25Seal_v3_of_body_and_childB_with_bumpedCaseA` (`ChildATap_02`)

---

## 5. Verification Gate & Verbatim `#print axioms` Output

- **Final `lake build`**:
  `zsh ../tmp/lean_slot_exec.sh env PATH=".../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02_CloseChildAPiece1_4D`
  → **`exit 0` (`Build completed successfully (4235 jobs).`)**, zero target warnings.
- **Comment-stripped banned-token scan** (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `sorryAx`): **`TOTAL_BANNED_HITS=0`**.
- **Queued `lake env lean` across all 10 files (`exit 0`, zero target warnings)**:

```text
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01A_ScalarAndFiberProfiles4D.lean ===
'Poincare4DModern.Core.contDiff_childATap_tProf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.deriv_childATap_tProf_r_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_wShrink_norm_lt_15_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_A_par_snd_wShrink' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_unit_rot_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01B_CollarCompactBounds4D.lean ===
'Poincare4DModern.Core.contDiffOn_childATap_H_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_exists_collar_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C1_OuterBlendAndShellDisj4D.lean ===
'Poincare4DModern.Core.contDiffOn_childATap_Q_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_Q_out_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_Q_out_shell_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C2_PhiBlendDerivAndCoreInj4D.lean ===
'Poincare4DModern.Core.childATap_PhiBlend_deriv_r_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_Q_out_core_norm_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_Q_out_core_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C3_OuterFDerivBijAndBumped4D.lean ===
'Poincare4DModern.Core.childATap_Q_out_bijective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01C4_BumpedCaseAOuter4D.lean ===
'Poincare4DModern.Core.childATap_bumpedCaseA_outer_package' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01_SmoothTaperMap4D.lean ===
'Poincare4DModern.Core.contDiffOn_childATap_Fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_Fin_bijective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_A_par_snd_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_Fin_eq_A_par_Q_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_exists_glued_taper_map' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01D_ModelTaperBuilder4D.lean ===
'Poincare4DModern.Core.childATap_modelTaperData_of_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02A_ObstructionAudit4D.lean ===
'Poincare4DModern.Core.childATap_obstruction_modelTaper_empty_of_cBound_lt_dt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_audit_outCor_childA_empty_of_coreRoom_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_audit_outCor_childA_inter_even_and_zero_alg' depends on axioms: [propext, Classical.choice, Quot.sound]
=== CHECK Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02_CloseChildAPiece1_4D.lean ===
'Poincare4DModern.Core.childATap_piece1_modelTaper_of_shellSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_sub25_childA_concrete_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_sub25Seal_concreteChildAFactory' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_sub25_childA_bumpedCaseA_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_sub25Seal_concreteChildAFactory_bumpedCaseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.childATap_sub25Seal_v3_of_body_and_childB_with_bumpedCaseA' depends on axioms: [propext, Classical.choice, Quot.sound]
=== ALL_10_PASSED ===
```

ATOMIC_CLOSED (superseded by verified Sub24Prot_03B_CloseHP1A_4D / ChildALead_03_CloseV15Slot3_4D)
