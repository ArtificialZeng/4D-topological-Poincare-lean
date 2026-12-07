# AGY #71 — Adversarial Audit Report: Universal-Form M3 (`SwarmV5FinalM3Sublemmas_A1` & `SwarmV5FinalM3Thinned28_A1`)

- **Directive**: `coord_lead/W2/CLAUDE_LEAD_MSG_08.md` §3 Step 4
- **Frozen Spec Under Audit**: Amendment **A1** `SwarmV5FinalM2_A1` (37 fields, `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalA1_01_SpecAndM44D.lean`; unconditional witness `swarmV5Final_exists_base_m1_and_m2_A1`, `visited=60,706`, **NOT modified**)
- **Target Structures**:
  - 17-field `SwarmV5FinalM3Sublemmas_A1` (`SwarmV5FinalA1_02_M3BridgeA14D.lean:737-782`)
  - Thinned 28+2 assembly `SwarmV5FinalM3Thinned28_A1` (`A1_02:410-458`) + `SwarmV5FinalM3DistinctPairFill` (`A1_02:460-482`) + `SwarmV5FinalM3SelfPairFill` (`A1_02:485-506`) -> `SwarmV5TubedCapsPackage m2.S3'` via `swarmV5FinalM3_A1_of_thinned` (`A1_02:875`)
- **Compiled & Locally Gated Audit File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3Attack_01_Audit4D.lean` (569 lines, single-target build 3.3s, 0 warnings, 0 existing `.olean`s rebuilt)
- **Audit File SHA-256**: `eee2125b289427bb82de6b81bcc65893c9d07f5c4f788aa77332823c0d9036bc`
- **Audit Date (UTC / GMT+8)**: `2026-12-07 02:30Z` (`10:30 GMT+8`)

---

## 1. Executive Verdict

1. **Universal `SwarmV5FinalM3ThinnedHyp_A1` & `SwarmV5FinalM3Hyp_A1` (`∀ fb pre (m2 : SwarmV5FinalM2_A1 fb pre)`)**: **未发现反例 (None found).** All 37 frozen Amendment A1 fields suffice end-to-end without requiring any `Extra fb pre m2` on the witness `m2` (provided the M3 pipeline uses `SwarmV5FinalM3Thinned28_A1` + post-piping normal-fiber thinning + `03B_SegmentDodging2D` + `04A_FillUpgrade4D`).
2. **Literal 17-field `SwarmV5FinalM3Sublemmas_A1` — Unconditional Method Obstruction on Field #9 (`D_cap_cases`, `A1_02:761`)**:
   - Pointwise `D_cap_cases` forces the open modified locus `E := {p | Df p ≠ Uf p}` to satisfy `Df '' closure E ⊆ K_bad` and `Uf '' frontier E ⊆ K_bad` (`K_bad := ⋃ l ∈ hitIdx k b, range (W' l).framing ∪ range (sym l).sphere.framing`).
   - We prove **unconditionally** that **both** strict normal-fiber thinning (`Df (x, w) = Uf (x, μ • w)`, `0 ≤ μ < 1`, at any `x` with `U.core x ∉ K_bad`) **and** non-identity 2D segment-dodging (`Df (x, 0) = U.core y`, `0 < dist y x < δ`, at any `x` with `U.core x ∉ K_bad`) **violate `D_cap_cases`**.
   - **Honesty boundary**: We do **NOT** claim `IsEmpty (SwarmV5FinalM3Sublemmas_A1 fb pre m2)` — exotic non-thinning/non-dodging constructions confined inside `K_bad` are not ruled out. This is a strict, compiled **method obstruction** against populating literal `Sublemmas_A1` via `swarmV5Seal_central_thin_avoid_closed` (`03B2:145`), `swarmV5FinalM3_local_fiber_thin` (`04B2a0:102`), or `03B_SegmentDodging2D`.
   - **Recommended resolution (already compiled in `A1_02`)**: Target **`SwarmV5FinalM3Thinned28_A1`** (`D_cap_inner_sub` at `A1_02:434` + `D_cap_inner_core_sub` at `A1_02:439`), which directly accommodates both normal-fiber thinning and inner `ball 0 (1/2)` reparameterizations and still closes M4 universally via `swarmV5Final_m4_A1_of_M3thinned` (`A1_05:108`). No witness-form weakening or amendment to `SwarmV5FinalM2_A1` is needed.
3. **Un-thinned `gSphere.framing` hits `(m2.W' l).core` (Field #14 `cap_whitney_clear`)**:
   - Proved **unconditionally**: whenever `‖(plan.vOff l h).1‖ ≤ plan.ρPush l h` (including `A1_06B:345`, where `ρPush = 1/2` and `‖vOff‖ < 1/4`), `pre.sym_q l ∈ Set.range (plan.gSphere l h).framing ∩ Set.range (m2.W' l).core`. Thus `cap_whitney_clear` **cannot** be inferred from `m2.sym_hit_unique` without post-piping fiber thinning (`central_thin`) or fiber-radius shrinking.
4. **Un-dodged (`ψ = id`) Clause-6 fillings (Fields #16–#17 `distinct_pair_fill` / `self_pair_fill`)**:
   - Because `W'_avoid_U_M_par_segs` / `W'_avoid_U_sym_segs` is omitted from `SwarmV5FinalM2_A1`, if a `U ∩ W'` hit `x_W` lies on `closedD2SegPath y₁ y₂`, then `cap_whitney_clear` forbids `D_cap.core = U.core` along that segment (**conditional theorem** `hit_on_sym_seg_blocks_undodged_eq`).
   - With `03B_SegmentDodging2D` (`ψ ≠ id`) + `04A_FillUpgrade4D` on `Thinned28_A1`, **no `Extra` property is needed** (certified universally by `dodge_diffeo_04A_ready`).
   - *Only if* an M3 implementation chose to avoid `03B` dodging (`ψ = id`), it would switch to `SwarmV5FinalM3WitnessHyp_A1` (`swarmV5Final_m3Witness_A1_of_extra`) with optional witness `Extra := W'_avoid_U_sym_segs` (not yet proved in `04A_Stage2CrossGeneric4D.lean:205-235`, which only avoids `swarmV5FinalUSegSet`, but addable to Stage 2 Step 2.0 via `swarmV5FinalM2_disc_avoid_finite_curves_fixCompact` since `st1.symFam` and `hstab_spec` are fixed prior to `st2` in `A1_04:779-784`).

---

## 2. Complete 17-Row Field Table (`SwarmV5FinalM3Sublemmas_A1`, `A1_02:737-782`)

| # | Field (`A1_02` line) | Group | Universal Status | Extra Property Needed on Witness `m2` | Evidence / Compiled Theorem |
|---:|---|---|---|---|---|
| 1 | `D_capA` (`L741`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | Framed disc boundary matches `fb.U.meridianA_tubed k` (`A1_02:741-744`); piped caps constructed via `04B2a_ConfinedPipeStep4D` + `A1_06B_M3GlobalVoronoiArcsA14D` (compiled). |
| 2 | `D_capB` (`L745`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | Symmetric to `D_capA` for `basisB` (`A1_02:745-748`). |
| 3 | `D_capA_bij` (`L749`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | `fderiv` bijectivity preserved by ambient diffeomorphisms, smooth piping glues (`04B2a`), inner diffeomorphism `ψ` (`03B:93`), and radial normal-fiber thinning (`03B2:145`, `04B2a0:102`). |
| 4 | `D_capB_bij` (`L751`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | Symmetric to `D_capA_bij` (`A1_02:751-752`). |
| 5 | `pipeSet` (`L753`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | Finite union of tubular neighborhoods of Voronoi guiding arcs on `(m2.W' l).framing` from `A1_06B` (`swarmV5FinalM3_A1_exists_global_arc_plan`). |
| 6 | `hitIdx` (`L754`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | Set of `l` meeting `U(k, b).framing`; automatically finite by compactness + `m2.hW'_lf` — compiled **`swarmV5FinalM3Attack_hitIdx_finite`** (`Audit4D:98`, `visited=51914`). |
| 7 | `hitIdx_meets` (`L755`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | Tautological from defining `hitIdx k b := {l | (range U.framing ∩ range (W' l).framing).Nonempty}` (`A1_02:755-757`). |
| 8 | `D_cap_outer_eq` (`L758`) | M3.1 | **PROVABLE / 未发现反例 (None found)** | None | `m2.cap_whitney_hit_lt_half` (`A1_01:529`) and `cap_whitney_hit_lt_band` (`A1_01:545`) confine all `U ∩ W'` hits strictly inside `ball 0 (1/2)`; `ψ = id` on `‖u‖ ≥ 1/2` (`dodge_diffeo_04A_ready`, `Audit4D:511`); `central_thin` acts on `‖p.1‖ < 1/2`. |
| 9 | `D_cap_cases` (`L761`) | M3.1 | **CONDITIONAL GAP / METHOD OBSTRUCTION** on literal `Sublemmas_A1` (**not** an `IsEmpty` proof); **PROVABLE / 未发现反例** once replaced by `Thinned28_A1.{D_cap_inner_sub, D_cap_inner_core_sub}` (`A1_02:434-442`) | None (use `SwarmV5FinalM3Thinned28_A1` instead of literal `Sublemmas_A1`) | Pointwise `Df p = Uf p ∨ Df p ∈ pipeSet ∪ sym` is **unconditionally violated** by (a) strict normal-fiber thinning (`0 ≤ μ < 1`) and (b) non-identity 2D segment-dodging (`0 < dist y x < δ`) at any `x` with `U.core x ∉ K_bad`. Compiled **`swarmV5FinalM3Attack_D_cap_cases_frontier_subset`** (`L128`, `visited=51939`), **`strict_fiber_thin_violates_D_cap_cases`** (`L192`, `visited=51922`), **`dodge_diffeo_violates_D_cap_cases`** (`L263`, `visited=51922`). |
| 10 | `pipeSet_sub_W'` (`L766`) | M3.2 | **PROVABLE / 未发现反例 (None found)** | None | Every guiding-arc tube lies inside `range (m2.W' l).framing` for `l ∈ hitIdx k b` (`A1_06B`, `04B2a`). |
| 11 | `pipeSet_avoid_bodyPunc` (`L767`) | M3.2 | **PROVABLE / 未发现反例 (None found)** | None | Own `body ∪ punc` preimage lies inside a single embedded closed 2-disc `D_body ⊆ ball 0 (7/16)` (`A1_06A_M3BodyDiscA14D` `exists_body_embeddedDisc`, compiled), whose complement is an open annulus; foreign `body ∪ punc` avoided via `m2.hW'_foreign_bodyPunc`; compiled `A1_06B` plan avoids both universally. Combined with #10 & #12 -> full `bodyObstacle_v4` clearance via **`swarmV5FinalM3Attack_pipeSet_avoid_bodyObs`** (`L377`, `visited=51908`). |
| 12 | `pipeSet_avoid_collar` (`L770`) | M3.2 | **PROVABLE / 未发现反例 (None found)** | None | Own collar avoided via `A1_02:171` (`hW'_central_collar` + `inner_match` + `hW'_band_self_avoid`), foreign collar via `m2.hW'_foreign_collar`; exported directly by compiled `A1_06B:396`. |
| 13 | `pipeSet_avoid_outer_meridian` (`L772`) | M3.2 | **PROVABLE / 未发现反例 (None found)** | None | Follows universally from `m2.hW'_outer_meridian_disj` on `ball 0 (7/16)`; exported directly by compiled `A1_06B:463`. |
| 14 | `cap_whitney_clear` (`L774`) | M3.3 | **PROVABLE via fiber thinning on `Thinned28_A1` / 未发现反例 (None found)** (fails for un-thinned `gSphere.framing`!) | None | Single parallel copy core hits `(W' l).core` uniquely at `(xe, u_g)` (`Pushoffs4D:196` + `m2.sym_hit_unique` + `(m2.sym l).regular` + `m2.sym_avoid_collar`); inner cap omits `u_g` (`swarmW10_stereoAtInv_ne_pole`). **Un-thinned** `gSphere.framing` hits `pre.sym_q l` unconditionally: compiled **`swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'`** (`L311`, `visited=51966`). Cleared universally by `central_thin` (`03B2:145`) + `m2.hW'_outer_meridian_disj`. |
| 15 | `cap_transverse` (`L777`) | M3.3 | **PROVABLE / 未发现反例 (None found)** | None | 3x3 zone decomposition (outer/tube/inner): tube-to-anything core hits are empty by `04B2a` Voronoi separation + `m2.W'_avoid_U_segs` + `sym_off_diag`; outer-outer inherits from `fb.U`; outer-inner & inner-inner inherit from pushoff stability (`SwarmWhitney10A:2130-2432`, `m2.sym_transverse_U`, `m2.sym_transverse_sym`) + `swarmW12_inner_cap_transverseSign_factor` (`Pushoffs4D:1946`). |
| 16 | `distinct_pair_fill` (`L781`) | M3.4 | **PROVABLE via `03B`+`04A` on `Thinned28_A1` / 未发现反例 (None found)** (*conditional gap only if un-dodged `ψ = id`!*) | None with `03B` dodging; optional `W'_avoid_U_sym_segs` only if forcing `ψ = id` | `U ∩ U` segments lie in compact `swarmV5FinalUSegSet` (`02A:313-323`, `M3_01:257`), avoided by `m2.W'_avoid_U_segs`. `U ∩ sym` segments handled universally by `03B` + `04A:469` (`visited=30,235`); `sym ∩ sym` by `04A:770` (`visited=30,398`). Certified by **`dodge_diffeo_04A_ready`** (`L497`, `visited=51857`), **`U_cap_small_fineFill`** (`L397`, `visited=51817`), **`isClosed_bodyObstacle_v4`** (`L409`, `visited=51824`), **`sym_self_pushoff_stability`** (`L419`, `visited=52882`). Un-dodged failure: **`hit_on_sym_seg_blocks_undodged_eq`** (`L343`, `visited=51908`). |
| 17 | `self_pair_fill` (`L782`) | M3.4 | **PROVABLE via `03B`+`04A` on `Thinned28_A1` / 未发现反例 (None found)** (*conditional gap only if un-dodged `ψ = id`!*) | None with `03B` dodging; optional `W'_avoid_U_sym_segs` only if forcing `ψ = id` | Same `03B`+`04A` path as #16. Diagonal `k = l` (`v₁ ≠ v₂` distinct parallel copies of the same `m2.sym l`, plus `v₁ = v₂` off-diagonal) has zero diagonal intersections because `e(ν(sym l)) = 0` (`CInfFramedSphere` is locally injective on `S² × D²`, `SmoothFramedDET:46`), and `inv` never swaps `(u, v) ↦ (v, u)` in dim 4: compiled **`sym_self_pushoff_stability`** (`L419`, `visited=52882`) + **`sym_sym_inv_no_swap`** (`L457`, `visited=52114`). |

---

## 3. Deep-Dive on the 4 Priority Attack Targets

### Target 1: `cap_whitney_clear` (#14) & `final_cap_whitney_clear`
- **Can un-thinned `(m2.sym l).sphere.framing` (`w ≠ 0` parallel copy) hit `(m2.W' l).core`?**
  - **YES, unconditionally!** `swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'` (`Audit4D:311`) exhibits the explicit point `(symHitPole, -(ρPush⁻¹) • vOff)` mapping to `(m2.sym l).sphere.core symHitPole = pre.sym_q l ∈ Set.range (m2.W' l).core` whenever `‖(plan.vOff l h).1‖ ≤ plan.ρPush l h` (in `A1_06B:345`, `ρPush = 1/2` and `‖vOff‖ < 1/4`).
- **Does a single parallel copy core (`parallelPushoff vOff`) stay clear after puncturing at the hit?**
  - **YES, universally.** `swarmW12_disc_sphere_constPushoff_unique_near` (`Pushoffs4D:196`) + `m2.sym_hit_unique` + `(m2.sym l).regular` + `m2.sym_avoid_collar` give a unique intersection `(xe, u_g)` between `parallelPushoff vOff` and `(m2.W' l).core`; the excised inner cap `stereoAtInv` strictly omits `u_g` (`swarmW10_stereoAtInv_ne_pole`).
- **Full framing clearance & inner-cap checks**:
  - `pre.U_cap_avoid_sym_q` clears `U` inner cap from `x_sym` (`sym_q l`).
  - `m2.W'_dp` is finite (`A1_02:265`), and `A1_06B` keeps guiding arcs + tubes off `W'` double points (`cap_avoid_W'_dp`).
  - Post-piping `swarmV5Seal_central_thin_avoid_closed` (`03B2:145`) on `{‖p.1‖ < 1/2}` shrinks the normal fibers strictly away from the closed set `⋃ l, range (m2.W' l).core` (locally finite by `m2.hW'_lf`), while `‖p.1‖ ≥ 1/2` is already cleared by `m2.hW'_outer_meridian_disj`.
  - **Crucial interaction with Field #9**: This mandatory fiber thinning violates literal `Sublemmas_A1.D_cap_cases` (`strict_fiber_thin_violates_D_cap_cases`, `Audit4D:192`), which is why M3 must land on `SwarmV5FinalM3Thinned28_A1`.

### Target 2: `pipeSet_avoid_*` (#10–#13) & Guiding-Arc Separation in `OpenD2`
- Exact four fields in `Sublemmas_A1` (`A1_02:766-773`): `pipeSet_sub_W'`, `pipeSet_avoid_bodyPunc`, `pipeSet_avoid_collar`, `pipeSet_avoid_outer_meridian`.
- Fields #10–#12 + `(m2.W' l).disjoint_K` unconditionally give `Disjoint pipeSet fb.B.S3.pkg.bodyObstacle_v4` (`swarmV5FinalM3Attack_pipeSet_avoid_bodyObs`, `Audit4D:377`).
- **Can `y` (`U ∩ W' l` hit) and `x_sym' l` be separated inside `ball 0 (7/16)` by the preimage of `bodyObstacle_v4`?**
  - **NO — already closed universally in compiled `A1_06A` + `A1_06B`!**
  - Own `thickening_l ∪ puncture_l` preimage sits inside a single smoothly embedded closed 2-disc `D_body ⊆ ball 0 (7/16)` (`A1_06A_M3BodyDiscA14D`, `swarmV5FinalM3_A1_exists_body_embeddedDisc`), so `ball 0 (7/16) \ D_body` is topologically an open annulus and cannot separate points.
  - `x_sym' ∉ D_body` via `m2.hW'_bodyDisc_eq`; hit centers `a i ∉ D_body` via `fb.U_avoid_whitney_in_chart`; `W'_dp` is finite (`A1_02:265`); `a i` are pairwise distinct via `m2.W'_avoid_U_segs` + `U_dp_mem_segSet`; pushoff landing points `b i` are pairwise distinct via `sphere_framing_uniform_local_inj`.
  - `outerCollar` cleared via `A1_02:171` (`hW'_central_collar` + `inner_match` + `hW'_band_self_avoid` + `hW'_foreign_collar`); foreign `body ∪ punc` via `m2.hW'_foreign_bodyPunc`; outer meridian via `m2.hW'_outer_meridian_disj`.

### Target 3: `distinct_pair_fill` (#16) & `self_pair_fill` (#17)
- **Omitted `W'_avoid_U_M_par_segs` / `W'_avoid_U_sym_segs`**:
  - Under un-dodged `ψ = id`, a hit `x_W ∈ range (closedD2SegPath y₁ y₂)` directly breaks `D_cap.core = U.core` along the segment (`hit_on_sym_seg_blocks_undodged_eq`, `Audit4D:343`).
  - Under `03B_SegmentDodging2D` (`swarmV5FinalM3_exists_dodge_diffeo`, `03B:93`), BOTH `X i ∈ seg(y₁, y₂)` and degenerate `y₁ = y₂` (`03B:36-42`) are handled universally. `dodge_diffeo_04A_ready` (`Audit4D:497`) certifies the induced `ψD : C(ClosedD2, ClosedD2)` satisfies `04A:523` (`hψ_case`) and `Disjoint (U.core '' W_dodge) bodyObstacle_v4` (using `A1_02:358` `hit_avoid_bodyObs` + `isClosed_bodyObstacle_v4`).
  - `U ∩ U` segments live in compact `swarmV5FinalUSegSet` (`02A:313-323`, covering both orientations `(k,b)≠(l,b')` and `(l,b')≠(k,b)` plus `self_pair_fill`; compact by `M3_01:257`), disjoint from `U ∩ W'` by `m2.W'_avoid_U_segs`. Choosing `ρ i < infDist (X i) (USegSet k b)` keeps `ψ = id` on `USegSet`, reusing `fb.U.{distinct,self}_pair_fill` verbatim.
  - **Quantifier order is non-circular**: `invU / invS -> (X, ρ) -> ψ -> d_dodge -> (δ_pt, δ_v, ε_tol, δ_pole) -> plan -> pipe_single_cap` (remembering to symmetrize `δ_pole l` and `ε_tol l` over `l' ∈ finS l`).
- **Sign consistency across charts, sphere flips, and pushoffs**:
  - `sphereLocalParam4D` (`TwoScaleDETInterface4D:471`) uses the holomorphic transition `z ↦ 1/z` across `z = 0`, so orientation is globally consistent (no `northPoleS2` jump).
  - `swarmW12_inner_cap_transverseSign_factor` (`Pushoffs4D:1946`, via `swarmW12_stereoAtInv_sign_const`, `SphereReparam4D:632`) multiplies signs on each inner cap `I_h` by a constant `σ_h ∈ {+1, -1}` independent of `x` (including `flip_b h₁ ≠ flip_b h₂`, since each block `I_{h1} × I_{h2}` gets constant factor `σ₁ * σ₂`).
  - `manifoldTransverseSign4D_swap` is `+1` in dimension 4 (`(-1)^{2*2} = +1`).
- **Control-diameter chaining arithmetic (`chainControlRadius`)**:
  - **3 links, NOT 4!** In `04A:469` & `04A:770` (Claude-gated: `visited=30,235` / `30,398`), `hasControlDiameter_star_union` (`ControlRadiusArithmetic:264`) uses center `range D₀` (at `swarmW12FineFillRadius η_fill = chainControlRadius η_fill 3 _`) and 4 petals each directly intersecting `D₀`. In `upgrade_sym_disc_fill`, the 2-stage disc homotopy `K_dn` (`seg(y₁,y₂) -> seg(y₁',y₂')` then `id -> ψ`) stays inside `range U.core ⊆ range U.framing`, forming a **single petal** certified at `swarmW12FineFillRadius η_fill` by `swarmV5FinalM3Attack_U_cap_small_fineFill` (`Audit4D:397`).
- **Self-pair diagonal `k = l` & normal bundle Euler number `e(ν(sym l))`**:
  - **NO obstruction!** `CInfFramedSphere` extends `FramedImmersedSphere` (`SmoothFramedDET:46`, `locally_injective` on `S² × D²`, so `e(ν(sym l)) = 0`), yielding `sphere_framing_uniform_local_inj` (`GlobalProp16Unconditional4D:9636`).
  - `swarmV5FinalM3Attack_sym_self_pushoff_stability` (`Audit4D:419`, wrapping `swarmW10_twoSphere_constPushoff_stability_same`, `SwarmWhitney10A:2271`) certifies **zero** diagonal `q.1 = q.2` intersections for two distinct parallel copies `v₁ ≠ v₂` of the SAME `m2.sym l`, plus sign-preserving bijections onto off-diagonal `{p | p.1 ≠ p.2 ∧ core p.1 = core p.2}` for BOTH `v₁ ≠ v₂` and `v₁ = v₂` (covering `(q₁, w₁) = (q₂, w₂)` and `(q₂, w₁) = (q₁, w₂)`).
  - `swarmV5FinalM3Attack_sym_sym_inv_no_swap` (`Audit4D:457`) certifies `inv` never swaps `(u, v) ↦ (v, u)`.

### Target 4: Omitted M1/M2 Properties & Concrete Witness `m2`
- **Not needed by M3**: `SwarmV5FinalM1ThreeClear` (`M_int_avoid_neck0`, `W_avoid_neck0`, `M_par_avoid_foreign_ribBox`), `sym_model_disj_U`, `sym_model_disj_other_sym`, `model_whitney_hits`, and `sym_avoid_whitney_band` (`SwarmV5TubedCapsPackage` never asks caps to avoid `whitney_band` framing at `w ≠ 0`; cores are already cleared by `sym_hit_unique` + `sym_off_diag`). Even `W'_avoid_U_M_par_hits` and `sym_model_disj_own_caps` (present in `M2_A1`) are unused downstream by M3.
- **Concrete witness `m2` (`A1_04:772`) already carries** (for reference, if any optional witness argument ever wanted them): `SwarmV5FinalM1ThreeClear`, all 4 `SwarmV5FinalSymSphereFamily` fields, `x_sym' k = pre.x_sym k` (`hW'_sym_hit`), `hW'_self_central`, and `stage4PieceRadius_A3 η_fill` filling discs (`A1_03:74-78`). It does **not** yet export `W'_avoid_U_sym_segs` (`04A_Stage2CrossGeneric4D.lean:205-235` avoids `swarmV5FinalUSegSet` only).

---

## 4. Compiled & Locally Gated Theorems (`SwarmV5FinalM3Attack_01_Audit4D.lean`)

All 13 declarations were gated via `GATE_SCRATCH=/tmp/gate_m3_attack coord_lead/tools/gate_file.sh <file> <thm> .lake/build/lib/lean` on `sha256=eee2125b289427bb82de6b81bcc65893c9d07f5c4f788aa77332823c0d9036bc`. Every theorem exited `0` with `axioms=[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`.

| # | Theorem (`Audit4D` line) | Kind | Explicit Extra Premises (beyond `fb, pre, m2`) | `visited` |
|---:|---|---|---|---:|
| 1 | `swarmV5FinalM3Attack_hitIdx_finite` (`L98`) | **UNCONDITIONAL** | `hitIdx`, `hMeets` (matches Field #7) | `51914` |
| 2 | `swarmV5FinalM3Attack_D_cap_cases_frontier_subset` (`L128`) | **UNCONDITIONAL** | `sub : SwarmV5FinalM3Sublemmas_A1 fb pre m2`, `k`, `b` | `51939` |
| 3 | `swarmV5FinalM3Attack_strict_fiber_thin_violates_D_cap_cases` (`L192`) | **UNCONDITIONAL** (method obstruction) | `hMeets`, `hPipe_sub`, `x` with `UCore x ∉ K_bad`, `0 ≤ μ < 1`, `hthin` (`Df (x, w) = Uf (x, μ • w)`) | `51922` |
| 4 | `swarmV5FinalM3Attack_dodge_diffeo_violates_D_cap_cases` (`L263`) | **UNCONDITIONAL** (method obstruction) | `hMeets`, `hPipe_sub`, `x` with `UCore x ∉ K_bad` | `51922` |
| 5 | `swarmV5FinalM3Attack_unthinned_gSphere_framing_hits_W'` (`L311`) | **UNCONDITIONAL** | `plan : SwarmV5FinalM3GlobalArcPlan_A1`, `l`, `h`, `‖(plan.vOff l h).1‖ ≤ plan.ρPush l h` (holds in `A1_06B:345`) | `51966` |
| 6 | `swarmV5FinalM3Attack_hit_on_sym_seg_blocks_undodged_eq` (`L343`) | **CONDITIONAL** | `hHit : UCore x_W = (W' l).core y_W`, `hOnSeg : x_W ∈ range (closedD2SegPath y₁ y₂)`, `hClear` (Field #14) | `51908` |
| 7 | `swarmV5FinalM3Attack_pipeSet_avoid_bodyObs` (`L377`) | **UNCONDITIONAL** | `hSub` (#10), `hBP` (#11), `hCol` (#12) | `51908` |
| 8 | `swarmV5FinalM3Attack_U_cap_small_fineFill` (`L397`) | **UNCONDITIONAL** | `fb`, `k`, `b` | `51817` |
| 9 | `swarmV5FinalM3Attack_isClosed_bodyObstacle_v4` (`L409`) | **UNCONDITIONAL** | `fb` | `51824` |
| 10 | `swarmV5FinalM3Attack_sym_self_pushoff_stability` (`L419`) | **UNCONDITIONAL** | `m2`, `l`, `0 < δ_pt` | `52882` |
| 11 | `swarmV5FinalM3Attack_sym_sym_inv_no_swap` (`L457`) | **UNCONDITIONAL** | `m2`, `l`, `inv`, `hflip`, `p` | `52114` |
| 12 | `swarmV5FinalM3Attack_dodge_diffeo_04A_ready` (`L497`) | **UNCONDITIONAL** | `X`, `ρ`, `hρ_pos`, `hsub_half`, `hdisj`, `hObs`, `segs` | `51857` |
| 13 | `swarmV5FinalM3Attack_uncond_nonvacuity` (`L545`) | **UNCONDITIONAL** | `η_fill`, `P`, `A` (re-exports `swarmV5Final_exists_base_m1_and_m2_A1`) | `60707` |

---

## 5. Bonus Hygiene Findings (Outside Our Write Domain — Do Not Edit Here)

1. **Duplicate declaration collision (`SwarmV5FinalM3WitnessHyp_A1`)**: Both `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalA1Witness_01_Target4D.lean:33` and `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalA1_05B_M3WitnessGoal4D.lean:40` declare `Poincare4DModern.Core.SwarmV5FinalM3WitnessHyp_A1`. Importing both in the same file triggers a duplicate-declaration build error.
2. **Seam radius factor margin (`04B2:190` vs `04B2a0:86`)**: `04B2:190` enforces `2 / (c_cap * ρ_exc) < ρ_loc_max`, while `04B2a0:86` (`innerCap_seam_dist_lt`) requires `2 / (c * ρ₀) < δ_pole / 2`. For `δ_pole = d_pole / 2`, `ρ_loc_max = d_pole / 4` suffices strictly (`d_pole / 8` adds safety margin).

---

## 6. Verification & Exclusive Write Domain Compliance

- **Single-target build**: `lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Attack_01_Audit4D` -> `Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Attack_01_Audit4D (3.3s)`, `Build completed successfully (3944 jobs)`. Zero pre-existing `.olean`s rebuilt.
- **Tracked/frozen files modified**: none (`git diff --name-only` is empty; `SwarmV5FinalM2_A1` untouched).
- **Files written (exclusively inside allowed domain)**:
  - `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalM3Attack_01_Audit4D.lean` — 569 lines — `sha256: eee2125b289427bb82de6b81bcc65893c9d07f5c4f788aa77332823c0d9036bc`
  - `coord_lead/W2/P1A/SWARM_V5FINAL_M3_ATTACK_REPORT.md` — this report
