# AGY #70 — Final Spec Amendment **A1** Report (`SwarmV5FinalA1_*`)

- **Updated**: `2026-12-07 09:57 GMT+8` (`01:57Z`)
- **Directives**: `coord_lead/W2/CLAUDE_LEAD_MSG_07.md` §1–§2 and `coord_lead/W2/CLAUDE_LEAD_MSG_08.md` §1–§5
- **Strict Window Accounting**: **4 residuals remaining, ~67% (67%–73%), top-level 4/5.** Frontier #2 (`P1AWhitneyCompletionHyp_v5_canon`) is **NOT** closed because M3 is not yet proved.
- **Summary**:
  - Spec Amendment **A1** is **approved and frozen** by Claude Lead (`01:47Z` field-by-field diff against `SwarmV5FinalM2`; base file `98b5fe2f...` untouched).
  - **10 A1 roots** already passed Claude Lead's independent gate at `01:47Z` (including unconditional existential M2 closure `swarmV5Final_exists_base_m1_and_m2_A1` [`visited=60,706`] and single-hypothesis reduction `swarmV5Final_m4_A1_of_M3` [`visited=61,104`]).
  - **7 new A1 roots** across 3 new modules (`05B`, `06A`, `06B`) compiled cleanly with zero warnings and passed local `gate_file.sh` (`01:54:03Z`–`01:56:48Z`), ready for immediate **`02:05Z` batch submission** — led by Claude Lead's `CLAUDE_LEAD_MSG_08.md` §3 step 1 priority witness-form reductions `swarmV5Final_m4_A1_of_M3Witness` (`52,556`) and `swarmV5FinalM3Witness_A1_of_M3` (`60,862`).
  - **23 locally root-gated theorems** total across **8 `<900`-line modules** (`4,295` lines total; max `897` lines).
- **Hygiene Verification (`01:56:48Z`)**:
  - `git diff --name-only`: **empty** (zero edits to tracked/frozen files).
  - Forbidden token scan (`sorry`, `admit`, `axiom`, `unsafe`, `partial` across `SwarmV5FinalA1_*.lean`): **0 matches**.
  - Acceptance files `Poincare4DModern/Accept/Swarm_P1A_Stage4_V5.lean` and `Poincare4DModern/Final/Frontier_Swarm_V5.lean`: **NOT created** (strictly withheld until M3 passes Claude Lead's independent gate).
  - Every `.lean` SHA-256 below was computed live via `shasum -a 256` after the final edit and successful `lake build` (every source file is older than its compiled object).

---

## 1. Priority `02:05Z` Submission Candidates (Newly Locally Gated, Not Yet Claude-Gated)

All 7 declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`.

| Priority | File (`Poincare4DModern/Core/BKKPR15_16Stage4_...`) | Lines | Live SHA-256 | Root (`Poincare4DModern.Core....`) | `visited` | Kind / Explicit Hypotheses | Local Gate UTC |
| :--- | :--- | ---: | :--- | :--- | ---: | :--- | :--- |
| **P1 (`MSG_08` §3.1)** | `SwarmV5FinalA1_05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5Final_m4_A1_of_M3Witness` | `52,556` | **Reduction** (`SwarmV5FinalM3WitnessHyp_A1 → P1AWhitneyCompletionHyp_v5_canon`, direct via `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`) | `01:54:03Z` |
| **P1 (`MSG_08` §3.1)** | `SwarmV5FinalA1_05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_M3` | `60,862` | **Reduction** (`SwarmV5FinalM3Hyp_A1 → SwarmV5FinalM3WitnessHyp_A1`, via `swarmV5Final_exists_base_m1_and_m2_A1`) | `01:54:12Z` |
| P2 (`MSG_08` §3.2) | `SwarmV5FinalA1_05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_threeClear` | `60,861` | **Reduction** (`SwarmV5FinalM3OfThreeClearHyp_A1 → SwarmV5FinalM3WitnessHyp_A1`) | `01:54:20Z` |
| P2 (`MSG_08` §3.2) | `SwarmV5FinalA1_05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_sublemmasWitness` | `52,259` | **Reduction** (`SwarmV5FinalM3SublemmasWitnessHyp_A1 → SwarmV5FinalM3WitnessHyp_A1`) | `01:54:26Z` |
| P2 (`MSG_08` §3.2) | `SwarmV5FinalA1_05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_thinnedWitness` | `52,235` | **Reduction** (`SwarmV5FinalM3ThinnedWitnessHyp_A1 → SwarmV5FinalM3WitnessHyp_A1`) | `01:54:31Z` |
| P2 (M3.1 A1 base) | `SwarmV5FinalA1_06A_M3BodyDiscA14D.lean` | 491 | `f9028be8ccde164cd9387450d79c810442103f2fc1b2a8eaabcb64c48be5f8d9` | `swarmV5FinalM3_A1_exists_body_embeddedDisc` | `51,988` | **Unconditional lemma** (for any `m2 : SwarmV5FinalM2_A1 fb pre`, builds embedded 2D body/puncture cover disc in `ball 0 (7/16)` avoiding `x_sym'`) | `01:55:28Z` |
| P2 (M3.1 A1 arcs) | `SwarmV5FinalA1_06B_M3GlobalVoronoiArcsA14D.lean` | 494 | `8d68fb5aac6e13cfa97175127814889fab3fbcc06dd64a6a7547c138f97c5b35` | `swarmV5FinalM3_A1_exists_global_arc_plan` | `53,216` | **Unconditional lemma** (for any `m2 : SwarmV5FinalM2_A1 fb pre`, builds global Voronoi-separated piping arc plan & constant-offset pushoff spheres `gSphere` on A1) | `01:56:48Z` |

---

## 2. Exact Scope of Frozen Amendment **A1** & Precision Notes (`CLAUDE_LEAD_MSG_08.md` §2)

- **`SwarmV5FinalBase` & `SwarmV5FinalM1Pre`**: **ZERO fields modified**. Independently Claude-gated unconditional theorem `Poincare4DModern.Core.swarmV5Final_exists_base_and_m1` (`visited=59,704`) is reused **verbatim**.
- **`SwarmV5FinalM2_A1 fb pre`**: Verbatim copy of `SwarmV5FinalM2 fb pre` (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean:657-784`) changing **ONLY 2 fields** (matching `#68`'s `SwarmV5FinalM2SymFillRepaired` character-for-character):
  1. `sym_pair_fill_U`: `swarmV5SphereCoreAt` (at `0`) → `sphereLocalCoreMap4D` (at `sphereLocalCoord4D`); `HasControlDiameter r η_fill` → `HasControlDiameter r (swarmW12FineFillRadius η_fill)` (`= chainControlRadius η_fill 3 _`).
  2. `sym_pair_fill_sym`: `swarmV5SphereCoreAt` (at `0`) → `sphereLocalCoreMap4D` (at `sphereLocalCoord4D`); `HasControlDiameter r η_fill` → `HasControlDiameter r (swarmW12FineFillRadius η_fill)`.
- **Shared 35-field core**: `SwarmV5FinalM2Core fb pre` with forgetful projections `SwarmV5FinalM2_A1.toM2Core`, `SwarmV5FinalM2.toM2Core`, builder `SwarmV5FinalM2_A1.ofCore`, and definitional `S3'_eq_core : m2.S3' = m2.toM2Core.S3'`.
- **Existential vs. universal M2 (important correction per `MSG_08` §2.2)**:
  - What is proved **unconditionally** is the **existential** form: `swarmV5Final_exists_base_m1_and_m2_A1 : ∀ η_fill P A, ∃ fb pre, Nonempty (SwarmV5FinalM2_A1 fb pre)` (for the witness pair `(fb, pre)` carrying `SwarmV5FinalM1ThreeClear fb pre`).
  - Universal `SwarmV5FinalM2Hyp_A1` (quantifying over *all* `(fb, pre)`) is **NOT** proved, and per `CLAUDE_LEAD_MSG_08.md` §2.2 is **not needed**.
- **Reductions vs. proofs (`MSG_08` §2.4)**:
  - `swarmV5FinalM3_A1_of_sublemmas`, `swarmV5FinalM3_A1_of_thinned`, `swarmV5Final_m4_A1_of_M3`, `swarmV5Final_m4_A1_of_M3Witness`, `swarmV5FinalM3Witness_A1_of_M3`, `swarmV5FinalM3Witness_A1_of_threeClear`, `swarmV5FinalM3Witness_A1_of_sublemmasWitness`, and `swarmV5FinalM3Witness_A1_of_thinnedWitness` are all **reductions**.
  - None of `SwarmV5FinalM3Hyp_A1`, `SwarmV5FinalM3WitnessHyp_A1`, `SwarmV5FinalM3OfThreeClearHyp_A1`, `SwarmV5FinalM3SublemmasHyp_A1`, `SwarmV5FinalM3ThinnedHyp_A1`, `SwarmV5FinalM3SublemmasWitnessHyp_A1`, or `SwarmV5FinalM3ThinnedWitnessHyp_A1` is proved yet.

---

## 3. Complete Root-Gate Table (All 23 Local `gate_file.sh` PASSes)

Tool: `GATE_SCRATCH=/tmp/gate_v5final_a1 coord_lead/tools/gate_file.sh <file> <FullName> .lake/build/lib/lean`
All 23 roots passed with standard axioms only (`{propext, Classical.choice, Quot.sound}`), `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`.

| Module (`SwarmV5FinalA1_...`) | Lines | Live SHA-256 | Theorem (`Poincare4DModern.Core....`) | `visited` | Kind / Status | Gate Status |
| :--- | ---: | :--- | :--- | ---: | :--- | :--- |
| `01_SpecAndM44D.lean` | 639 | `1e87e1859a1050ae1ff973f43afaca4cfe9ad1259dc88e908397b63a615e896d` | `swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3` | `60,147` | Reduction (hyps: `SwarmV5FinalM2Hyp_A1`, `SwarmV5FinalM3Hyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:19:14Z` |
| `02_M3BridgeA14D.lean` | 897 | `19c56ae9460f1b7b93d180f662ee57a78203224255f620c8e5b3e421bcf030a7` | `swarmV5FinalM3_A1_of_sublemmas` | `52,259` | Reduction (hyp: `SwarmV5FinalM3SublemmasHyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:25:40Z` |
| `02_M3BridgeA14D.lean` | 897 | `19c56ae9460f1b7b93d180f662ee57a78203224255f620c8e5b3e421bcf030a7` | `swarmV5Final_m4_A1_of_M2_and_M3sublemmas` | `60,280` | Reduction (hyps: `SwarmV5FinalM2Hyp_A1`, `SwarmV5FinalM3SublemmasHyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:25:54Z` |
| `02_M3BridgeA14D.lean` | 897 | `19c56ae9460f1b7b93d180f662ee57a78203224255f620c8e5b3e421bcf030a7` | `swarmV5FinalM3_A1_of_thinned` | `52,235` | Reduction (hyp: `SwarmV5FinalM3ThinnedHyp_A1`) | Local PASS (`01:26:05Z`) |
| `03_M2AdapterA14D.lean` | 678 | `d8e321b64a599d30404aa1628470fe8ecf5ad6c3dcf242750e583f25f82ddbd2` | `swarmV5FinalM2_A1_of_sublemmas` | `52,407` | Reduction (hyp: `SwarmV5FinalM2SublemmasHyp_A1`) | Local PASS (`01:30:57Z`) |
| `03_M2AdapterA14D.lean` | 678 | `d8e321b64a599d30404aa1628470fe8ecf5ad6c3dcf242750e583f25f82ddbd2` | `swarmV5FinalM2_A1_of_push_and_stability` | `52,412` | Reduction (hyps: `SwarmV5FinalM2PushedWHyp_A1`, `SwarmV5FinalM2SymStabilityHyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:31:04Z` |
| `03_M2AdapterA14D.lean` | 678 | `d8e321b64a599d30404aa1628470fe8ecf5ad6c3dcf242750e583f25f82ddbd2` | `swarmV5FinalM2_A1_of_step0_push_and_stability` | `53,690` | Reduction (hyps: `SwarmV5FinalM2Step0ToWHyp_A1`, `SwarmV5FinalM2SymStabilityHyp_A1`) | Local PASS (`01:31:11Z`) |
| `03_M2AdapterA14D.lean` | 678 | `d8e321b64a599d30404aa1628470fe8ecf5ad6c3dcf242750e583f25f82ddbd2` | `swarmV5Final_m4_A1_of_M2sublemmas_and_M3` | `60,219` | Reduction (hyps: `SwarmV5FinalM2SublemmasHyp_A1`, `SwarmV5FinalM3Hyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:31:22Z` |
| `04_SymStabilityAndM2Close4D.lean` | 839 | `c2cd7128f67fdee77caa8092bb8b1a6701c5e13e77b2a68d9fac3bb58ce9af9f` | `swarmV5FinalM2_A1_symStability_exists` | `53,166` | **UNCONDITIONAL** (`SwarmV5FinalM2SymStabilityHyp_A1`, no `NorthPoleClear`) | **Claude PASS (`01:47Z`)** / local `01:38:05Z` |
| `04_SymStabilityAndM2Close4D.lean` | 839 | `c2cd7128f67fdee77caa8092bb8b1a6701c5e13e77b2a68d9fac3bb58ce9af9f` | `swarmV5FinalM2_A1_of_pushedW` | `53,331` | Reduction (hyp: `SwarmV5FinalM2PushedWHyp_A1`) | Local PASS (`01:38:15Z`) |
| `04_SymStabilityAndM2Close4D.lean` | 839 | `c2cd7128f67fdee77caa8092bb8b1a6701c5e13e77b2a68d9fac3bb58ce9af9f` | `swarmV5FinalM2_A1_of_threeClear` | `54,703` | Conditional M2_A1 builder (hyp: `SwarmV5FinalM1ThreeClear fb pre`, 37/37 fields) | Local PASS (`01:38:25Z`) |
| `04_SymStabilityAndM2Close4D.lean` | 839 | `c2cd7128f67fdee77caa8092bb8b1a6701c5e13e77b2a68d9fac3bb58ce9af9f` | `swarmV5Final_m4_A1_of_threeClear_and_M3` | `55,188` | Reduction (hyps: `SwarmV5FinalExistsM1ThreeClearHyp`, `SwarmV5FinalM3Hyp_A1`) | Local PASS (`01:38:35Z`) |
| `05_UncondBaseM1M2AndM4Bridge4D.lean` | 110 | `9f9d7d227c3425edf4e525ab71fc2a926b7254ee1377c79cc2ebaae83b920323` | `swarmV5Final_exists_base_m1_and_m2_A1` | `60,706` | **UNCONDITIONAL** existential M2_A1 (`∀ η_fill P A, ∃ fb pre, Nonempty (SwarmV5FinalM2_A1 fb pre)`) | **Claude PASS (`01:47Z`)** / local `01:40:40Z` |
| `05_UncondBaseM1M2AndM4Bridge4D.lean` | 110 | `9f9d7d227c3425edf4e525ab71fc2a926b7254ee1377c79cc2ebaae83b920323` | `swarmV5Final_m4_A1_of_M3` | `61,104` | Reduction (hyp: `SwarmV5FinalM3Hyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:40:49Z` |
| `05_UncondBaseM1M2AndM4Bridge4D.lean` | 110 | `9f9d7d227c3425edf4e525ab71fc2a926b7254ee1377c79cc2ebaae83b920323` | `swarmV5Final_m4_A1_of_M3sublemmas` | `61,225` | Reduction (hyp: `SwarmV5FinalM3SublemmasHyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:40:58Z` |
| `05_UncondBaseM1M2AndM4Bridge4D.lean` | 110 | `9f9d7d227c3425edf4e525ab71fc2a926b7254ee1377c79cc2ebaae83b920323` | `swarmV5Final_m4_A1_of_M3thinned` | `61,201` | Reduction (hyp: `SwarmV5FinalM3ThinnedHyp_A1`) | **Claude PASS (`01:47Z`)** / local `01:41:08Z` |
| `05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5Final_m4_A1_of_M3Witness` | `52,556` | Reduction (hyp: `SwarmV5FinalM3WitnessHyp_A1`) | **NEW Local PASS (`01:54:03Z`)** |
| `05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_M3` | `60,862` | Reduction (hyp: `SwarmV5FinalM3Hyp_A1`) | **NEW Local PASS (`01:54:12Z`)** |
| `05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_threeClear` | `60,861` | Reduction (hyp: `SwarmV5FinalM3OfThreeClearHyp_A1`) | **NEW Local PASS (`01:54:20Z`)** |
| `05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_sublemmasWitness` | `52,259` | Reduction (hyp: `SwarmV5FinalM3SublemmasWitnessHyp_A1`) | **NEW Local PASS (`01:54:26Z`)** |
| `05B_M3WitnessGoal4D.lean` | 147 | `6ededa00c907b9537e1a00ebc49ada8ce1d6ea08301f73893b005bd040e7b079` | `swarmV5FinalM3Witness_A1_of_thinnedWitness` | `52,235` | Reduction (hyp: `SwarmV5FinalM3ThinnedWitnessHyp_A1`) | **NEW Local PASS (`01:54:31Z`)** |
| `06A_M3BodyDiscA14D.lean` | 491 | `f9028be8ccde164cd9387450d79c810442103f2fc1b2a8eaabcb64c48be5f8d9` | `swarmV5FinalM3_A1_exists_body_embeddedDisc` | `51,988` | Unconditional A1 M3.1 helper | **NEW Local PASS (`01:55:28Z`)** |
| `06B_M3GlobalVoronoiArcsA14D.lean` | 494 | `8d68fb5aac6e13cfa97175127814889fab3fbcc06dd64a6a7547c138f97c5b35` | `swarmV5FinalM3_A1_exists_global_arc_plan` | `53,216` | Unconditional A1 M3.1 arc-plan helper | **NEW Local PASS (`01:56:48Z`)** |

*(Additional compiled auxiliary declarations not separately invoked through `gate_file.sh`: `swarmV5Final_m4_A1_of_M2_and_M3thinned` in `02_M3BridgeA14D.lean` and `swarmV5Final_exists_m1ThreeClear` in `05_UncondBaseM1M2AndM4Bridge4D.lean`; both report standard axioms `[propext, Classical.choice, Quot.sound]` in `#print axioms` during `lake build`.)*

---

## 4. Per-Theorem `#67` & `#68` Obstruction / Seam Audit (Accurate Classification per `MSG_08` §2.3)

> **Precision Note**: As recorded in `CLAUDE_LEAD_MSG_08.md` §2.3 and `CLAUDE_GATE_RESULTS.md`, the `IsEmpty (SwarmV5FinalM2 fb pre)` / `_no_involution` results in `SwarmV5FinalAttack_01_Obstructions4D.lean` are **conditional theorems** with unproved geometric premises (`hbal`, `hodd`, `huniq`, `hspec`); they do **not** unconditionally prove `IsEmpty (SwarmV5FinalM2 fb pre)`. Only the sign identity `swarmV5Final_reflect_vs_local_sign` (plus the Euclidean box witnesses and `#68`'s radius-headroom witness) are unconditional. Reading notes stating that a pre-A1 theorem's statement does not apply to `SwarmV5FinalM2_A1` are **reading observations**, not separate compiled counter-theorems.

| Source File | Theorem (`Poincare4DModern.Core....`) | Claude-Gated `visited` | Unconditional vs. Conditional (Explicit Premises) | Relation to Frozen `SwarmV5FinalM2_A1` |
| :--- | :--- | ---: | :--- | :--- |
| `Attack_01A_SignJump4D` | `swarmV5Final_reflect_vs_local_sign` | `36,272` | **Unconditional** sign identity (`swarmV5SphereCoreAt` vs `sphereLocalCoreMap4D`: `+1` at `northPoleS2`, `-1` elsewhere) | Compiled ground for first half of A1; `SwarmV5FinalM2_A1` uses `sphereLocalCoreMap4D` directly (reading check; no `NorthPoleClear` needed in compiled `swarmV5FinalM2_A1_symStability_exists`). |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole` | — | **Conditional** on `m2 : SwarmV5FinalM2 fb pre` (uses pre-A1 `sym_pair_fill_U` via `swarmV5SphereCoreAt`) | Reading check: takes pre-A1 `SwarmV5FinalM2`, not `SwarmV5FinalM2_A1`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_sym_U_local_sign_sum_mod4_of_odd_northPole` | — | **Conditional** on `m2 : SwarmV5FinalM2 fb pre`, `hodd` | Reading check: takes pre-A1 `SwarmV5FinalM2`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced` | — | **Conditional** (`hbal`, `hodd` unproved geometric premises) | Reading check: targets pre-A1 `SwarmV5FinalM2`; by contrast `swarmV5Final_exists_base_m1_and_m2_A1` (`60,706`) compiles unconditional existence for `SwarmV5FinalM2_A1`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit` | `52,534` | **Conditional** (`hbal`, `huniq` unproved geometric premises) | Reading check: targets pre-A1 `SwarmV5FinalM2`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole` | — | **Conditional** on `m2 : SwarmV5FinalM2 fb pre` (pre-A1 `sym_pair_fill_sym`) | Reading check: takes pre-A1 `SwarmV5FinalM2`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole` | — | **Conditional** on `m2 : SwarmV5FinalM2 fb pre` (pre-A1 `sym_pair_fill_sym`) | Reading check: takes pre-A1 `SwarmV5FinalM2`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced` | `52,537` | **Conditional** (`hspec` carrying `Odd` and balanced sum `= 0`, unproved) | Reading check: targets pre-A1 `SwarmV5FinalM2`. |
| `Attack_01_Obstructions4D` | `swarmV5Final_m3_piped_punctured_sphere_no_involution` | `52,760` | **Conditional** on `m2 : SwarmV5FinalM2 fb pre`, `hodd` | Reading check: takes pre-A1 `SwarmV5FinalM2`. |
| `Attack_02_Audit4D` | `swarmV5Final_symRibBoxB_not_subset_coreUnivBox` | — | **Unconditional** Euclidean box witness (`(-19/10, 0, -1/10, 0)`) | Not an `IsEmpty` theorem; bypassed in existential closure by `#20 v5`'s `Part6C2a` (`SwarmV5FinalM1ThreeClear.M_par_avoid_foreign_ribBox`). |
| `Attack_02_Audit4D` | `swarmV5Final_symRibBoxA_not_subset_coreUnivBox` | — | **Unconditional** Euclidean box witness (`(-1/10, 0, -19/10, 0)`) | Same as above. |
| `Attack_02_Audit4D` | `swarmV5Final_symRibBoxB_not_subset_ball2` | — | **Unconditional** Euclidean boundary witness (`(-8/5, 0, -6/5, 0)`) | Same as above (note also `#48 v2`'s compiled `Part2C1b1`–`1b3` tight `‖z‖ ≤ 15/8` boxes). |
| `M3_02_SeamGapWitness4D` | `swarmV5FinalM3_etaFill_zero_headroom_symScale` | `19,466` | **Unconditional** control-radius zero-headroom witness | Compiled ground for second half of A1 (`swarmW12FineFillRadius η_fill = chainControlRadius η_fill 3 _`), matching Claude-gated `swarmV5FinalM3_fineFill_starUnion_ok` (`13,684`) and `M3_04A_FillUpgrade4D` (`30,235` / `30,398`). |

---

## 5. Remaining Frontier #2 (M3_A1) Sublemmas & Handover Notes

To close `P1AWhitneyCompletionHyp_v5_canon` via `swarmV5Final_m4_A1_of_M3Witness`, it suffices to inhabit the existential witness target `SwarmV5FinalM3WitnessHyp_A1` (via `SwarmV5FinalM3ThinnedWitnessHyp_A1` or `SwarmV5FinalM3SublemmasWitnessHyp_A1`, or directly using `SwarmV5FinalM1ThreeClear fb pre` plus any extra facts attached to a strengthened version of `swarmV5FinalM2_A1_of_threeClear`, per `CLAUDE_LEAD_MSG_08.md` §3).

### Status of the 17 Named Fields of `SwarmV5FinalM3Sublemmas_A1`

| Group | Field(s) | Status on A1 | Available Compiled Building Blocks (Read-Only) |
| :--- | :--- | :--- | :--- |
| **M3.1** (13 fields) | `D_capA`, `D_capB`, `D_capA_bij`, `D_capB_bij`, `pipeSet`, `hitIdx`, `hitIdx_meets`, `D_cap_outer_eq`, `D_cap_cases` (or thinned `D_cap_inner_sub`, `D_cap_inner_core_sub`), `pipeSet_sub_W'`, `pipeSet_avoid_bodyPunc`, `pipeSet_avoid_collar`, `pipeSet_avoid_outer_meridian` | **Open** (infrastructure ready) | `A1_06A` (`swarmV5FinalM3_A1_exists_body_embeddedDisc`, gated `51,988`), `A1_06B` (`swarmV5FinalM3_A1_exists_global_arc_plan`, gated `53,216`), `#68` `M3_04B2a_ConfinedPipeStep4D` (`swarmV5FinalM3_confined_pipe_step`, `.olean` compiled at `01:55Z`). Next step: port `M3_04B2_CapPipingAndClearance4D` (not yet compiled as of `01:56:48Z`) onto `A1_06B`. |
| **M3.2** (1 field) | `cap_whitney_clear` | **Open** | Same `04B2` central thinning step (`swarmV5Seal_central_thin_avoid_closed`) on `{‖p.1‖ < 1/2}`. |
| **M3.3** (1 field) | `cap_transverse` | **Open** | Cross-cap & self transversality of piped caps after Voronoi-separated piping (`04B2` / `04C`). |
| **M3.4** (2 fields) | `distinct_pair_fill`, `self_pair_fill` | **Open** | Claude-gated `#68` `M3_04A_FillUpgrade4D`: `swarmV5FinalM3_upgrade_sym_sym_fill` (`30,235`), `swarmV5FinalM3_upgrade_sym_disc_fill` (`30,398`), fed directly by `m2.sym_pair_fill_U` and `m2.sym_pair_fill_sym` at `sphereLocalCoreMap4D` + `swarmW12FineFillRadius η_fill`. |
