# HANDOFF — LEAD-R18-E (`lead_r18_h2_b1_c`): H2 row B1 on layout R2

- **Verdict**: `REDUCED` — open leaves: 4 → 2 (graded clauses **(a)** and **(d)** **PROVED**; graded clauses **(b)** and **(c)** **NOT BUILT**, reduced to raw chamber `Pi1Data` and diagnosed as mathematically false on general `O : AnchoredOutput seed`; see `TRUTH.md`).
- **Canonical witness**: `jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X` over `designedFitR2` (`H2NA2R2`), and the pushed raw chambers `yChamber O i`, `qChamber O i` (`H2NChamberPieceR2`). Zero hypotheses added to **(a)** or **(d)**.
- **Elaboration check**: T1 (`b1_on_jointR2`), (a), (b), (c), and (d) all elaborate cleanly as written in the exact variable and local-instance context of `H2NA2R2`.
- **Kernel & receipt audit**: `dev/probe/AuditB1R2.lean` (`dev/probe/runs/014-AuditB1R2`, exit 0, 95s, peak RSS 4.84 GB) imports all official `source/` modules together under `environment/environment.json`, checks the exact frozen types via `Meta.isDefEq`, runs `#print axioms` on every reported theorem (`[propext, Classical.choice, Quot.sound]` only), and walks all 65 owned constants across the 2 modules plus their full 61,111-constant transitive closure (`H2P AUDIT PASS: 65 owned declarations across 2 modules, 61111 resolved constants, axioms [propext, Quot.sound, Classical.choice]`; zero `_unsafe_rec`, zero `isUnsafe`, zero `isPartial`, zero `implemented_by`, zero worker axioms, zero forbidden tokens). Every file in `source/` is ≤ 300 lines with a matching exit-0 receipt in `build/`.

---

## 1. GATE ROOTS (PROVED, official build exit 0)

| Target | Fully qualified name | Module | Lines | Receipt (`build/`) | SHA-256 prefix | Class |
|---|---|---|---|---|---|---|
| Graded (a) | `Poincare4D.H2N.faceMaps_on_jointR2` | `H2PFaceMapsR2` | 262 | `H2PFaceMapsR2-003.json` | `5b9108146823` | **PROVED** |
| Graded (d) | `Poincare4D.H2N.b1_on_jointR2_of` | `H2PFaceMapsR2` | 262 | `H2PFaceMapsR2-003.json` | `5b9108146823` | **PROVED** |
| Aux R2 (`Y⁺`) | `Poincare4D.H2N.yplus_pi1Data_iff_chamber` | `H2PChamberPi1R2` | 277 | `H2PChamberPi1R2-001.json` | `674996339d66` | **PROVED** |
| Aux R2 (`Q⁺`) | `Poincare4D.H2N.qplus_pi1Data_iff_chamber` | `H2PChamberPi1R2` | 277 | `H2PChamberPi1R2-001.json` | `674996339d66` | **PROVED** |

### All official modules in `source/` (2 modules, both ≤ 300 lines, exit 0)

| # | Module | Lines | Builds used | Latest receipt (`build/`) | SHA-256 prefix | Key exported results |
|---|---|---|---|---|---|---|
| 1 | `H2PFaceMapsR2` | 262 | 3 / 3 | `H2PFaceMapsR2-003.json` | `5b9108146823` | `continuous_of_closed_cover`, `triadLowerRetraction`, `triadUpperRetraction`, **`faceMaps_on_jointR2`**, **`b1_on_jointR2_of`** |
| 2 | `H2PChamberPi1R2` | 277 | 1 / 3 | `H2PChamberPi1R2-001.json` | `674996339d66` | `clopenSub_joined`, `clopenSub_pi1_bijective`, `pi1Data_disjointTriadUnion`, `slabTriadR2_pi1Data`, `ySlabMarksR2_pi1Data`, `qSlabMarksR2_pi1Data`, **`yplus_pi1Data_iff_chamber`**, **`qplus_pi1Data_iff_chamber`** |

---

## 2. Non-vacuity labels and producers (COMMON §3.2)

- **Upstream H1 input `(O : AnchoredOutput seed)` across all reported theorems** — **CONDITIONAL** on H1's open geometric leaves:
  - On the actual punctured homotopy 4-sphere `U = P \ {pt}`, `seed : OriginalRealization U` is inhabited by `exists_anchored_original_countable_morse_decomposition` (`H1FAnchoredRealization`), and `O : AnchoredOutput seed` (`H1Output (anchoredOriginalRealization seed)`) is produced conditionally by `Poincare4D.H1.Handle.H1FC.h1Target_of_i3_i4_i5` (`H1FCMain`) from the open H1 leaves `i3GeometryW R`, `i4GeometryWR21 R`, `i5GeometryW R`.
- **Given `(O : AnchoredOutput seed)`, every remaining input of `faceMaps_on_jointR2`, `yplus_pi1Data_iff_chamber`, and `qplus_pi1Data_iff_chamber` is NON-VACUOUS for all `i : ℕ` (including `i = 0`)**:
  - `B, X : ℕ → RelTriad U` are inhabited by `yChamber O` and `qChamber O` (`H2NChamberPieceR2`).
  - For every `i : ℕ` (`0` and `> 0`), `(canonicalWindows O).Y i`, `(canonicalWindows O).Ylower i`, `(canonicalWindows O).Yupper i`, `(jointLayoutR2 O B X).Yplus i`, and `(jointLayoutR2 O B X).Qplus i` (and all three triad faces `lower`, `upper`, `side`) are inhabited by `yChamber_flowData O i`, `qChamber_flowData O i` (`H2NChamberGermR2`), `qChamber_zero_bevel_nonempty O` (`H2NChamberBevelR2`), `ySlabMarksR2_collarData_exists O i`, `qSlabMarksR2_collarData_exists O i` (`H2NSlabRolesR2`), and `a3_on_jointR2 O B X` (`H2NA3R2`).
- **`b1_on_jointR2_of`** — **CONDITIONAL** on `hy` and `hq`:
  - Hypothesis `hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))` is unconditionally inhabited by `faceMaps_on_jointR2 O B X`.
  - Hypotheses `hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i)` and `hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)` are **OPEN** (and mathematically false for general `O : AnchoredOutput seed`; see §§3–4 and `TRUTH.md`).

---

## 3. REDUCED results and exact remaining hypotheses

1. **Main target T1 (`Poincare4D.H2N.b1_on_jointR2`) — REDUCED**:
   - `Poincare4D.H2N.b1_on_jointR2_of` (`H2PFaceMapsR2`) proves `∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I` from:
     - `(hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))` — **PROVED** by `Poincare4D.H2N.faceMaps_on_jointR2`.
     - `(hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))` — **OPEN**.
     - `(hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i))` — **OPEN**.
   - Combining `b1_on_jointR2_of` with `faceMaps_on_jointR2`, `yplus_pi1Data_iff_chamber`, and `qplus_pi1Data_iff_chamber` reduces T1 on `jointLayoutR2 O B X` to the two open raw-chamber hypotheses:
     - `∀ i : ℕ, Pi1Data (yChamber O i)` (open)
     - `∀ i : ℕ, Pi1Data (qChamber O i)` (open).

---

## 4. REFUTED statements

- **None officially built** (`COMMON_R18.md` §3.6: probe drafts without an exit-0 `build/` receipt are classified as `NOT BUILT`, not `REFUTED`).
- **Truth finding (`TRUTH.md`)**: Graded clauses **(b)** (`yplus_pi1Data_on_jointR2`) and **(c)** (`qplus_pi1Data_on_jointR2`) — and therefore **T1** (`b1_on_jointR2`) — are mathematically **FALSE** as frozen statements over `(O : AnchoredOutput seed)` for two independent reasons:
  1. `H1Output` omits `H_1(tail n, ∂⁻ tail n) = 0`, allowing boundary half-5-ball pockets `Half5Open` to be carved out of `tail (3*n)` on alternating physical ends while preserving `BandProvenance`, `NeatFrontier`, and `Inv1`–`Inv5`; at `i = 0` this creates nonempty clopen `Half5` components in both `w.Y 0` and `w.Q 0` disjoint from `(yChamber O 0).lower` and `(qChamber O 0).lower`, violating `Pi1Data.lower_meets` simultaneously on `Yplus 0` and `Qplus 0`.
  2. Even with `H_1 = 0` added to `H1Output`, `jointLayoutR2` forms `Yplus i` and `Qplus i` by `disjointTriadUnion` with `BallCyl` slabs (`freeBand_off_slabsOf`). By `yplus_pi1Data_iff_chamber` and `qplus_pi1Data_iff_chamber`, disjoint `BallCyl` slabs cannot kill `π₁` of the horizontal chamber faces (`Y ∩ V`, `Y ∩ V'`, `Q ∩ V`, `Q ∩ V'`), whereas Freedman §10 (pp. 442–443) glues overlapping slabs along `V` and `V'` specifically to kill face `π₁`.

---

## 5. NOT BUILT material

- **Targets not built**:
  - Graded (b) `Poincare4D.H2N.yplus_pi1Data_on_jointR2` — **NOT BUILT** (mathematically false as stated; see `TRUTH.md`).
  - Graded (c) `Poincare4D.H2N.qplus_pi1Data_on_jointR2` — **NOT BUILT** (mathematically false as stated; see `TRUTH.md`).
  - Gate root T1 `Poincare4D.H2N.b1_on_jointR2` — **REDUCED** (not closed; mathematically false as stated).
- **Probe-only material in `dev/probe/` (zero files left unbuilt in `source/`)**:
  - 7-file boundary-pocket refutation draft: `dev/probe/H2PPocketEuclidean_probe.lean` (0 probe errors in `013-AllPocket_probe`), `dev/probe/H2PPocketChart_probe.lean`, `dev/probe/H2PPocketNeat_probe.lean`, `dev/probe/H2PPocketRetract_probe.lean` (0 probe errors in `013-AllPocket_probe`), `dev/probe/H2PPocketEnds_probe.lean` (1 residual error), `dev/probe/H2PPocketHomology_probe.lean` (2 residual errors), `dev/probe/H2PRefuteB1R2_probe.lean` (1 residual error), plus combined runner `dev/probe/AllPocket_probe.lean` and earlier monolith `dev/probe/H2PPocketModel_probe.lean`.
  - Exploration / staging / audit probes: `dev/probe/LeadImport.lean`, `dev/probe/ProbePhase1*.lean`, `dev/probe/H2PFaceMapsR2_probe.lean`, `dev/probe/H2PChamberPi1R2_probe.lean`, `dev/probe/AuditB1R2.lean`.

---

## 6. Next steps and what the lead must decide

1. **If the lead wants a compiled kernel refutation of (b), (c), and T1 on `AnchoredOutput seed`**:
   - Resolve the remaining ~12 tactic/type-annotation lines in `dev/probe/runs/013-AllPocket_probe/log.txt` across `H2PPocketChart_probe`, `H2PPocketNeat_probe`, `H2PPocketEnds_probe`, `H2PPocketHomology_probe`, and `H2PRefuteB1R2_probe`, and run `build.py` on the 7 `H2PPocket*` / `H2PRefuteB1R2` modules (~20 minutes of build time).
2. **Architectural decision required from the lead (affects H1, B1, B2, and `jointLayoutR2`)**:
   - Note that `B2S.StandaloneR3b.b2R3b_of_leaves` (`B2CStatementsR3b.lean:105`) **also** consumes `Pi1Data ((L.Yplus i))` and `Pi1Data ((L.Qplus i))`, so `Pi1Data` cannot simply be weakened inside `B1TargetR2`.
   - **Option A (geometrically faithful to Freedman §10, pp. 442–443)**:
     1. Revise `H1Output` → `H1OutputR2` / `AnchoredOutputR2` adding `H_1(tail n, ∂⁻ tail n) = 0` so shell components of `Y` and `Q` cannot form isolated boundary pockets and always meet both faces.
     2. Revise `jointLayoutR2` → `jointLayoutR3` where slabs are **attached** (glued along overlapping horizontal end caps rather than `disjointTriadUnion` across `freeBand`) with footprints chosen to kill the finitely generated `π₁` of the horizontal chamber faces, and transport A2, A3, and `faceMaps_on_jointR2` (`triadLowerRetraction` / `triadUpperRetraction` apply to any `RelTriad U`!) to `jointLayoutR3`.
   - **Option B (keep `jointLayoutR2` and A2/A3 unchanged, strengthen H1 / chamber supply)**:
     - Strengthen H1 / window selection to perform end-band 1-handle exchanges so `yChamber O i` and `qChamber O i` directly satisfy `Pi1Data`; then our banked `faceMaps_on_jointR2`, `yplus_pi1Data_iff_chamber`, `qplus_pi1Data_iff_chamber`, and `b1_on_jointR2_of` close `B1TargetR2` on `jointLayoutR2` immediately.
