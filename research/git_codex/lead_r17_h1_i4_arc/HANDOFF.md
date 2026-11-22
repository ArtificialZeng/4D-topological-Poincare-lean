# HANDOFF — `LEAD-R17-H1-I4ARC` (Module prefix `I4V`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_arc`
- **Status**: **CLOSED — I4 open leaves: 1 → 0.**
- **Route chosen**: **Route (b)** (Rule 3.4 strengthened supplier) — strengthened the `ARCTransport` arc-site pipeline (`I4VChartMoveHomotopy` → `I4VPathTransport` → `I4VHalfBallHomotopy` → `I4VJoinedTipsHomotopy` → `I4VEndPrepareHomotopy` → `I4VEndConnHomotopy` → `I4VHomotopicArcSite`) to return an explicit path-homotopy certificate rel endpoints inside `Dom N A := {w : St A | w.val ∈ A.support ∧ N.ρ w.val ≤ N.c}` (convex-ball straight-line isotopies on every `ChartMove`, convex half-ball straightening at both endpoints, and convex-tube scaling in `connector_height_tube`), then combined with `I4VFrontierSplit` + `I4VSideCollarHomotopy` in `I4VCloseI4` to discharge `I4U.I4HomotopicHalfArcLeaf` and frozen `I4C.i4GeometryWR22` unconditionally.
- **T1 Independent Attack**: Verdict **SURVIVES** — documented in `TRUTH.md` with compiled probe `dev/probe/AttackT1.lean` (`dev/probe/runs/007-AttackT1/log.txt`, exit 0, zero `sorry`, zero warnings).

---

## 1. Gate Roots (PROVED, Unconditional, Official Exit 0)

| # | Target | Fully Qualified Name | Module | Official Receipt | Source SHA-256 |
|---|---|---|---|---|---|
| 1 | **T2** | `Poincare4D.H1.Handle.I4V.i4HomotopicHalfArcLeaf_holds` | `I4VCloseI4` | `build/I4VCloseI4-001.json` (exit 0) | `2638de2010bd2b1f926b4781462b8fa0ce771d126c48bda7ea028adf439feb8e` |
| 2 | **T3** | `Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds` | `I4VCloseI4` | `build/I4VCloseI4-001.json` (exit 0) | `2638de2010bd2b1f926b4781462b8fa0ce771d126c48bda7ea028adf439feb8e` |

Exact types verified by `dev/probe/AuditI4V.lean` (`run=047-AuditI4V`, exit 0):
- `i4HomotopicHalfArcLeaf_holds (R : OriginalRealization U) : I4U.I4HomotopicHalfArcLeaf R`
- `i4GeometryWR22_holds (R : OriginalRealization U) : I4C.i4GeometryWR22 R`

### Supporting PROVED Packet Modules (10/10 built exit 0 on build 001, all ≤ 289 lines)

| Module | Lines | Official Receipt | Source SHA-256 | Key Headline Theorems |
|---|---:|---|---|---|
| `I4VFrontierSplit` | 182 | `build/I4VFrontierSplit-001.json` (exit 0) | `7dc9e7a91ed4e622e833d682c7991aa93591d643452e7620d7ce44b3ca4bebda` | `band_open_between_compact`, `exists_nearby_distinct_frontierSide` |
| `I4VSideCollarHomotopy` | 275 | `build/I4VSideCollarHomotopy-001.json` (exit 0) | `9339bed04097553a5b9374d663b015efd26df70df3659ac3758f24e594643bcc` | `push_side_path_into_interiorX_homotopic`, `exists_homotopic_half_arcRequest` |
| `I4VChartMoveHomotopy` | 254 | `build/I4VChartMoveHomotopy-001.json` (exit 0) | `f26f477ac13bd9dae1defa0196270891beb05b2e53c8e31efd64d3c4f3915551` | `convex_chartMove_homotopic_id`, `convex_ball_paths_homotopic`, `chartMove_path_homotopic_trans_trace` |
| `I4VPathTransport` | 280 | `build/I4VPathTransport-001.json` (exit 0) | `160e5ce2333b1d62d1bd2bea327f596efd902caea933d8d39c26e165c1b75932` | `chartMove_of_supported_exact`, `local_convex_ball_moves`, `path_convex_transport` |
| `I4VHalfBallHomotopy` | 270 | `build/I4VHalfBallHomotopy-001.json` (exit 0) | `ebd70a42adf92461d07469e08ce136374b144c4f29f364fdf28a2e4a3378b592` | `intervalPath_split`, `halfBall_paths_homotopic`, `halfBall_exterior_join` |
| `I4VJoinedTipsHomotopy` | 250 | `build/I4VJoinedTipsHomotopy-001.json` (exit 0) | `dd173f0df02cd622374bb910e8d957f394a399cd6f80b33e0651af81fae58c0c` | `joined_tips_path_homotopic` |
| `I4VEndPrepareHomotopy` | 138 | `build/I4VEndPrepareHomotopy-001.json` (exit 0) | `f168aa112c1c4bfc111a59c36257aa44786f2eb4b75b1cf3a3b215d389592574` | `homotopic_end_prepare` |
| `I4VEndConnHomotopy` | 215 | `build/I4VEndConnHomotopy-001.json` (exit 0) | `fc40a228be73374cce7f8160d96bc5badb17ed72c0380f7e24a5ad40a630d927` | `homotopic_connector_for_prepared` |
| `I4VHomotopicArcSite` | 289 | `build/I4VHomotopicArcSite-001.json` (exit 0) | `f8a41df3e70a0888535807bbfab39b51c2d88b5dfd7664978a8e45fa2bcc4e33` | `handleSite_of_connector_homotopic`, `homotopic_arcSite_holds`, `singleHalfOneSite_homotopic_of_arcRequest` |
| `I4VCloseI4` | 133 | `build/I4VCloseI4-001.json` (exit 0) | `2638de2010bd2b1f926b4781462b8fa0ce771d126c48bda7ea028adf439feb8e` | `i4HomotopicHalfArcLeaf_holds`, `i4GeometryWR22_holds`, `exists_anchored_i4_closed` |

---

## 2. Non-Vacuity Labels & Producers (Rule 3.2)

- **`I4V.i4HomotopicHalfArcLeaf_holds` — NON-VACUOUS**:
  - **Actual-object realization producer**: `I4U.exists_anchored_r24_homotopic_half_arc` (exercised directly in `I4V.exists_anchored_i4_closed`, `build/I4VCloseI4-001.json`) inhabits `(c, hc, U, R)` with `H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R` on EVERY anchored homotopy 4-sphere `(M, h : M ≃ₕ Sphere4, p : M)`.
  - **Both-signs / handle-result non-vacuity producer**: `AttackT1.t1_exists_nearby_distinct_frontierSide` (`dev/probe/runs/007-AttackT1/log.txt`, exit 0) and `I4V.exists_nearby_distinct_frontierSide` hold uniformly for both sides `s = .bottom` (`n = 2`) and `s = .top` (`n = 1`); `AttackT1.t1_handleResult_nonempty` confirms `handleNeatTargetR2_holds .subtract` unconditionally inhabits `HandleResultR2 X N .subtract S O` for every single-site output `(S, O)` with `(S 0).disk ⊆ O`.
- **`I4V.i4GeometryWR22_holds` — NON-VACUOUS**:
  - **Producer**: `I4V.exists_anchored_i4_closed` (`build/I4VCloseI4-001.json`, exit 0) explicitly witnesses `I4C.i4GeometryWR22 R` alongside `H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R` on EVERY anchored homotopy 4-sphere `(M, h : M ≃ₕ Sphere4, p : M)`, and plugs it into the anchored H1 assembly leaving zero I4 hypotheses.
- **`I4V.homotopic_arcSite_holds` & `I4V.singleHalfOneSite_homotopic_of_arcRequest` — NON-VACUOUS**:
  - **Producer**: `I4V.exists_homotopic_half_arcRequest` (`build/I4VSideCollarHomotopy-001.json`, exit 0) inhabits `ArcRequest {x | N.ρ x ≤ N.c}` with `A.placement = .half s` on both signs `.bottom` and `.top` for any side path `α` in `X ∩ sideSet U s ∩ O` between distinct frontier points.

---

## 3. REDUCED Results (Conditional)

- `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed` (`I4VCloseI4`, `build/I4VCloseI4-001.json`, exit 0):
  - Proves unconditionally on any homotopy 4-sphere `(M, h : M ≃ₕ Sphere4, p : M)` the existence of `(c, hc, U, R)` satisfying `H1F.InitialExhaustionMeetsSides R`, `stagesMeetFrontier R`, `I4C.i4GeometryWR22 R` (UNCONDITIONAL), and the remaining H1 assembly bridge `i3GeometryW R → i5GeometryW R → H1Target R`.
  - Exact remaining external hypotheses of the bridge: `i3GeometryW R` (separate I3 lane `lead_r17_h1_i3/c3`) and `i5GeometryW R` (proved in the I5 chain).
- **No remaining I4 hypotheses**: `I4V.i4HomotopicHalfArcLeaf_holds` and `I4V.i4GeometryWR22_holds` are 100% unconditional (`I4 open leaves: 1 → 0`).

---

## 4. REFUTED Statements

- None. `I4U.I4HomotopicHalfArcLeaf` survived all 5 independent T1 attacks (`TRUTH.md`, `dev/probe/AttackT1.lean`).

---

## 5. NOT BUILT Material

- None in `source/` (all 10 modules in `source/` are officially built exit 0 and imported together cleanly).
- Non-source probe & audit scripts retained in `dev/probe/` (not part of `source/`):
  - `dev/probe/LeadImport.lean` (pre-existing lead import probe)
  - `dev/probe/CheckDefs.lean` (read-only signature lookup during exploration)
  - `dev/probe/AttackT1.lean` (T1 compiled attack witness, `runs/007-AttackT1/log.txt`, exit 0)
  - `dev/probe/AuditConstants.lean` (constant-level audit over all 10 `I4V*` modules, `runs/046-AuditConstants/log.txt`, exit 0)
  - `dev/probe/AuditI4V.lean` (gate-root signature + `#print axioms` audit, `runs/047-AuditI4V/log.txt`, exit 0)

---

## 6. Audits, Next Steps, and Lead Decisions

### Audit Summary
- **Constant-level audit** (`dev/probe/AuditConstants.lean`, `runs/046-AuditConstants/log.txt`, exit 0):
  - Checked all 10 `I4V*` modules together under `environment/environment.json`: **107 constants total, 0 violations**.
  - Zero `_unsafe_rec`, zero `isUnsafe`, zero non-safe definitions, zero `opaque`, zero new `axiom`, zero `implemented_by`, zero non-standard axioms.
- **Gate-root signature & axiom audit** (`dev/probe/AuditI4V.lean`, `runs/047-AuditI4V/log.txt`, exit 0):
  - Exact frozen signatures verified for `I4V.i4HomotopicHalfArcLeaf_holds` and `I4V.i4GeometryWR22_holds`.
  - All 15 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Gate-mirror check**: All 10/10 receipts (`build/I4V*-001.json`) have `exit_code = 0`, 1 official build each (cap 3), matching current `source_sha256`, ≤ 289 lines per file (cap 300), and zero forbidden tokens in code.
- **Zero edits outside scope**: Confirmed nothing in any frozen/accepted scope was modified.

### Lead Decisions
1. **Accept packet `lead_r17_h1_i4_arc` (`I4V*`)** under the gate on `Poincare4D.H1.Handle.I4V.i4HomotopicHalfArcLeaf_holds` and `Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds` to mark **H1 Improvement 4 CLOSED (open leaves: 1 → 0)**.
2. **Integrate `I4V.i4GeometryWR22_holds`** into the final H1 top-level assembly alongside the I3 lane (`lead_r17_h1_i3/c3`) and the accepted I5 proof (`i5GeometryW`).
3. *(Optional reuse)* `I4V.homotopic_arcSite_holds` (`I4VHomotopicArcSite.lean`) is a general, unconditional Rule 3.4 homotopy-retaining arc-site supplier for both `.interior` and `.half s` placements; no revision of frozen `H1I2.arcSiteLeaf_holds` was needed or made.
