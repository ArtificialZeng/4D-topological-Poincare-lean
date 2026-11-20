# HANDOFF — LEAD-R16-AGY-H1-I4 (`lead_h1_i4_chain_r16`, prefix `I4C`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16`
- **Frozen target**: `Poincare4D.H1.Handle.i4GeometryWR21 (R : OriginalRealization U)` (`claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:177`), feeding `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` (`integration/research/git_codex/lead_h1_i2_geometry/source/H1I2Status.lean:14`).
- **Original theorem status**: `poincare_4d_topological` is **INCOMPLETE**; `i4GeometryWR21 R` is **OPEN and OBSTRUCTED AS FROZEN** (see §3 below).
- **Time box**: 100 min from `19:16:54` UTC (`20:36:54` UTC 80% cutoff); completed audit and handoff by `20:32` UTC.
- **Build & audit summary**: 13 modules officially compiled via `environment/build.py` (every module `≤ 300` lines, 2,756 lines total, every build succeeded on strike 1/3 with `exit_code=0`, `watchdog_kill=null`, axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`unsafe`/`partial`/`implemented_by`/`native_decide`).

---

## 1. Officially Compiled Modules & Receipts

All receipts live under `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/build/`:

| Module | Receipt | Lines | Role / Key Proved Theorems |
|---|---|---:|---|
| `I4CStatements` | `I4CStatements-001.json` | 172 | Frozen pair definitions (`minusBoundary`, `compactCompl`, `complMinus`, `traceMinus`, `traceMinusSub`) and the 9 frozen leaves + derived `I4FiniteGenH2` |
| `I4CTriple` | `I4CTriple-001.json` | 208 | Unconditional triple SES/LES for `integralRelativeHomology`: `integralTripleConnectingEquiv`, `integralTriple_subsingleton_of_zero_and_subsingleton`, `module_finite_of_exact_int` |
| `I4CReduction` | `I4CReduction-001.json` | 179 | **T2**: `i4FiniteGenH2_of_leaves`, `inv4_of_batch_zero`, `i4GeometryWR21_of_leaves` |
| `I4CBridge` | `I4CBridge-001.json` | 145 | Bridges `SingularPair.excision` (`interior U ∪ interior V = univ`) to `integralRelativeHomology`: `integralRelativeHomologyMap_bijective_of_interior_cover`, `_of_homotopyEquiv`, `_subsingleton_of_homotopyEquiv` |
| `I4CCollarHomotopy` | `I4CCollarHomotopy-001.json` | 300 | Unconditional global strata-preserving collar buffer homotopy `exists_frontierCollarBuffer` from `hcCompactLevelCollarsTarget_holds` |
| `I4CCollarExcision` | `I4CCollarExcision-001.json` | 260 | **T3 Leaves 1 & 2 (UNCONDITIONAL)**: `i4CollarExcisionTail_holds`, `i4CollarExcisionCompact_holds` |
| `I4CSubExcision` | `I4CSubExcision-001.json` | 213 | **T3 Leaves 3 & 6 + Freedman Commensurability (UNCONDITIONAL)**: `i4SubtractionExcision_holds`, `sideSet_homotopyEquiv`, `i4TripleCommensurability_holds`, `i4Commensurability_holds` |
| `I4CCompactSideH0` | `I4CCompactSideH0-001.json` | 223 | **T3 Leaf 5 (UNCONDITIONAL)**: `i4CompactSideH0FG_holds` |
| `I4CClopenH1` | `I4CClopenH1-001.json` | 256 | Canonical `clopenProjection1 : H_1(A) →ₗ[ℤ] H_1(C)` via `C ⊕ PUnit` excision; `clopenObstructionMap`, `clopenObstructionMap_natural` |
| `I4CAttachArc` | `I4CAttachArc-001.json` | 233 | `isConnected_attachArc_two`, `clopen_in_minusBoundary`, `placement_eq_interior_of_attach_in_interiorStratum`, `emptyHandleResultR2` |
| `I4CObstruction` | `I4CObstruction-001.json` | 281 | **Compiled obstruction to frozen `i4GeometryWR21`**: `clopen_obstruction_step`, `not_iterProg_i4Allowed_of_clopen_obstruction`, `not_seqProg_i4Allowed_of_clopen_obstruction` |
| `I4CAssembly` | `I4CAssembly-001.json` | 71 | Plugs all 5 proved leaves into the chain: `i4FiniteGenH2_of_compactH1FG`, `i4GeometryWR21_of_remaining_leaves`, `i4GeometryR21_of_remaining_leaves`, `improveTarget_three_of_remaining_leaves` |
| `I4CAudit` | `I4CAudit-001.json` | 215 | Throwing audit: `EXACT_TYPES PASS` (10 theorems), `FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS`, 12 modules / 239 declarations / 68,399 transitive closure constants / std-3 axioms `[Quot.sound, Classical.choice, propext]` |

Non-code deliverables in the same scope:
- `LANE_STATUS.md` (T1 status, inputs, obstruction summary, final target tracker)
- `CHAIN.md` (T1 complete 9-leaf chain, verified homology library inventory — correcting the outdated `lead_h1_exchanges/PROOF_DAG.md:52` note — and mathematical analysis of the frozen obstruction)
- `PROGRESS.md` (UTC timeline)

---

## 2. Reduction Status & Exact Remaining Open Leaves

`i4GeometryWR21_of_remaining_leaves` (`I4CAssembly`) discharges **5 of the 9 frozen leaves unconditionally** (all collar-buffer excision leaves, Freedman's p. 442 commensurability isomorphism `H_{k+1}(X, ∂⁻_n X; ℤ) ≃ₗ[ℤ] H_k(K_X, K_X ∩ V_s; ℤ)`, and `Module.Finite ℤ (H_0(K_X ∩ V_s; ℤ))`).

Four frozen leaves remain **OPEN** (none has a proof in this scope):
1. **`I4CompactH1FG U`** (`I4CStatements.lean:115`) — `Module.Finite ℤ (H_1(K_X; ℤ))` for compact neat `K_X = closure Xᶜ`.
   - `i4FiniteGenH2_of_compactH1FG` reduces all of I4a (`Module.Finite ℤ (H_2(X, ∂⁻_n X; ℤ))`) to this single leaf.
   - Note: `DifferentialGeometry/Topology/Homology/` currently proves `finiteHomologyType` only over `[Field K]` (`ManifoldBoundary.lean`), not `Module.Finite ℤ` (requires compact-manifold finite-cover Mayer–Vietoris over `ℤ` for degree `k = 1`, or triangulability/CW-structure).
2. **`I4TraceH1Zero U`** (`I4CStatements.lean:141`) — `Subsingleton (H_1(trace ∪ (X ∩ V_s), ∂⁻_n X; ℤ))` for a disjoint batch of subtracted 2-handles.
   - Mathematically straightforward after collar-excising `(trace, trace ∩ ∂⁻_n X) ↪ (trace ∪ (X ∩ V_s), ∂⁻_n X)` (note: needs either a local collar near `frontier Res.tail ∩ V_s` or adding `IsCompact (frontier Res.tail)` to the leaf signature, which holds in `I4CReduction`) and applying `Res.retract_core` to reduce to `(D^2, S^1)` / `(D^2_+, ∂D^2_+)` / `(D^2_+, S^1_+)`, all of which have `H_1 = 0`.
3. **`I4GeneratorBatch R`** (`I4CStatements.lean:151`) — **RISKIEST AND OBSTRUCTED AS FROZEN** (see §3).
   - Even after fixing the frozen obstruction (below), this leaf requires relative Hurewicz `π_2(X, ∂⁻_n X) → H_2(X, ∂⁻_n X)` (currently `NONE` in the tree/Mathlib; only absolute degrees 1–3 exist in `HurewiczLowDegrees.lean`), smooth approximation + general-position embedding of 2-disks in 5D `W U` (codimension 3), and handling the boundary stratum `V_s` (placement `.interior` vs `.half` vs `.mixed`).
4. **`I4PreservesInv123 R`** (`I4CStatements.lean:165`) — subtracting a disjoint batch of 2-handles in `band R m b` preserves `InvUpTo 3 n`.
   - Follows from codimension-3 general position (2-handle cores have codimension 3 in 5-manifold `W U`, so `π_0`, `π_1`, and `H_1` are unchanged, and `H_1(Y, ∂⁻ Y)` / `π_1(Y, ∂⁻ Y)` follow from the triple LES + Van Kampen).

---

## 3. Critical Finding Requiring Lead Decision: Frozen `i4GeometryWR21 R` Is Obstructed

### Compiled obstruction theorem (`I4CObstruction.lean`, zero open hypotheses)
`Poincare4D.H1.Handle.I4C.not_seqProg_i4Allowed_of_clopen_obstruction` proves unconditionally (using `handleNeatTargetR2_holds .subtract` and `i4SubtractionExcision_holds`):
> For any `R : OriginalRealization U`, `0 < n`, neat tail `(X, N)` containing `{x | level b ≤ R.function x}`, and clopen subset `C ⊆ frontier X` with `C ⊆ interiorStratum U`: if the obstruction homomorphism
> $$\Psi(X, C) : H_2(X, \partial^-_n X; \mathbb{Z}) \xrightarrow{\;\partial\;} H_1(\partial^-_n X; \mathbb{Z}) \xrightarrow{\;p_C\;} H_1(C; \mathbb{Z}) \xrightarrow{\;\mathrm{inc}_*\;} H_1(X; \mathbb{Z})$$
> (`clopenObstructionMap`) is nonzero, then
> $$\neg\;\mathrm{seqProg}\;(\mathrm{stepW}\;\mathrm{i4Allowed})\;(\mathrm{band}\;R\;m\;b)\;X\;N\;(\mathrm{fun}\;Y\;\_ \Rightarrow \mathrm{InvUpTo}\;4\;n\;Y).$$

### Offending clauses in `H1HandleTargetR21.lean`
1. `i4GeometryWR21 R` (`H1HandleTargetR21.lean:177`) only supplies `ComponentsMeetFrontier U (minusSide n) X` (every component of `X ∩ V_s` meets `frontier X`), omitting the converse (`FrontierComponentsMeetSide`: every component of `frontier X` meets `X ∩ V_s`).
2. `i4Allowed` (`H1HandleTarget.lean:119`) restricts to `m = .subtract ∧ k = 2`, forbidding subtracted 1-handles (which could otherwise connect an isolated interior frontier component `C` to the rest of `∂⁻_n X`).

### Geometric witness `X_bad`
Inside any product chart `B^4 × [0, 1]` of a tail `X_init` satisfying `InvUpTo 3 n` and `ComponentsMeetFrontier` (e.g., on `W = ℝ^4 × [0, 1]`):
1. Carve out `int((S^2 × D^2) × [0, 1])` inside the chart to obtain `X_0` (preserves `Inv1–3` and `ComponentsMeetFrontier`, and creates a nontrivial meridian class `[γ] ∈ H_1(X_0; ℤ) ≅ ℤ`).
2. Push `γ` slightly into `int(X_0) ∩ int(W)` to a loop `γ'` and delete a small open tubular neighborhood `N(γ') ≅ S^1 × int(D^4)` (codimension 4 in 5D `W`, so `π_0`, `π_1`, `H_1` are unchanged, preserving `Inv1–3` and `ComponentsMeetFrontier`, while creating a clopen interior frontier component `C_0 = ∂N(γ') ≅ S^1 × S^3 ⊆ interiorStratum U`).
3. The annulus `γ' × [1/2 + ε, 1]` between `C_0` and `V_s` represents a class `g ∈ H_2(X_bad, ∂⁻_n X_bad; ℤ)` with `Ψ(X_bad, C_0)(g) = ±[γ] ≠ 0`.
4. By `not_seqProg_i4Allowed_of_clopen_obstruction`, **no** finite sequence of subtracted 2-handle batches can reach `InvUpTo 4 n` from `X_bad`.

### Minimal repair options for the lead
- **Option A (recommended, smallest downstream impact)**: Strengthen `i4GeometryWR21 R` (and `stagesMeetFrontier R` / `improveTarget_three_of_WR21`) by adding the converse frontier condition `FrontierComponentsMeetSide U (minusSide n) X` (every component of `frontier X` meets `X ∩ V_s`, i.e., `π_0(X ∩ V_s) → π_0(∂⁻_n X)` is surjective), which is already true of the stage tails produced by I2/I3 (or ensured by connecting isolated interior frontier components in I2).
- **Option B**: Widen `i4Allowed` from `m = .subtract ∧ k = 2` to `m = .subtract ∧ (k = 1 ∨ k = 2)` so subtracted 1-handles can tunnel isolated interior frontier components to `V_s` before subtracting 2-handles (matching Freedman's p. 442 remark that `π_1`-surjectivity / connectivity of the relative boundary is needed before representing `H_2(X, ∂⁻)` by disks).
- **Secondary design note**: Check whether the consumer `H1HandleReduce` / `H1I2Status` needs any adjustment if Option A or B is adopted, and verify whether `HandleSiteR2` (`Placement.mixed`) suffices for 2-handles meeting `V_s` along multiple arcs or if every relative 2-disk generator can be isotoped to a single boundary arc (`.mixed`), interior (`.interior`), or boundary (`.half`).

---

## 4. Recommended Next Steps for Follow-On Lanes
1. **Lead decision first**: Choose Option A or Option B for frozen `i4GeometryWR21 R` / `i4Allowed` (see §3).
2. **Low-hanging unconditional leaf (`I4TraceH1Zero`)**: Add `IsCompact (frontier Res.tail)` (already proved in `I4CReduction.lean`!) or use local collar near `frontier Res.tail ∩ V_s`, then prove `I4TraceH1Zero` via `I4CCollarHomotopy` + `Res.retract_core` + `H_1(D^2, S^1) = 0`.
3. **Homology library leaves**:
   - `I4CompactH1FG U`: prove `Module.Finite ℤ (H_1(M; ℤ))` for compact smooth manifolds with boundary/corners (finite good/ball cover + Mayer–Vietoris over `ℤ` using `module_finite_of_exact_int` from `I4CTriple`), which immediately closes all of I4a via `i4FiniteGenH2_of_compactH1FG`.
   - Relative Hurewicz `π_2(X, A) → H_2(X, A)` (currently `NONE` in `DifferentialGeometry/Topology/Homology/`), feeding the repaired `I4GeneratorBatch`.
4. **`I4PreservesInv123 R`**: prove `Inv1–3` preservation under codimension-3 subtracted 2-handles (starting with `Inv1` via `π_0` and `Inv2`/`Inv3` via Van Kampen / excision).
