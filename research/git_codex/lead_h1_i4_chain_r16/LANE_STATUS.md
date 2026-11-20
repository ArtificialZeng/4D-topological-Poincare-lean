# LANE_STATUS — LEAD-R16-AGY-H1-I4 (`lead_h1_i4_chain_r16`, prefix `I4C`)

- **Lane / Task**: H1 Improvement 4 — chain to frozen `Poincare4D.H1.Handle.i4GeometryWR21 R`
- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16`
- **Base environment**: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_h1_stages_frontier/environment/environment.json` (22 `LEAN_PATH` entries, 0 missing)
- **Frozen target**: `Poincare4D.H1.Handle.i4GeometryWR21 (R : OriginalRealization U)` in `claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:177`
- **Consumer**: `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` in `integration/research/git_codex/lead_h1_i2_geometry/source/H1I2Status.lean:14` (and `H1FAnchoredRealization.improveTargets_of_geometry_for_anchoredOriginalRealization`)
- **Original theorem status**: `poincare_4d_topological` is **INCOMPLETE**.

## Proved inputs available on `LEAN_PATH`
- Handle model closed unconditionally: `Poincare4D.H1.Handle.handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode` (`HNFCFinal`)
- Compact level collars closed unconditionally: `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget_holds : hcCompactLevelCollarsTarget U` (`HLFMain` / `H1ASuppliers`), plus `hc_compact_level_band` (`HCUniform`) and `hc_disk_isCompact` (`HCCompact`)
- Neat-level frontier identity closed unconditionally: `neat_frontier_eq`, `neat_interior_eq`, `neat_closure_compl_eq`, `neat_isClosed` (`H1HandleReduce`)
- Integral singular/relative homology library in `DifferentialGeometry.External.CanonicalTopology.Topology.Homology.*` and `DifferentialGeometry.Topology.Homology.*` (pair LES, open excision, interior-cover excision, five-lemma, homeomorphism/homotopy invariance, absolute Hurewicz degrees 1–3; **contrary to the older note in `lead_h1_exchanges/PROOF_DAG.md:52`, excision and pair LES ARE proved in the tree**; see `CHAIN.md` §3 for exact file+name inventory)

## Critical mathematical finding (frozen statement obstruction — lead decision required)
**`i4GeometryWR21 R` as frozen is FALSE on any `R : OriginalRealization U` admitting a closed neat tail `X` satisfying `InvUpTo 3 n X` and `ComponentsMeetFrontier U (minusSide n) X` that has a clopen interior frontier component `C ⊆ frontier X ∩ interiorStratum U` with nonzero obstruction map**
$$\Psi(X, C) : H_2(X, \partial^-_n X; \mathbb{Z}) \xrightarrow{\;\partial\;} H_1(\partial^-_n X; \mathbb{Z}) \xrightarrow{\;p_C\;} H_1(C; \mathbb{Z}) \xrightarrow{\;\mathrm{inc}_*\;} H_1(X; \mathbb{Z}).$$
- **Offending clauses**: `i4GeometryWR21 R` (1) omits a hypothesis ruling out isolated interior frontier components (`FrontierComponentsMeetSide` / `π_0(X ∩ V_s) → π_0(∂⁻_n X)` surjective — it only assumes the dual condition `ComponentsMeetFrontier`), AND (2) restricts `i4Allowed` to `mode = .subtract ∧ k = 2` (forbidding subtracted 1-handles that could connect `C` to the rest of `∂⁻_n X`).
- **Why the obstruction persists through every finite sequence `seqProg (stepW i4Allowed)`**:
  1. For any subtracted 2-handle site `S i`, `attachArc` is connected, so `(S i).disk` either attaches wholly in `C` (forcing `.interior` placement, disjoint from `V ∪ V'`) or wholly in `frontier X \ C`.
  2. By `Res.retract_core` (`StratRetract`), `trace = X \ interior Res.tail` splits into clopen `T_0 ⊔ T_1` with `T_0 ⊆ interiorStratum U` and `T_0 ∩ frontier X = C`, so `C' := frontier Res.tail ∩ T_0` is clopen in `frontier Res.tail`, contained in `interiorStratum U`, and `T_0` is clopen in `trace ∪ ∂⁻_n X`.
  3. By collar excision `(Res.tail, ∂⁻_n Res.tail) ↪ (X, trace ∪ ∂⁻_n X)` (isomorphism on `H_2`) and naturality of `∂`, `(Res.tail ↪ X)_* ∘ Ψ(Res.tail, C') ∘ j_*⁻¹ ∘ ι_* = Ψ(X, C)`. Thus `Ψ(X, C) ≠ 0 ⇒ Ψ(Res.tail, C') ≠ 0`.
  4. Since `handleNeatTargetR2_holds .subtract` is proved unconditionally, `stepW` cannot discharge vacuously; by induction on `L`, `H_2(Y_L, ∂⁻_n Y_L; ℤ)` is never `Subsingleton`.
- **Concrete geometric witness (`X_bad`)**: On `W = ℝ^4 × [0, 1]` (or inside any product chart `B^4 × [0, 1]` of a tail `X_init` satisfying `Inv1–3`), set `X_0 := X_init \ int((S^2 × D^2) × [0, 1])` (preserves `Inv1–3` and `ComponentsMeetFrontier`, creates a meridian class `[γ] ∈ H_1(X_0) ≅ ℤ`), then delete a small interior tubular neighborhood `N(γ') ≅ S^1 × D^4 ⊆ int(X_0) ∩ int(W)` (codimension 4, preserves `Inv1–3` and `ComponentsMeetFrontier`, creates clopen `C_0 = ∂N(γ') ⊆ interiorStratum U`). The annulus `γ' × [1/2+ε, 1]` gives `g ∈ H_2(X_bad, ∂⁻ X_bad)` with `Ψ(X_bad, C_0)(g) = ±[γ] ≠ 0`.
- **Plan**: In T2 we still freeze the clean leaf decomposition in `I4CStatements.lean` and prove the compiled reduction `i4GeometryWR21_of_leaves` (without editing any frozen file); in T3 we prove the unconditional collar/excision + triple commensurability leaves AND prove the compiled obstruction theorem refuting `seqProg (stepW i4Allowed)` under the clopen interior-frontier obstruction, plus `I4CAudit`.

## Target tracker
- **T1** (`LANE_STATUS.md`, `CHAIN.md`): **DONE** (complete 9-leaf chain, verified homology library inventory, and clopen interior-frontier obstruction analysis).
- **T2** (`I4CStatements.lean`, `I4CTriple.lean`, `I4CReduction.lean`): **DONE** (`I4CStatements-001.json`, `I4CTriple-001.json`, `I4CReduction-001.json`, all official exit 0; compiled reduction `i4GeometryWR21_of_leaves`).
- **T3** (Leaves + obstruction, riskiest first): **DONE (5/9 leaves proved unconditionally + compiled obstruction + 4 open leaves isolated in `I4CAssembly`)**:
  - **PROVED UNCONDITIONALLY (zero hypotheses, official exit 0)**:
    1. `I4CollarExcisionTail`: `i4CollarExcisionTail_holds` (`I4CCollarExcision-001.json`)
    2. `I4CollarExcisionCompact`: `i4CollarExcisionCompact_holds` (`I4CCollarExcision-001.json`)
    3. `I4TripleCommensurability`: `i4TripleCommensurability_holds` (`I4CSubExcision-001.json`, plus combined Freedman commensurability `i4Commensurability_holds`)
    4. `I4CompactSideH0FG`: `i4CompactSideH0FG_holds` (`I4CCompactSideH0-001.json`)
    5. `I4SubtractionExcision`: `i4SubtractionExcision_holds` (`I4CSubExcision-001.json`)
  - **COMPILED OBSTRUCTION TO FROZEN `i4GeometryWR21 R` (zero open hypotheses, official exit 0)**:
    - `not_seqProg_i4Allowed_of_clopen_obstruction` (`I4CObstruction-001.json`, via `I4CClopenH1-001.json` + `I4CAttachArc-001.json` + `I4CSubExcision-001.json` + `handleNeatTargetR2_holds .subtract`).
  - **REDUCED TO 4 NAMED OPEN LEAVES** (`I4CAssembly-001.json`):
    - `i4FiniteGenH2_of_compactH1FG`: `I4CompactH1FG U → I4FiniteGenH2 R` (all of I4a reduced to 1 open leaf).
    - `i4GeometryWR21_of_remaining_leaves`: reduces frozen `i4GeometryWR21 R` to the 4 remaining open leaves `I4CompactH1FG U`, `I4TraceH1Zero U`, `I4GeneratorBatch R` (**obstructed as frozen**), and `I4PreservesInv123 R`.
    - `i4GeometryR21_of_remaining_leaves` and `improveTarget_three_of_remaining_leaves`.
- **Audit** (`I4CAudit.lean`): **DONE** (`I4CAudit-002.json`, official exit 0; `EXACT_TYPES PASS` on 16 theorems, `FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS`, 17 owned modules / 404 declarations / 69,689 transitive closure constants / std-3 axioms `[Quot.sound, Classical.choice, propext]`).
- **Continuation 2 Adjudication** (`VERDICT.md`, `I4CWitnessModel`, `I4CWitnessGeom`, `I4CWitness`, `I4CAdjudicateCX`, `I4CRepairR22`): **DONE** (verdict: **FALSE AS STATED**; T1 witness refutation `not_i4GeometryWR21_of_witness`; T2 paired-run refutations `not_cxConnectingDiskImageLeaf_of_witness` & `not_cxDiskGenerationLeaf_of_witness`; T3 unique minimal repair `i4AllowedR22`/`i4GeometryWR22` with re-proved consumer `improveTargets_of_geometry_R22` and 2-step reduction `i4GeometryWR22_of_two_stage_leaves`).
- **Handoff** (`HANDOFF.md`, `VERDICT.md`): **DONE**.
