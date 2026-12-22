# Freedman's 4D Topological Poincaré Theorem in Lean 4

**English** | [简体中文](README_zh-CN.md)

> **Status (2026-12-08): Unconditionally Proved & Clean-Room Verified (`ROOT READY`).**  
> The root theorem `Poincare4DModern.Final.poincare_4d_topological` compiles from source in **Lean 4.35.0 + Mathlib4** with **zero unproven hypotheses**, **zero `sorry` / `admit`**, **zero custom axioms**, and depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) across all **151,778** kernel constants in its **4,608-file (`2,287,059`-line)** transitive proof closure.

---

## Table of Contents

1. [Project Overview & Main Theorem](#1-project-overview--main-theorem)
2. [One-Click Clean-Room Build & Verification](#2-one-click-clean-room-build--verification)
3. [Codebase Scale: File & Line Statistics](#3-codebase-scale-file--line-statistics)
4. [Mathematical & Module Architecture](#4-mathematical--module-architecture)
5. [Project Timeline & Duration (52 Days)](#5-project-timeline--duration-52-days)
6. [Verification Discipline & Multi-Agent Engineering](#6-verification-discipline--multi-agent-engineering)
7. [Repository Layout](#7-repository-layout)
8. [Primary Mathematical References](#8-primary-mathematical-references)
9. [License & Attribution](#9-license--attribution)

---

## 1. Project Overview & Main Theorem

In 1982, Michael H. Freedman proved the **4-dimensional topological Poincaré conjecture**: every topological 4-manifold homotopy equivalent to the 4-sphere $S^4$ is homeomorphic to $S^4$. Unlike dimensions $n \ge 5$ (Smale) or $n = 3$ (Perelman), dimension 4 lacks smooth Whitney-trick cancellation for finite handlebodies and instead requires infinite controlled topological constructions—capped gropes, towers, Casson handles, and Bing–Whitehead shrinking—codified in the **Disc Embedding Theorem (DET)**.

This repository provides a complete, machine-checked formalization of Freedman's 4D topological Poincaré theorem in **Lean 4 (`v4.35.0`)** built atop **Mathlib4**, organized along the modern blueprint of Behrens–Kalmár–Kim–Powell–Ray (*The Disc Embedding Theorem*, Oxford University Press, 2021) and Freedman–Quinn (*Topology of 4-Manifolds*, 1990).

### Verbatim Root Theorem (`poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean`)

```lean
theorem poincare_4d_topological
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  poincare_4d_topological_of_one_pillar_hP1A_SwarmV15
    Poincare4DModern.Core.swFinal99B_hP1A_v3_uncond
    h
```

What the theorem states in Mathlib definitions:
- `M : Type*` is a universe-polymorphic Hausdorff (`[T2Space M]`) **topological 4-manifold** (`[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`), requiring **no smooth structure** on `M`.
- `h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1` is a **homotopy equivalence** (`ContinuousMap.HomotopyEquiv`) between `M` and the unit 4-sphere $S^4 \subset \mathbb{R}^5$.
- The conclusion `Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)` asserts the existence of a **homeomorphism** (`Homeomorph`) $M \cong_{\mathrm{top}} S^4$.

### Independent Kernel Audit Summary

| Audit Check | Verified Value |
| :--- | :--- |
| **Root Theorem** | `Poincare4DModern.Final.poincare_4d_topological` |
| **Root Source File** | `poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean` (`28b2d59035fa66a1...`) |
| **Lean Toolchain** | `leanprover/lean4:v4.35.0` |
| **Pinned Mathlib4 Commit** | `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`) |
| **Transitive Source Closure** | **4,608** `.lean` files (**2,287,059** lines of Lean) |
| **Kernel Constants Traversed (`walk_root`)** | **151,778** constants |
| **Axioms Reached (`#print axioms` & DAG Walk)** | `[propext, Classical.choice, Quot.sound]` (standard 3 axioms only) |
| **`sorryAx` / Custom Axioms / `opaque`** | **0** (`sorryAx_reached = false`) |
| **Unknown / `unsafe` / `partial` Constants** | **0** (`unknown = 0 []`, `unsafe_or_partial = 0 []`) |

---

## 2. One-Click Clean-Room Build & Verification

Anyone can independently audit, compile from `.lean` source, and kernel-verify the theorem on **macOS** or **Linux** with a single script (`./verify_poincare4d.sh`).

### Quick Start (One-Click Full Reproduction)

```bash
git clone https://github.com/ArtificialZeng/4D-topological-Poincare-lean.git
cd 4D-topological-Poincare-lean
./verify_poincare4d.sh
```

### What `./verify_poincare4d.sh` Executes Automatically

1. **`[Step 1/4]` 4,608-Module Source, Topological DAG & Banned-Token Audit (~15–25s)**  
   Verifies byte-for-byte that `Poincare4DTopological.lean` exports the exact frozen theorem signature, checks that all `4,608` transitive modules in `ROOT_BUILD_ORDER.txt` exist as `.lean` source files in valid topological import order with matching SHA-256 hashes, and strips comments/strings across all `2,287,059` lines to confirm **zero** occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, or `extern`.
2. **`[Step 2/4]` Toolchain & Pinned Mathlib4 Cache Bootstrap (~30–90s on first run)**  
   Automatically locates `leanprover/lean4:v4.35.0` (installing `elan` if absent) and fetches prebuilt `.olean` binaries for the exact pinned `Mathlib4` (`56a005855ea1`) via `lake exe cache get`.
3. **`[Step 3/4]` Zero-Overlay Clean-Room Compilation From `.lean` Source**  
   Compiles all `4,608` non-Mathlib modules from `.lean` source in strict dependency-respecting topological order into an isolated directory (`poincare4d_modern/.clean_verify_out`), with `LEAN_PATH` restricted strictly to that clean output directory plus external Mathlib4 packages (zero prebuilt project overlays). Build progress is logged and **automatically resumable** if interrupted.
4. **`[Step 4/4]` Lean Kernel Constant-DAG Walk (`walk_root`)**  
   Invokes Lean 4.35.0 directly on `Poincare4DModern.Final.poincare_4d_topological`, printing `#check`, `#print axioms`, and executing a full environment constant-graph traversal (`151,778` constants) verifying `sorryAx_reached=false`, `unknown=0 []`, and `unsafe_or_partial=0 []`.

### Additional Verification Modes & Options

```bash
# Fast (~20s) source, SHA-256 manifest, topological DAG & zero-banned-token audit without compiling:
./verify_poincare4d.sh --audit-only

# Specify parallel Lean compiler workers explicitly (auto-sized by CPU & RAM by default):
./verify_poincare4d.sh --jobs 6

# Force a fresh scratch rebuild by wiping the clean output directory first:
./verify_poincare4d.sh --clean --jobs 6

# Re-run the 30-second kernel constant-DAG gate on an already-compiled clean output directory:
./verify_poincare4d.sh --gate-only

# Note: poincare4d_modern/lakefile.toml intentionally isolates Poincare4DModern from vendored roots
# (vendor/layer_a2 and vendor/oai_smooth_sphere), so use ./verify_poincare4d.sh above as the canonical
# zero-overlay builder for all 4,608 transitive modules.
```

> **Hardware Note:** Compiling all `2.29M` lines of 4D differential/geometric topology from scratch is CPU- and memory-intensive (~3–4 GiB RAM per parallel `lean` worker on heavy `Core/` modules). `./verify_poincare4d.sh` automatically scales `--jobs` to `min(CPU_CORES, RAM_GB / 4, 8)`. At `--jobs 8` (32+ GiB RAM recommended), a full cold clean-room build takes roughly 4–7 hours; `--audit-only` takes ~20 seconds.

---

## 3. Codebase Scale: File & Line Statistics

### A. Exact Transitive Closure of `poincare_4d_topological` (`4,608` Files, `2,287,059` Lines)

Every file listed below is transitively imported by `Poincare4DModern/Final/Poincare4DTopological.lean` (`poincare4d_modern/coord_lead/W2/ROOT_BUILD_ORDER.txt`):

| Subsystem / Directory | `.lean` Files | Lines of Code | Source Size | Mathematical Role |
| :--- | ---: | ---: | ---: | :--- |
| `Poincare4DModern/Core` (Pillar 1A & Two-Scale DET Core) | 1,617 | 1,129,141 | 67.65 MiB | Stage 1–4 controlled capped gropes, Clifford normal bundles, Whitney moves & completion, Casson handles, Bing-star shrinking |
| `Poincare4DModern/Outer` | 411 | 384,278 | 23.05 MiB | BKKPR 4D/5D outer pipeline: puncture smoothing, Kirby immersion/torus trick, smooth 5D $h$-cobordism, handle cancellation, collar gluing |
| `Poincare4DModern/Core` (Pillar 1B: `hP1B_v3`) | 395 | 301,016 | 19.58 MiB | Ramified grope-to-tower height raising, genuine transverse dual spheres, inward reparametrized collar handoff (`cdxUltra3A_hP1B_v3_uncond`) |
| `vendor/layer_a2` | 1,518 | 258,640 | 12.05 MiB | Foundational differential topology, smooth manifolds with boundary/corners, immersions, transversality, cobordism infrastructure. Project code plus DifferentialGeometry and PoincareLib ([sources](#9-license--attribution)) |
| `vendor/oai_smooth_sphere` | 462 | 72,381 | 3.57 MiB | Vendored `openai/math` tower types and smooth 4D tower disk-filling infrastructure (`fill_tower_disk`) |
| `Poincare4DModern/Core` (Pillar 1A Endgame: `SwFinal_*`) | 161 | 63,457 | 4.20 MiB | 4-step static-envelope DAG (`SwFinal_99B`), $m$-patch interior wall charts (`SwFinal_98B`), 2-stage radial-spiral slide & curved torus back-arc swap (`swFinal99B_hP1A_v3_uncond`) |
| `Poincare4DModern/DiffTop` | 26 | 60,295 | 3.33 MiB | 4D smooth charts, compactly supported ambient isotopies, corner rounding, local diffeomorphism gluing |
| `Poincare4DModern/Decomposition` | 6 | 14,428 | 0.71 MiB | Upper semicontinuous decompositions, starlike & recursively starlike sets, Bing–Whitehead shrinking (`BallToBall`, `BingWhitehead`) |
| `Poincare4DModern/Algebra` | 2 | 2,970 | 0.14 MiB | $\varepsilon$-controlled unimodular intersection forms & chain-complex folding (`ControlledUnimodular`, `ControlledChainFolding`) |
| `Poincare4DModern/Final` | 3 | 294 | 0.02 MiB | Universe reduction (`MasterReductionV2`), one-pillar assembly (`Frontier_Swarm_V15`), root theorem (`Poincare4DTopological`) |
| `Poincare4DModern/Accept` | 7 | 159 | 0.01 MiB | Sealed outer pipeline step contracts (`Swarm_S1B`, `S2`, `Swarm_S3`) |
| **Total Active Proof Closure** | **4,608** | **2,287,059** | **134.30 MiB** | **2,628 native `Poincare4DModern` files (`1,956,038` LOC) + 1,980 vendored foundation files (`331,021` LOC)** |

### B. Full `poincare4d_modern/` Proof Tree & Historical Archive

- **Complete `poincare4d_modern/` tree** (including compiled formal counterexamples/obstruction refutations that pruned false intermediate interfaces, plus historical frontier baselines `Frontier_Swarm_V1..V14`): **5,982 `.lean` files | 3,008,966 lines of Lean (`178.49 MiB`)**.
- **Phase-1 historical exploration archive** (`stable435/`, `formal435/`, `research/`, `checkpoint/` from October–November 2026): **~2.7 million lines of Lean**, preserved in full for provenance.

---

## 4. Mathematical & Module Architecture

### End-to-End Dependency Graph

```text
                Poincare4DModern.Final.poincare_4d_topological
           (Topological 4-manifold M ≃ₕ S⁴  ⟹  Nonempty (M ≃ₜ S⁴))
                                      │
                                      ▼
        Frontier_Swarm_V15.poincare_4d_topological_of_one_pillar_hP1A_SwarmV15
                                      │
          ┌───────────────────────────┼───────────────────────────┐
          ▼                           ▼                           ▼
   MasterReductionV2        TwoScaleProp16InterfaceV3      Outer Pipeline Seals
 (Universe Type u → Type 0   (Smooth C^∞ Controlled       • Accept.swarm_step1b_closed
  & BKKPR20 outer wiring)     Disc Embedding Theorem)     • Accept.step2_closed
                                      │                   • Accept.swarm_step3_closed
                         ┌────────────┴────────────┐       (Outer/ + Decomposition/
                         ▼                         ▼        + Algebra/: 419 files)
                 Pillar 1A: hP1A_v3        Pillar 1B: hP1B_v3
            swFinal99B_hP1A_v3_uncond   cdxUltra3A_hP1B_v3_uncond
             (75,080 kernel constants)   (94,876 kernel constants)
                         │                         │
          ┌──────────────┴──────────────┐          ▼
          ▼                             ▼     Ramified Grope → Tower
  Stage 1–3 Prepared Gropes,    SwFinal_99B   & Transverse Dual Spheres
  Whitney Completion (#2/#4/#5)  4-Step DAG   + vendor/oai_smooth_sphere
  & Round-1 Torus Sep (Sub2.4)  • Step 0 Env
                                • Step 1 Wall Patches & Torus Back-Arc Swap
                                • Step 2 Raw Inward Meridians
                                • Step 3 Outward & Cross Alignment
```

### How the Five Architectural Layers Compose

1. **Universe Reduction & Outer Topological Pipeline (`Final/`, `Outer/`, `Decomposition/`, `Algebra/`, `Accept/`)**  
   - `MasterReductionV2.lean` transfers the hypothesis $M \simeq_h S^4$ for `M : Type u` to a small canonical representative in `Type 0`, removes a point $M \setminus \{p\}$, and pulls back the standard smooth structure on $\mathbb{R}^4$ via Kirby's torus-immersion trick and puncture smoothing (`Outer/`).
   - Constructing a controlled 5D smooth $h$-cobordism (`Accept.swarm_step1b_closed`), cancelling middle-dimensional handles via controlled unimodular algebra (`Algebra/`) and the controlled Disc Embedding Theorem (`Accept.step2_closed`) together with Bing–Whitehead starlike shrinking (`Decomposition/`), and sealing the remaining 4-ball collar via the Alexander trick (`Accept.swarm_step3_closed`) yields $M \cong_{\mathrm{top}} S^4$.

2. **Frozen Cross-Pillar Two-Scale DET Contract (`Core/TwoScaleProp16InterfaceV3_4D.lean`)**  
   - `twoScaleGenuineSmoothCInfDETStatement_of_v3` decomposes the two-scale smooth $C^\infty$ controlled Disc Embedding Theorem (BKKPR Chapters 15–19) into two orthogonal, scale-compatible pillars sharing a single frozen geometric handoff structure `P1BGeometricHandoffV3`: **Pillar 1B (`hP1B_v3`)** and **Pillar 1A (`hP1A_v3`)**.

3. **Pillar 1B — Grope-to-Tower Upgrade & Transverse Dual Spheres (`hP1B_v3`, 395 native + 462 vendored files)**  
   - Closed unconditionally by `cdxUltra3A_hP1B_v3_uncond` (`OAI_SwarmP1BDirect_Step3_CdxUltra3A_58_FinalPillarBSeal4D.lean`). Starting from height-2 smooth model gropes, it performs ramified grope-to-tower height raising, bridges into the vendored smooth 4D tower disk-filling engine (`vendor/oai_smooth_sphere`), and constructs genuine transverse framed dual 2-spheres (`|manifoldTransverseSign4D| = 1`) equipped with smooth puncture-normalizing inward collar reparametrizations.

4. **Pillar 1A — Prepared Stage-3 Output, Whitney Completion & Stage-4 Torus Handoff (`Core/`, 1,617 files)**  
   - Establishes the Stage-3 prepared Clifford-lift geometry, unconditional Whitney completion across middle-level intersections (Frontiers #2, #4, #5), and Stage-4 Round-1 torus neck separation (`Sub2.4`).

5. **Pillar 1A Endgame — The 4-Step Static-Envelope DAG & Torus Back-Arc Swap (`SwFinal_*`, 161 files)**  
   - During formalization, an initial "zero-wall" intermediate hypothesis (`hZeroWall`, asserting punctured base caps completely miss the wall obstacle `v6StepDKbB Qv` on B-partner branches) encountered a 4D linking/Alexander-duality obstruction, and negative crossings ($\det < 0$) exhibited a local homology obstruction ($-\mu_\Sigma \neq +\mu_\Sigma \in H_1(U_{\mathrm{sub}} \setminus \Sigma_p; \mathbb{Z})$).
   - Both obstructions were overcome cleanly without modifying frozen outer contracts:
     - `SwFinal_98B_V3BInteriorWallContract4D.lean` generalized zero-wall to the $m$-patch interior wall-chart interface (`m x : ℕ` convex bad patches with controlled fiber clearance, strictly generalizing $m = 0$).
     - `SwFinal_99B_ChainDAGToHP1Av34D.lean` organized witness construction into a 4-step static-envelope DAG (`hStep0 → hStep1 → hStep2 → hStep3 → hP1A_v3`):
       1. **`Step0Uncond4D` (`swFinal99B_step0_uncond`)**: Constructs the static outer obstacle envelope $Z_{\mathrm{out,env}}$ and graph clamp parameters.
       2. **`Step1Uncond4D` (`swFinal99B_step1_uncond`)**: Constructs the concrete punctured base cap family $C$ via a 2-stage radial-spiral slide, local $\Sigma_p$-straightening chart $\Psi_\Sigma$, vertical drop $\Phi_{\mathrm{drop}}$, and a per-crossing $\tau_u$-indexed **curved radial-diving torus back-arc swap diffeomorphism** $\Phi_{\mathrm{backSwap}}$ (`GroupA0C7C` / `GroupA0B6A`) that slides $j_+ \leftrightarrow j_-$ around the back arc $[1/2, 2\pi - 1/2]$ at radius $r_v = 1 + \varepsilon_{\mathrm{back}}$ to flip meridian orientation globally when $\det < 0$.
       3. **`Step2Uncond4D` (`swFinal99B_step2_uncond`)**: Builds raw inward meridian tubes clear of the static envelope and base punctures.
       4. **`Step3Uncond4D` (`swFinal99B_step3_uncond`)**: Aligns inward and outward meridian caps to satisfy the `SwFinal_98B` master assembly contract.
     - `SwFinal_99C_Closer4D.lean` combines all four unconditional steps in a single expression to prove `swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3`.

---

## 5. Project Timeline & Duration (52 Days)

The formalization spanned **52 calendar days in total (`2026-10-18` – `2026-12-08`)**, culminating in a **7-day modern architectural sprint (`2026-12-02` – `2026-12-08`)** that produced the final `poincare4d_modern/` proof:

| Date Range (UTC+8) | Duration | Milestone & Architectural Evolution |
| :--- | :--- | :--- |
| **2026-10-18 – 2026-11-09** | 23 days | **Generation 1 (Bottom-Up Exploration):** Codex/GPT, Claude, and DeepSeek built explicit 4D/5D handlebody, Kirby-calculus, and shrinking libraries (~2.7M lines of Lean across historical worktrees). Together with the open-source DifferentialGeometry and PoincareLib libraries, this work supplied the low-level differential topology in `layer_a2`, without reaching the root theorem. |
| **2026-11-10 – 2026-11-25** | 16 days | **Strict Ledger & Interface Audits:** Claude assumed lead auditing with SHA-256 frozen targets and per-leaf closure gates. Honest gated completion measured ~41%, exposing several false universally quantified intermediate interfaces; work paused on `2026-11-25` to rethink the architecture. |
| **2026-12-02** | 1 day | **Generation 2 (`poincare4d_modern` BKKPR Reboot):** Google Antigravity restructured the entire proof top-down around BKKPR (*The Disc Embedding Theorem*) in ~200K `sorry`-free lines, reducing the root theorem conditionally to the two-scale DET statement (~50% strict progress). |
| **2026-12-05 – 2026-12-07** | 3 days | **Multi-Agent Swarm & Pillar 1B Closure:** After integrating vendored `openai/math` smooth 4D tower infrastructure (`vendor/oai_smooth_sphere`), a 16-lane Antigravity swarm (Gemini 4 Neon + Codex CLI lanes) executed under rotating Claude and GPT lead/red-team governance. Closed the entire BKKPR outer pipeline, unconditionally closed **Pillar 1B (`hP1B_v3`, 94,876 constants)**, formally refuted 5 over-strong intermediate specs, and reduced Pillar 1A from 7 frontiers to 1 (`Sub2.5`). |
| **2026-12-08 00:00 – 13:20** | 0.5 day | **`Sub2.4` Closure & Linking Obstruction Isolation:** Closed `Sub2.4` (`72,032` constants, reaching ~91% strict progress) and isolated the B-partner `hZeroWall` linking obstruction. |
| **2026-12-08 13:20 – 21:36** | **8 hours** | **Final Endgame Sprint (`CLAUDE_LEAD_MSG_40..59`):** Froze the $m$-patch wall contract (`SwFinal_98B`) and 4-step static-envelope DAG (`SwFinal_99B`), enforced a strict `≤ 30 KiB` modular file ceiling, solved the negative-crossing $H_1$ sign obstruction via torus back-arc swaps, ran a parallel zero-overlay clean-room rebuild across all `4,608` modules, closed `swFinal99B_hP1A_v3_uncond` (`21:24`), wired `Poincare4DTopological.lean` (`21:32`), and passed the independent Final Root Gate (`21:36`, `151,778` constants, `EXIT 0`). |

---

## 6. Verification Discipline & Multi-Agent Engineering

Large-scale AI-assisted formalization of deep geometric topology succeeds or fails on **interface truthfulness** and **independent kernel verification**:

1. **Separation of Strategic Lead/Auditor and Proof Execution:**  
   Executing lanes (16 parallel Antigravity swarm workers + Codex CLI workers) wrote and compiled all `.lean` proofs under a strict `≤ 30,720`-byte per-file modularity cap. Lead/reviewer sessions (Claude & GPT) wrote zero proof files—issuing numbered command contracts (`coord_lead/W2/CLAUDE_LEAD_MSG_01..59.md`), auditing mathematical satisfiability, and running independent kernel gates (`coord_lead/W2/CLAUDE_GATE_RESULTS.md`).
2. **Formal Refutation Over Wishful Axiomatization:**  
   Because a Lean closure check on `H → Goal` only verifies the implication and not whether `H` is inhabitable, intermediate hypotheses were actively red-teamed. Five over-strong intermediate hypotheses (such as `SwarmW13M1PreHyp` and positive-genus `R2BSub25ChildAShellSpecV2`) were **formally disproved in Lean** (`¬ H` compiled and gated!) and immediately retired in favor of concrete existential witness chains.
3. **Zero-Overlay Clean-Room Gate (`walk_root.lean.part`):**  
   Final acceptance rejected mixed `.lake/build` or legacy `.direct` overlays (which can mask stale `.olean` hashes or anonymous-instance naming drift). Every one of the `4,608` transitive modules was compiled under a zero-overlay `LEAN_PATH` with verified DAG timestamp monotonicity (`SRC_STALE = 0`, `DAG_STALE = 0`) before walking all `151,778` kernel constants from `Poincare4DModern.Final.poincare_4d_topological`.

---

## 7. Repository Layout

```text
.
├── verify_poincare4d.sh                         # One-click cross-platform clean-room build & kernel verifier
├── LICENSE / NOTICE                             # Apache 2.0 and third-party attribution
├── README.md                                    # English documentation (this file)
├── README_zh-CN.md                              # Chinese documentation
├── STATUS.md                                    # Current verified status (ROOT READY) & Gen-1 history
├── poincare4d_modern/                           # Active modern BKKPR proof tree (Lean 4.35.0)
│   ├── Poincare4DModern/
│   │   ├── Final/
│   │   │   ├── Poincare4DTopological.lean       # ★ ROOT THEOREM: poincare_4d_topological
│   │   │   ├── Frontier_Swarm_V15.lean          # One-pillar assembly (hP1A_v3 + closed hP1B_v3 + Outer)
│   │   │   └── MasterReductionV2.lean           # Universe polymorphism reduction & BKKPR20 pipeline root
│   │   ├── Core/                                # Two-Scale DET: Pillar 1A (1,778 closure files) & Pillar 1B (395 files)
│   │   ├── Outer/                               # BKKPR 4D/5D outer pipeline (411 closure files)
│   │   ├── DiffTop/                             # 4D smooth manifolds, corners & ambient isotopies (26 files)
│   │   ├── Decomposition/                       # Bing–Whitehead & starlike shrinking theory (6 closure files)
│   │   ├── Algebra/                             # Controlled unimodular & chain folding algebra (2 files)
│   │   └── Accept/                              # Sealed outer Step 1B / Step 2 / Step 3 contracts (7 files)
│   ├── vendor/
│   │   ├── layer_a2/                            # Differential topology & cobordism foundation (1,518 files)
│   │   └── oai_smooth_sphere/                   # Vendored openai/math smooth 4D tower library (462 closure files)
│   └── coord_lead/
│       ├── tools/                               # Clean-room rebuild & kernel constant-DAG gate scripts
│       ├── mathlib_deps/                        # Pinned Mathlib4 (v4.35.0) cache bootstrap manifest
│       └── W2/
│           ├── ROOT_BUILD_ORDER.txt             # Exact 4,608-module topological build schedule
│           ├── ROOT_CLOSURE_MANIFEST.txt        # Exact 4,608-module SHA-256 source manifest
│           ├── CLAUDE_GATE_RESULTS.md           # Full chronological log of independent kernel gate audits
│           └── PRE_ROOT_BRIDGE_AUDIT.md         # Zero-overlay clean-room closure & walk_root audit report
└── stable435/ formal435/ research/ checkpoint/  # Generation-1 (Oct–Nov 2026) historical formalization archives
```

---

## 8. Primary Mathematical References

1. **M. H. Freedman**, *The topology of four-dimensional manifolds*, Journal of Differential Geometry **17** (1982), no. 3, 357–453.
2. **M. H. Freedman and F. Quinn**, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**, Princeton University Press, 1990.
3. **S. Behrens, B. Kalmár, M. H. Kim, M. Powell, and A. Ray (eds.)**, *The Disc Embedding Theorem*, Oxford University Press, 2021.
4. **R. C. Kirby and L. C. Siebenmann**, *Foundational Essays on Topological Manifolds, Smoothings, and Triangulations*, Annals of Mathematics Studies **88**, Princeton University Press, 1977.

---

## 9. License & Attribution

Copyright 2026 Zijian Zeng. Code written for this project is released under the [Apache License 2.0](LICENSE). Third-party code keeps its own copyright and license notices.

**About 89% of the lines in the final proof were written for this project.** The table shows the 4,608 files that the root theorem depends on, excluding Mathlib.

| Source | Lines | Share |
| :--- | ---: | ---: |
| `Poincare4DModern` (this project) | 1,956,038 | about 85.5% |
| `vendor/layer_a2` (project code and external libraries) | 258,640 | about 11.3% |
| `vendor/oai_smooth_sphere` (OpenAI, with a small project bridge) | 72,381 | about 3.2% |
| **Total** | **2,287,059** | **100%** |

The two vendored directories also contain project code. Counting by origin gives:

| Origin | Lines | Share |
| :--- | ---: | ---: |
| **This project** | **2,040,092** | **about 89.2%** |
| [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry), including work by Álvaro Begué, Ayush Khaitan, Bennett Chow, Yuan Liao and others | 172,816 | about 7.6% |
| [openai/math](https://github.com/openai/math) | 68,231 | about 3.0% |
| [PoincareLib](https://github.com/frenzymath/PoincareConjecture) | 5,920 | about 0.3% |

Origin was assigned by directory and by comparing file hashes and paths with the upstream repositories. Line counts measure size, not mathematical weight: Pillar 1B relies on OpenAI's tower disk-filling theorem (`fill_tower_disk`), and the theorem itself is due to Freedman (1982). The formalization is built on [Mathlib](https://github.com/leanprover-community/mathlib4).

Full notices: [NOTICE](NOTICE) · [layer_a2 sources](poincare4d_modern/vendor/layer_a2/NOTICE) · [layer_a2 third-party file list](poincare4d_modern/vendor/layer_a2/THIRD_PARTY_FILES.tsv) · [OpenAI sources](poincare4d_modern/vendor/oai_smooth_sphere/NOTICE)
