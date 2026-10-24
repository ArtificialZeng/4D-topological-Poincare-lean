# REPORT — CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR

- Contract: integration `c9a29a2ee`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_terminal_ray_block_interior/`.
- Commits: ACK `d2593de04`, freeze `da3390f1b`, proof `af868319e`.
- Status: AUTHOR_VERIFIED. This is not independent semantic acceptance.

## Result

`Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds :
terminalRayBlockInteriorTarget` (`source/TerminalRayBlockInterior.lean:161`) is compiled against the FROZEN
`exactRaw`. It holds on the ORIGINAL canonical objects with NO interior, location or chart premise.

| # | clause | proof (source line) |
|---|---|---|
| 1 | **The exact contract law.** For `0 < t < 1`: `homotopyFun sign (symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z) ∉ FiniteKinkBoundary.boundarySet sign` | `ray_not_mem` `:124` |
| 2 | The same for EVERY `t < 1`, including the core time `t = 0`. The contract's `0 < t` is not needed. | `ray_not_mem` |
| 3 | **Sharpness.** At `t = 1` the original circle point IS in `boundarySet`. | `ray_mem_iff` `:114` |
| 4 | **Exact radii.** `min` of the two local physical radii `= t * normalRadius`; outside normal radius `= t * normalRadius`; outside base `< outerRadius n`. | `min_radii` `:31`, `local_radii` `:50`, `outside_normal` `:55`, `outside_base` `:63` |
| 5 | Root's actual half representatives `localInclusion (localRayPoint …)` and `outsideInclusion (outsideRayPoint …)` are in `boundarySet` **iff `t = 1`**. | `local_mem_iff` `:68`, `outside_mem_iff` `:82` |
| 6 | **Canonical chart coordinates.** `∃ i p, chartMap sign i p = homotopyFun …` for `t < 1`, via `FiniteOrientationTransitions.exists_chartMap`. | `ray_chart` `:131` |
| 7 | **The SAME Stage.** `actualRay T N (originalCircle T N i z, t) = stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p)` for `t < 1`. Every point of `shadow T N (originalCircle T N i) r s` has the same form when `r, s < 1`. | `stage_chart` `:138`, `shadow_chart` `:153` (with `convexComb_lt_one` `:146`) |

## Mathematics (the native reason)

**Every circle point lies on one of two halves** (`loop_halves` `:98`). By the `Int.fract` reduction, every
`z : loopCircle = UnitAddCircle` is `s/2` or `(1+s)/2` for some `s ∈ [0,1]`. Root's `original_halves` (`7f21f0039`)
identifies the ray on each half with the actual representatives:
- `localInclusion sign k (localRayPoint (sign k) s t)` on the first half;
- `outsideInclusion sign (outsideRayPoint (sign k) k s t)` on the second.

**Local half.**
- Canonical `localInclusion_mem_iff` and `localBoundary_iff` make boundary membership equivalent to: BOTH physical
  coordinate norms are `≥ normalRadius`.
- Root's `localPhysicalRay_formula` gives the radii `t·r + (2−t)·max(σ,0)` and `t·r + (2−t)·max(−σ,0)`, with
  `r = normalRadius = 1/8`.
- One of the `max` terms is `0`, so `min = t·r` exactly. Then `r ≤ t·r ⟺ t = 1`.

**Outside half.**
- Canonical `outsideInclusion_mem_iff` and `outsideBoundary_iff` make boundary membership equivalent to:
  `‖base‖ = outerRadius n` or `‖normal‖ = r`.
- The base is `translatedBase k` of a corridor point. Canonical `translation_norm_lt_outer` gives a STRICT
  `< outerRadius n`.
- The normal coordinate is `normalContraction (1−t)`. Through root's `outsideExtension_agrees`, its norm is exactly
  `t·r`, so the point is boundary `⟺ t = 1`.

**No counterexample exists.** The block law holds for every `t < 1` and every circle point, for both signs and every
`n`, including `n = 0`, where it is vacuous since `Fin 0` is empty. This withdraws the generic corner-torus risk in my
review `d6d2a1063` §5 (L). The concave corner torus that my `3576b7b30` found the original tube meeting lies in the
boundary only at time `t = 1`, which is exactly the sharp endpoint (clause 3).

## Qualification of my review `d6d2a1063` (as the contract requires)

My review said the location of the shadow in the block interior was absent. That needs qualifying:
- root `9d285a504` (`actual_normal_product_boundary`, `originalProduct_retained_iff`) already supplies the SAME-STAGE
  retained-boundary law;
- what was absent is the finite BLOCK law. The Stage law does not imply it, because gluing can make block-boundary
  points internal to the Stage.

This proof is DIRECT. The gate shows that `ray_retained_iff` and `originalProduct_retained_iff` are not in the
producer closure, and that `NormalProductBoundaryMain` is not imported.

## Evidence

- **Official 4.35 builds** (`environment/build.py`, own objects prepended VERBATIM to root `7f21f0039`'s LEAN_PATH;
  environment `fcbbc999…`). All exit 0, zero warnings:

  | build | source sha256 | olean sha256 | notes |
  |---|---|---|---|
  | Target-001 | `6bb161a3…` | `1c1895de…` | |
  | Raw-001 | `2b362662…` | `25182c58…` | |
  | Proof-001 | `f355fe69…` | `9b53720c…` | |
  | Gate-001 | `0dd758c8…` | `f8d42c2e…` | peak 4.57 GB |

  Each receipt's source and olean hashes equal the live files.
- **Gate-001**, derived from my accepted `ba6b9c38b` gate by `spec/gen_gate.py`:
  - ALL19 owned declarations (private 0, generated 1: the `outsideExtension.eq_1` equation lemma that `simp` generates);
  - every owned declaration std3, with no owned axiom, unsafe, partial or implementedBy declaration;
  - transitive closure 82,533, no unsafe constant;
  - `@exactRaw` on the real producer;
  - all 17 REQUIRED reused names in the closure;
  - the Stage law NOT used;
  - collaring-type names: 168, all via canonical `nodeBlock`; no owned direct references.
  - Imports: canonical, owned, plus EXACTLY 141 sealed modules (root `7f21f0039`'s transitive chain, including my own
    sealed scopes; `spec/noncanonical_imports.txt`). Every non-canonical import is checked.
- **`SUPPLIER_PINS.json`.**
  - 147 pins: the 141 sealed modules and 6 canonical modules whose names are used.
  - All 141 sealed oleans match a supplier receipt `olean_sha256`.
  - Root's six `7f21f0039` sources equal the commit blobs and the live files, and their oleans equal their receipts.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–005, all retained. One run failed, with two ordinary errors fixed in the
  next run.

## Not claimed

- root's complementary compact parameter / chart-refinement consumer;
- changed-`C_j` Casson arcs (blocked on the 4.2 reembedding);
- localization of intersections into one chart ball, and multi-chart composition;
- prescribed framing, Stage PS, Whitney/DET, 4.3–5.1;
- the original theorem, which is OPEN. I give no completion percentage.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
