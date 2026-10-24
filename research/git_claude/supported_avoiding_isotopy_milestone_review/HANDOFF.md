# HANDOFF — CL-SUPPORTED-AVOIDING-ISOTOPY-MILESTONE-REVIEW

- Contract: integration `fddc2c63c`.
- Reviewer: Claude-Q (`agent/claude-q`). Commits: ACK `9f7fb82ce`, review `d6d2a1063`.
- Full evidence: `REPORT.md`. No push.

**Disclosure.** I authored GP-a `110cc9b61`, the extension `cd351e59a` and the isotopy `ba6b9c38b`, which this chain
consumes. Independence covers root's proofs and assembly only.

## Verdicts

| root commit | handoff | scope | verdict |
|---|---|---|---|
| `ee6c86481` | `0991b520e` | supported translation | **PASS_WITH_SCOPE** |
| `4416b6a3f` | `91f9be91b` | compact avoidance | **PASS_WITH_SCOPE** |
| `eb97d202e` | `e0d4ce28a` | cutoff isotopy | **PASS_WITH_SCOPE** |
| `9fa54d4a3` | `fc68b897a` | finite-chart avoiding isotopy | **PASS_WITH_SCOPE**; committed when read, so NOT pending |

- All 11 contract checks pass, cited with source lines in `REPORT.md` §3.
- 18 receipts were re-hashed, sources and oleans. Frozen Target/Raw files are unchanged. The `Perturbation` overlay is
  byte-identical and not counted as new mathematics.

**Probe R1** (std3, no receipt):
- `Ambient = ℂ×ℂ` carries the sup norm and has no InnerProductSpace instance;
- `∀ t ≤ 0, H t = refl` follows for the real producer, although the target states only `H 0`.

**Scope.** The consumer's arcs and annuli are ABSTRACT `DifferentiableOn` maps. The localization premises are inputs:
- `closedBall c R ⊆ sourceSet i`;
- the pieces lie in the chart source;
- the old intersections lie in `ball c r`.

Not claimed: Stage PS, full general position, framing, the 2-disk case, Whitney/DET, 4.3–5.1, the original theorem
(OPEN).

## First remaining ORIGINAL geometric producer: MISSING

`terminalShadowChartPiecesTarget`; the proposed signature is in `REPORT.md` §5.

For each original `T`, `N`, terminal port `q` and `0 < r < s < 1`, it asks for finitely many:
- canonical chart indices `c e : ChartIndex (T.kinkCount N q.1)`;
- compact `J e ⊆ ℝ×ℝ`;
- maps `b e : ℝ×ℝ → Ambient`, `DifferentiableOn` on `J e`, with `b e '' J e ⊆ sourceSet (c e)`;
- continuous `θ e : ℝ×ℝ → loopCircle × I` covering the parameter space;

such that `stageBlock N v (chartMap (c e) ⟨b e p,_⟩) = shadow T N (F.circle q) r s (θ e p)`.

The source chain is:
- the shadow is `actualRay` (`StageRaySeam.lean:70,82`);
- on terminal blocks that is `blockRay` (`StageRayPieces.lean:75-78`);
- `blockRay` is `homotopyFun(1−t)` (`KinkyBlockCylinderMap.lean:26`);
- `homotopyFun` is the linear normal contraction on the outside pieces, and the clipped
  `min 1 (max 0 (C(a−b)/a))` lineMap on the local patch (`LocalPlumbingRetraction.lean:22,112`);
- the core circle comes from `coreCircle`/`periodicFamily`.

Its native obligations:
- **marking**: plumbing only;
- **location**: the rays at times in `(0,1)` must leave the block's physical boundary. This is unproved; the corner
  torus is a possible obstruction, which must be reported if it occurs;
- **piecewise differentiability**: split at the `coefficient` branch loci and at chart transitions.

## After it

1. Native Casson-move ARCS of the changed `C_j` are BLOCKED on the 4.2 reembedding (root's `actual_reembedding_contract`:
   existence NOT PROVED).
2. Localization into one ball, plus multi-chart composition.
3. Block-to-Stage transport: the off-seam open embedding plus the DG family extension.

Do not repeat: the cutoff, shell, vector selection, chart extension and family isotopy are all supplied and reviewed
here.
