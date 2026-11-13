# LEAD-CX-HNF-COORDS (lead: Claude, 2026-11-14): H1 HA0c Euclidean supplier `hnf_coordinatesTarget` (radial compression of the model)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_hnf_coordinates` (prefix `HNFC`). Everything else is
  read-only (the HA0c scope `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_normal_form` belongs to another active worker).
  No Git commands that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/X.lean` (`dev/probe/Imp.lean` imports
  `HNFStatements`, run 001 exit 0). Caps 240 s / 8 GiB. PROBE first; strikes = official builds (three per module). Output cap 8 KB.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. An unresolved step is a reason to TRY.

## Target (frozen in `HNFStatements.lean`, namespace `Poincare4D.H1.Handle`)
`theorem hnf_coordinatesTarget_holds : hnf_coordinatesTarget` — for every placement `p`, `k ∈ {1,2}`, `a ∈ (0,1)`, `b > 0`, an
`HNFCoordinates p k a b` (l. ~32): `map`/`inv` on `MS k = Disk k × Disk (5−k)`, smooth on the radius-40 model region with smooth inverse on the
image, `MapsTo` into the open model, open image, `map (x,0) = (x,0)` on the core domain, face preserved both ways, `‖(map w).1‖ < 1 + a`,
`‖(map w).2‖ < b`, and the sign law `1 ≤ ‖(map w).1‖² ↔ 0 ≤ mu0 w` with `mu0 w = ‖w.1‖² − ‖w.2‖² − 1`.

## Suggested construction (check it numerically in `dev/num/` before coding; record the choice in `PLAN.md`)
- `z' = β • z` with `β = b / 41` (then `‖z'‖ < b`; a positive scalar preserves `fc z ≥ 0` and `fc z = 0`, so domain and face are kept).
- `x' = x • Q (‖x‖² / (1 + ‖z‖²))`, where `Q v = q (√v) / √v` and `q : [0,∞) → [0, 1+a)` is smooth, strictly increasing, `q s = s` on `[0,1]`
  (so `Q = 1` near `0`, `x' = x` on the core: `z = 0`, `‖x‖ ≤ 1`), `q 1 = 1`, `q < 1 + a`. Then `‖x'‖ = q (‖x‖ / √(1+‖z‖²))`, so
  `‖x'‖ ≥ 1 ↔ ‖x‖² ≥ 1 + ‖z‖² ↔ mu0 ≥ 0`. A positive scalar on `x` also preserves `fc x ≥ 0` / `fc x = 0` (mixed placements).
- `q`: identity on `[0, 1]`, then a smooth saturation below `1 + a` (e.g. glue `s` and a bounded increasing function with
  `Real.smoothTransition`, or define `q` as a primitive of a smooth positive density equal to `1` on `[0,1]` with total mass `< 1 + a`); prove
  `q' > 0` with explicit bounds.
- Inverse: `z = z'/β`, `x = x' • (√(1+‖z‖²) · q⁻¹ ‖x'‖ / ‖x'‖)` (smooth because `q` is a smooth strictly increasing function with `q' > 0`: use
  the one-dimensional inverse function theorem or an explicit inverse on the relevant interval; near `x' = 0` the factor is constant `√(1+‖z‖²)`).
Modules ≤ 300 lines each (`HNFCProfile` for `q`, `HNFCMap`, `HNFCInverse`, `HNFCMain`), throwing audit `HNFCAudit`, `REPORT.md`, `HANDOFF.md`
after each module. Final message (≤ 15 lines): status, official exit codes, `HANDOFF.md` path.
