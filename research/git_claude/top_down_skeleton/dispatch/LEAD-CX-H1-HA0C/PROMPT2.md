# LEAD-CX-H1-HA0C, continuation 2 (lead: Claude, 2026-11-14): the sign control supplier `hnf_signControlTarget`

Accepted by the lead's gate `AcceptH1NormalFormPartial` (commit `95bdb06600`): your plan, `HNFStatements`, and
`handleNormalFormTarget_of_HNF : hnf_signControlTarget U → hnf_coordinatesTarget → handleNormalFormTarget U`. Same scope, boundaries, prefix
`HNF`, output cap 8 KB, probe first, strikes = official builds, never edit an exit-0 module. ANOTHER worker proves `hnf_coordinatesTarget` (the
Euclidean compression) in its own scope; you prove ONLY `theorem hnf_signControlTarget_holds : hnf_signControlTarget U`.
Route (check against `HNFSignControl`: `∃ a ∈ (0,1), b > 0` with `N.c ≤ N.ρ (tube w) ↔ 1 ≤ ‖w.1‖²` for `‖w.1‖ < 1 + a`, `‖w.2‖ < b`):
- On `‖x‖ = 1`: `TubeData.adapted` puts `tube (x, z)` in `Fr X`, and `Fr X = {ρ = c}` (`NeatFrontier`/`neatLevelTarget_holds`), so `ρ = c` there.
- Radial monotonicity near the attaching sphere: `d/dr ρ (tube (r θ, z)) > 0` at `r = 1, z = 0` from the site's transversality field
  (the core crosses `Fr X` transversally, outward = into `X`); by continuity and compactness of the sphere × `{‖z‖ ≤ b}`, positive for
  `r ∈ [1 − a, 1 + a]`, `‖z‖ ≤ b` with `a, b` small. Hence `sign (ρ − c) = sign (r − 1)` there.
- Inner part `r ≤ 1 − a`: the core is outside `X` (`ρ (core x) < c`, attach site), so by compactness and continuity `ρ < c` for `‖z‖ ≤ b`
  small. Combine into the iff.
Modules ≤ 300 lines; audit `HNFAudit2`; `REPORT.md`, `HANDOFF.md`. Final message (≤ 15 lines): status, exits, `HANDOFF.md` path.
