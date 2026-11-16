# LEAD-CX-H1-ARC, continuation 2 (lead: Claude, 2026-11-16): prove T = `exactArcCoreTarget U` (then `arcSiteLeaf_holds`)

E is accepted (`ARC.Final.embeddedArcTarget_holds`, lead gate AcceptH1ArcEuclid). Same scope, same rules (probe before every official
build; three official strikes per module; modules ≤ 300 lines; no Git state changes; no environment edits). HARD OUTPUT CAP: no tool
output above 8 KB (`grep -n … | head -40`, `sed -n` ranges ≤ 60 lines, logs through `tail -20`, never `cat` a Lean file).
You stopped at "relative manifold transport gap". An unresolved step is a reason to TRY, not to stop: stop a module only at its strike
limit. Below is the lead's route; it removes the circularity you would otherwise meet. Check each step with a probe before relying on it.

## Why the naive routes fail (do not spend builds on them)
- Applying E in an open set and then attaching a straight collar segment "behind" the start point fails: the arc may re-cross the
  half-open segment behind its own start point, and no open set can exclude a set accumulating at the start point.
- Gluing chart-wise arcs piece by piece meets the same problem at every junction.

## Route: one seed, ambient moves, one junction
Notation: collar coordinates `(y, s)` near each endpoint from `request_endpoint_collars` / `collar_negative_exterior`, `X = {s ≤ 0}`
locally, axis `a(s) = (0, s)`; `St := arcStratum U A.placement`; `O := St ∩ A.support ∩ Xᶜ` (relatively open in the stratum).
1. Moves. A *stratum move* is a bijection of `St`, the identity outside a compact subset of one chart ball contained in `O`, given in
   that chart by a compactly supported smooth diffeomorphism of the coordinate space (your `ARCMoves` objects; for a face stratum use
   the chart of the face, i.e. act on the tangential coordinates only). Needed facts: composition; `O` preserved; identity near the
   two endpoints (automatic: compact support inside `O`); for a smooth curve `c` with values in `St`, `Φ ∘ c` is smooth, injective and
   immersed wherever `c` is (open cover: chart domain, complement of the compact support).
2. Seed. `S := a_source([0, 3ε])` is smooth, embedded, starts at `A.source` with the exact transverse exterior germ, and
   `S \ {source} ⊆ O`. For every finite composite move `Φ`, `Φ(S)` keeps all of this. No injectivity argument is ever needed for `Φ(S)`.
3. Reach. The orbit of the tip `a_source(3ε)` under composite moves contains `z := a_target(3ε)`: your `ARCReach.propagate` argument
   along the compact request path (finitely many chart balls in `O`; near each endpoint the half-ball `{s > 0}` of the collar chart is
   connected and contains both the axis and `A.path t` for `t` near the endpoint; `A.outside` keeps the interior of the path in `Xᶜ`).
4. End germ. By `terminal_tangent_move` and then your proposed sublemmas 1–2 (endpoint graph straightening; prove them, they are the
   only new Euclidean input), applied in the target collar chart inside a ball `B(z, r)` with `r < ε`, obtain `Γ := Φ(S)` whose end
   piece is exactly the axis segment `a_target([3ε, 3ε + β])` traversed downward to `z`.
5. The single junction. `Γ` is compact and injective, so (i) `Γ` minus its end piece has positive distance `r'` from `z`, and
   (ii) `Γ` has positive distance from `A.target` (the target is not in `O ∪ {source}`), so `Γ` misses `a_target([0, κ])`.
   Connectors: `c_v(s) := (χ(s) • v, s)`, `s ∈ [0, 3ε]`, with `χ` smooth, `χ = 0` on `[0, κ/2] ∪ [3ε − r'/2, 3ε]`, `χ > 0` between.
   `Γ` meets the middle part of `c_v` only if `v` lies in the image of the smooth map `(y, s) ↦ y / χ(s)` on a curve piece; the
   stratum has dimension ≥ 4, so `v` ranges over a space of dimension ≥ 3 and that image is Lebesgue-null
   (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` after extending the curve to a map constant in extra variables,
   or `dimH` of a `C¹` image ≤ 1 with `dense_compl_of_dimH_lt_finrank`). Choose `v` small outside it: `c_v ∩ Γ = {z}`, `c_v` stays in
   the collar chart, in `A.support`, in the stratum, has `s > 0` off the target, and equals the axis near `z` and near the target.
6. Final curve `Γ ∪ c_v`, parametrised on `Disk 1` (your gluing sublemmas 3–4; near `z` both pieces are the same straight line):
   all eight clauses of `exactArcCoreTarget` hold; transversality at both ends is the collar axis clause.

## Deliverables, in this order
(a) `ARCEndStraight` (sublemmas 1–2, Euclidean); (b) `ARCTransportStatements` frozen: the move structure and the statements of steps
1, 3, 4, 5 as `def … : Prop`; (c) the proofs, one module per step; (d) `arcSiteLeaf_holds : ArcSiteLeaf U` via
`arcSiteLeaf_of_exactCore`. If a step cannot be closed, deliver `exactArcCoreTarget_of_<named statements>` compiled, with the open
statements frozen and one line each saying what was tried. Mixed placement is excluded by `A.not_mixed`; treat `.interior` and
`.half s` by the same code where possible. Final message ≤ 15 lines: modules with official exit 0, theorem names, what is open.
