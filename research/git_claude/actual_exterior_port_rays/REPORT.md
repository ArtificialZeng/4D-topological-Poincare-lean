# REPORT — CL-ACTUAL-EXTERIOR-PORT-RAYS

Contract: integration `49f4cd92a`, `coord/lead/tasks/CL-ACTUAL-EXTERIOR-PORT-RAYS/TASK.md`. Author: Claude-Q, branch
`agent/claude-q`, exclusive scope `research/git_claude/actual_exterior_port_rays/`.
Commits: ACK `f0d6c4c66`, freeze `77d8a9fb2`, proof `260f2fa89`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualExteriorPortRaysNext.exteriorPortRaysTarget` (sha `fb291de5`) is PROVED:
`Poincare4D.ActualExteriorPortRaysProof.exteriorPortRaysTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `82643a39`).

It holds for ALL `n` (including 0), original `sign`, and admissible radii `W`, `R` with `r_k < R k < W k` and
`hscope`:
1. **`exterior_avoids`**: `b ∈ exterior → blockRay sign (b, toUnit t) ∉ allPortSpine sign`.
2. **`cover_off_spine`**: every `x ∉ allPortSpine sign` is an exterior old ray `blockRay sign (b, toUnit t)` OR a local
   `positivePortRay sign k (W k) (R k) (hscope k) _ (hRW k) (hr k) p`.
3. **`exterior_collision`**: if `b ∈ exterior` and `blockRay sign (b, toUnit s) = positivePortRay … (z,(θ,(u,t)))`, then
   `u = 1`, `s = t`, and `b = widePositiveChart sign k (W k) (hscope k) (z, normalPoint (W k) (R k) _ (hRW k) θ 1)`.
   This is pointwise and keeps EVERY parameter; it is not a setwise statement.
4. **`negative_mem_exterior`**: `b.val ∈ negativeFace sign → b ∈ exterior`.

None of avoidance, cover, injection or collision is an input; each is proved.

## Route

1. No core point, by `positiveRay_away`. No port-center ray:
   - at time 0, a center ray is a core point;
   - at positive time, `blockRay_positive_base_eq` (root, from `positiveRay_injective`) would make the exterior base
     equal to a center `originalPositiveTube k (z, center)`. That center lies in `wideOpen k`
     (`center_mem_wideOpen`, via my annular `originalTube_eq_chart`).
2. The block mapping cylinder's `positiveRay_cover` gives `x = positiveRay (b, s)`. Then:
   - `b ∈ exterior` gives the first disjunct;
   - `b = e_k (z, w)` with `‖w‖ < R k` and `w ≠ 0` gives root's `positivePortRay_cover` over the punctured disk point
     `(z, (w, s))`;
   - `w = 0` puts `x` on the port spine, which is excluded.
3. `positivePortRay` is definitionally `oldCoordinateRay ∘ sourceRetiming`, so `positiveRay_injective` gives equal
   base and equal time. Then:
   - the exterior base is outside `wideOpen k`, so `R·x ≥ R`, i.e. old radius `x = 1`;
   - with `toSquare(u,t) = (1,s')`, root's `outer_edge` (`toSquare(1,s') = (1,s')`) and `bijective_toSquare` give
     `(u,t) = (1,s')`;
   - hence `u = 1`, `s = t`, and the base is literally `e_k (z, normalPoint … θ 1)`.
4. Root's `widePositiveChart_not_negative` (the whole wide chart avoids the negative face).

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| ExteriorPortRaysTarget | -001 exit 0, 0 warnings | fb291de5 | 13767275 |
| ExteriorPortRaysRaw | -001 exit 0, 0 warnings | 82643a39 | 654d74a8 |
| ExteriorPortRays | -001 exit 0, 0 warnings | 4f574e0f | 4b301478 |
| GateExteriorPortRays | -001 exit 0, 0 warnings | 4eec052c | bc632917 |

- Environment sha `3b18f459…`, in order:
  - own objects;
  - root MC objects FIRST, then root's COMMITTED environment (git HEAD `ed9cc6236`, 38 entries, retiming path
    included);
  - my annular objects.
- Root's working copy has the same set plus my annular objects.
- Root ray receipts were checked against the live sources and objects (OriginalPortRay-003, …Boundary-003,
  …Avoidance-002, …Positive-003, …AllPorts-001, …Negative-001, PortRaySquare-003, PortRaySquareHomeomorph-002). Pins
  are in `SUPPLIER_PINS.json` (15 supplier objects).

Gate results:
- **ALL10** (private 0, generated 1): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 42,982 constants.
- **USES**: `positiveRay_injective`, `positiveRay_cover`, `positiveRay_away`, `positivePortRay_cover`,
  `blockRay_positive_base_eq`, `widePositiveChart_not_negative`, `outer_edge`, `bijective_toSquare`,
  `positive_coordinates`, `originalTube_eq_chart`.
- Root's live `GlobalPortRayTarget` (the glued map) is NOT imported; no glued map is built here.
- Collaring-type names: none.

Development: 4 probe runs, 2 failing (see `PROBE_PROVENANCE.md`).

## Next exact missing consumer (root's)

The continuous GLOBAL glued positive ray on the closed finite cover `cut = exterior ∪ ⋃ annulus` (`f8e988d4f`):
- exterior × `PosTime`: `blockRay`;
- each annulus: the local `positivePortRay`, via `annulusHomeomorph`.

Pasting continuity on the closed cover uses the overlap `annulus ∩ exterior = rim` and this scope's clause 3 (pointwise
agreement there). Injectivity follows from clauses 1 and 3 plus `positivePortRay_ne_other` (root). Coverage follows from
clause 2, and the unchanged negative face from clause 4. Then the whole-face-compatible finite successor MC and the
all-height Stage MC remain.

## Not claimed (OPEN)

The glued global map (root), the full Stage MC, smooth/Kirby structure, Lemmas 4.3–5.1, infinite Casson, DET and the
product. The original theorem is incomplete. There is no completion percentage.
