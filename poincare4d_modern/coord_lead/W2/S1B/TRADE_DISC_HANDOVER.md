# W2-S1B trade loop/disc geometry handoff (Decision 18)

## Status

This is a **partial** geometry result, not a proof of the sole repaired residual
`W2PreparedLeveledTrade5D`. The source is the **actual exact-same-level** strict
wall-trapped no-0/5 structure; strict wall preservation is no longer required
of the output. All statements below apply to the actual smoothed radial map.
No new acceptance assumptions were introduced.

## Compiled results

All theorems in the following successful builds print precisely the three
standard axioms [propext, Classical.choice, Quot.sound].

| File in `Poincare4DModern/Outer/BKKPR20_Step1_` | Declaration(s) | Exact achievement | Log in `coord_lead/W2/S1B/` |
|---|---|---|---|
| W2TradeDiscFill5D.lean | `w2_exists_trade_controlled_disc_5d`, `w2_exists_trade_bounded_disc_5d` | Any continuous loop in the capped interior disjoint from a closed smooth ≤2D trace has an actual continuous filling in the interior avoiding that trace, at original Wctrl loop filling scale. A boundary radial band of width R grows to strictly less than R+3/8 when δ≤1/8. | build-trade-disc-fill.log (3711 jobs) |
| W2TradeDiscFlowTrace5D.lean | `w2_forward_trade_basin_trace_5d`, `w2_regular_hit_time_continuous_5d` | For exact Morse models of index ≤2, fixed-time flow images of stable coordinate disks cover the forward-limit basin by countably many smooth ≤2D images; the regular hit set is open, and time of crossing for monotone ascent is unique and continuous. | build-trade-disc-flowtrace-4.log (3730 jobs) |
| W2TradeDiscProjection5D.lean | `w2_exists_trade_forward_projection_5d` | Actual compact cutoff Y of the strict source, literal agreement with X on a compact buffered annulus, complete flow Φ, open G of crossing points, closed failure trace Z=B\\G, continuous hit time τ to regular level b, control |r(Φτx)-r(x)|≤4 and full intermediate trajectory containment in buffer for x∈B∩G. Requires only exact Morse germs for criticals inside the relevant compact trap and indices ≤2 in the height band. | build-trade-disc-projection-2.log (3731 jobs) |
| W2TradeDiscBottomBridge5D.lean | `w2_exists_interior_path_of_capped_path`, `w2_exists_trade_lower_bridge_5d` | Push any path with interior endpoints in an open subset of the cylinder into the interior preserving endpoints/open set. Given two actual descending paths to the bottom below c and an upper connecting path, all radius ≤R about anchor, the prepared end-path property yields an interior connecting path below c and radial width <R+2. | build-trade-disc-bottom-bridge-4.log (3708 jobs) |
| W2TradeDiscBottomCollar5D.lean | `w2_exists_trade_bottom_collar_paths_5d` | On an arbitrary compact radial sublevel there is a uniform height a>−1/2 so every point F≤a has a genuine vertical path to bottom, conserving r_sm and staying below prespecified c>−1/2. | build-trade-disc-bottom-collar-2.log (3720 jobs) |
| W2TradeDiscLowerDescent5D.lean | `w2_exists_trade_descend_to_bottom_5d` | If there are no criticals below c inside the buffered radius R+4, any point in radius R and F<c descends along an actual finite trajectory (or starts already in the lower collar) to a bottom path staying F<c and width R+4. The collar part is an actual controlled vertical path, not inferred from endpoint topology. | build-trade-disc-lower-descent-2.log (3738 jobs) |
| W2TradeDiscCrossingArc5D.lean | `w2TradeCrossVec`, `w2_trade_cross_vec_norm`, `w2_trade_cross_vec_quad`, `w2_trade_crossing_arc_5d` | Explicit smooth embedded chart arc with coordinates (s,√(d²+s²)v), |s|≤d, unit positive direction v∈Euc4. Height F(p)+d², negative coordinate s, actual backward convergence of central point to p, and all noncentral points reach strictly below F(p) *inside the chart* using the actual local complete cutoff. Requires exact index-one model and agreement of cutoff with original field throughout chart ball R≥4d. | build-trade-disc-crossing-arc-4.log (3726 jobs) |

## Exact next geometric work (not yet compiled)

On the already exact-leveled strict source, all index1 points have F=1 and
no critical exists below 1. For a designated p, use a compact small Morse
chart with radius-control width <1 about r_sm p, height between .75 and
1.25. To assemble a single loop at 5/2:

1. **Uniform lower cutoff**: choose an upward vertical clamp in a small
   bottom collar for an entire compact radial window about p (width 8 or
   larger), which preserves r_sm, preserves the strict sublevel F<1, and
   fixes the whole chosen compact Morse-chart ball (choose vertical clamp
   height smaller than its smallest physical t coordinate). Then all
   clamped paths are above one uniform regular height a∈(−1/2,0).
   Adapt `exists_w2_bottom_clamp_for_reverse_slab` to an absolute radial
   compact interval; no strict wall shape is required for this clamp.
2. Strengthen `w2_exists_trade_forward_projection_5d` to export actual
   hit-domain equality G={x | ∃t, F(Φ t x)=b ∧ 0<Y.lieDeriv F (Φ t x)},
   global monotonicity of F along Φ, and global radial displacement ≤4.
   These are direct facts of its existing proof, currently not exposed.
   At b=5/2 and lower a, all encountered critical indices are ≤2.
3. Choose the crossing-arc direction v so the whole upper arc avoids this
   projection's closed failure trace Z, using the compiled 3<4 Sard lemma in the
   separate Direction module below. Every arc point then
   has an actual trajectory to 5/2. Its central point converges backward
   to p; all other points flow backward to F<1 within chart.
4. The two endpoint backward points in the chart have F<1, radius <1.
   Use `w2_exists_trade_descend_to_bottom_5d` for each (radius ≤5;
   no critical below F=1 follows from same-level/no05), and join them
   through the chart for hEnd's bounded connecting path. Then
   `w2_exists_trade_lower_bridge_5d` gives a lower interior path below1,
   radius <7. Apply the uniform clamp from (1) to keep this path above a
   while preserving its endpoints (inside chart). Its endpoints already
   have a forward hit (same actual Φ orbit as crossing-arc endpoints).
   Perturb this lower path avoiding Z using the proved 5D smooth embedded
   joining-arc theorem, preserving endpoints and remaining in open annular
   lower region. Need a small strict margin above a from clamp in (1).
5. Project both pieces by Φτ to 5/2; endpoints agree by uniqueness of the
   crossing-time orbit. The lower piece originates below1, so cannot meet
   any index1 actual belt (an orbit with backward limit at F=1).
   The central arc point is therefore the only point on a belt and belongs
   to p. The same flow uniqueness proves the central arc stays injective
   (all source points at same regular height). **This is still a
   continuous loop, not yet a smooth embedded circle**.
6. Smooth and embed this loop in the regular 4D level, retaining the
   transverse central segment and avoiding all other belts. The actual
   regular hitting map must be upgraded to smooth locally (local
   normalization/flow box or implicit function argument). Use existing
   periodic smooth circle perturbation and 1D+1D<4 Sard machinery.
   For the family, bounded widths and local finiteness of criticals permit
   a locally finite induction/finite color schedule to obtain pairwise
   disjoint circles. This geometry is NOT yet proved.

The resulting actual smooth belt-crossing circle family is what parent S1B
needs to match the birth's attaching circle and realize the geometric
cancellation; the continuous disc filling above supplies a true controlled
nullhomotopy for any member. No circle family or actual trade is claimed.

## Direction module — COMPILED, final block of the pause

`Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscDirection5D.lean`:
`w2_trade_exists_direction_avoiding_2d_trace_5d`.

Given a metrizable smooth 5-manifold M, a countable smooth ≤2D trace Z
and a smooth chart φ, yields v∈Euc4 with ‖v‖=1 such that for all x∈Z
in φ.source and all a≠0, dropCoord 0 (φ x) ≠ a•v. The proof covers
all positive-plane rays of the trace by countably many differentiable
images of Euc3 in Euc4 (scalar times trace-positive-coordinate).
Sard measure zero gives an actual unit direction avoiding every
nonzero multiple of these trace coordinates. This avoids assuming
a fixed positive-axis ray is generic, and lets the whole crossing arc
avoid the actual projected failure set.

Successful `build-trade-disc-direction-2.log` (3727 jobs), exact
axiom output [propext, Classical.choice, Quot.sound]. This finishes
the current block on Decision 18. All eight of the trade-disc source
modules have fresh compiled objects. No uncompiled draft from this
subagent remains. The six future proof steps above remain OPEN and
were not begun after the pause instruction.
