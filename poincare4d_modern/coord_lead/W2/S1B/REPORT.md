STATUS: REDUCED (1 residual: W2PreparedLeveledTrade5D)

# W2-S1B checkpoint — Decision 18 pause (2026-12-05, continuation 2)

The original obligation is NOT closed. **Exactly one residual remains:** `Poincare4DModern.Outer.W2PreparedLeveledTrade5D`, defined in `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`. `Accept/S1B.lean` proves the unchanged adopted `BKKPR20Step1BObligation5D_v2` from that one hypothesis. Lead gate at 14:42Z passed (closure 102,578 constants, only three standard axioms, no extra proof assumptions); FR rebuilt the seven-residual overall frontier at 14:42Z. Step 1B is conditional, not credited CLOSED.

## Resume here

1. Read `coord_lead/RULES.md` and `coord_lead/W2/INTERFACE_NOTES.md`, especially decisions 6, 11, 13–18. The project now pauses (no new work or restart until the lead/user resumes it). The same-level theorem is **CLOSED**, `Poincare4DModern.Accept.a5e_closed : W2WallTrappedSameLevel5D_A1` (A5e gated 14:26Z). Do not redo zero/five, same-level, control, V2 output, or the obsolete fixed-wall trade.
2. The actual input to the sole remaining trade is strict S,C after the compiled `exists_w2_no05_capFree_wallTrapped_topShellPaths_5d` and A5e. No05 and exact same-level already hold; bottom/top controlled paths and exact Wctrl are retained. The output must be bounded-spread pure23, exact index heights 2 and 3, same Wctrl/r_sm, vertical boundary collar. Fixed walls are NOT required or generally possible. The old strict candidate was mathematically refuted, detailed below, and the lead accepted the repaired consumer. This is not an assertion of the original fixed-wall local moves.
3. **Single next step on resumption:** construct the actual controlled belt-crossing loop through one selected index-one critical point and its middle-level representative with exactly one transverse belt crossing and no other index-one belt crossings. Use the already compiled crossing arc, lower descent, bottom bridge, and actual forward projection modules below. First expose the existing projection's literal regular-hit domain, full buffer monotonicity and radial displacement, and produce the uniform lower vertical clamp in an absolute radial window (see `TRADE_DISC_HANDOVER.md`, exact six-step proof route). Then project the crossing arc plus lower bridge to the middle; preserve its distinguished crossing when smoothing/embedding and avoiding other traces. This is a genuine remaining geometric link; don't replace it by a fresh plan/interface. The dual geometry for 4→2 uses the actual reflected cylinder (not swapping non-homeomorphic ends), and A2's stopped files are read-only. Thereafter the already available birth, isotopy, height-shift and cancellation machinery can be fed by actual loop families. Need uniform spread for the simultaneous/local finite construction, not merely compact individual supports.

## Sole remaining residual: exact definition

```lean
def W2PreparedLeveledTrade5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S.toBoundedSpread → W2CapFreeSlabs5D S →
    HasControlledEndPaths5D S.toBoundedSpread 1 → W2SameLevel S.toBoundedSpread →
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C
```

## Continuation 2 proved and compiled

| Module suffix (all prefixed `BKKPR20_Step1_`) | Actual achievement | Successful log |
|---|---|---|
| `W2TradeStatement5D`, `W2TradeConsumer5D` | Historic strict prepared-source candidate and V2 consumer. Superseded by countermodel and leveled repair; keep declarations. | build-trade-statement.log, build-accept-trade-repaired.log |
| `W2TradeLimit5D`, `W2TradeIteration5D` | Locally finite compact edit assembly permitting births of good points and changing indices; `exists_w2_wallTrapped_trade_limit`, `w2_wallTrappedOneFourTrade_of_moves`. Actual proofs, but fixed-wall input cannot generally be satisfied. | build-trade-limit-2.log, build-trade-iteration.log |
| `W2TradeWallObstruction5D`, `W2TradeCounterSourceGradient5D`, `W2TradeCounterSource5D`, `W2TradeCounterCriterion5D` | No1 clopen-bottom-color extension; impossible pure23 on same given walls if bottom colors merge; actual Morse preparation including zero/five on prescribed regular r and cuts; Euclidean end paths for any norm-close r; model-implies-refutation. Exact derivations below. | build-trade-wall-obstruction.log, build-trade-counter-gradient.log, build-trade-counter-source.log, build-trade-counter-criterion-2.log |
| `W2TradeLeveledStatement5D` | Repaired exact V2 consumer applying same-level first. `w2_leveledTrade_of_already_pure23` proves already-pure branch. | build-accept-leveled-trade.log |
| `W2TradeDiscFill5D` | Genuine controlled interior disk filling of any continuous loop avoiding closed ≤2D smooth trace; radial bound R+3/8, exact boundary. | build-trade-disc-fill.log |
| `W2TradeDiscFlowTrace5D`, `W2TradeDiscProjection5D` | Countable ≤2D forward stable-basin trace using actual Morse germs and flow; continuous hitting time; actual compact annular cutoff and forward projection to regular b, width4, closed failure trace. | build-trade-disc-flowtrace-4.log, build-trade-disc-projection-2.log |
| `W2TradeDiscBottomBridge5D`, `W2TradeDiscBottomCollar5D`, `W2TradeDiscLowerDescent5D` | Actual lower paths via no-minimum descent, controlled end connection and interior push, exact vertical bottom collar paths on radial compact set. | build-trade-disc-bottom-bridge-4.log, build-trade-disc-bottom-collar-2.log, build-trade-disc-lower-descent-2.log |
| `W2TradeDiscCrossingArc5D` | Explicit embedded Morse-chart crossing arc `(s, sqrt(d²+s²) v)` at height1+d²; central backward convergence to selected p, noncentral points reach F<1 within chart. | build-trade-disc-crossing-arc-4.log |
| `W2TradeDiscDirection5D` | Actual Sard 3<4 direction avoiding the given ≤2D trace in a chosen chart (all nonzero positive rays); choose the crossing arc direction rather than assume genericity. | build-trade-disc-direction-2.log |
| `W2TradeMiddleHomotopy5D` | Actual middle-level disk with radial bound d+43/8, periodic continuous homotopy of two disk boundaries with same center, image in union of disks. | build-trade-middle-homotopy-3.log |
| `W2TradeBirthAssembly5D`, `W2TradeBirthRaw5D` | Historic raw strict-wall local birth and surviving 3 normalization. | build-trade-birth-raw.log |
| `W2TradeBirthBoundedAssembly5D`, `W2TradeBirthBoundedRaw5D` | Actual compact nonstrict birth, exact germs/critical set/attaching curves; local raw trade assembly with spread ≤2R+2d, exact chosen map and collar agreements. | build-trade-birth-height-shift-2.log |
| `W2TradeBirthHeightShift5D`, `W2TradePairHeight5D` | Actual height shift with invariant bump, X unchanged; two critical values prescribed independently in a regular tube, exact translation germs, all other criticals/germs unchanged. This allows q3 to height3 at birth without crossing old3 later. | build-trade-birth-height-shift-2.log, build-trade-pair-height.log |
| `W2TradeBirthPairTransits5D`, `W2TradeBirthMorseSphereTransits5D` | All four exact Milnor sphere transits derived from actual unique connecting orbit, compact trapping, and exact endpoint germs; no separate transit hypotheses. | build-trade-birth-sphere-transits-5.log |
| `W2TradeNoCrossingSpread5D` | New no-crossing support spread theorem, first/last visits; if no old-field segment connects distinct compact locally finite supports, new spread ≤d+2R. This conditional analytic result does not assert the geometric no-crossing hypothesis automatically. | build-trade-no-crossing-spread-2.log |
| `W2TradeHeightSchedule5D`, `W2TradeRadialSchedule5D` | Real finite height partition bound, actual radial block and finite color assignment, compact/finitely grouped fibers and finite disjoint height boxes; same-color gaps depend on ORIGINAL spread, not recursively enlarged previous-layer spread. | build-trade-height-schedule-2.log, build-trade-radial-schedule-3.log |

All listed public theorem proofs compile, and their printed axioms are standard. Exact full headers appended below. `TRADE_DISC_HANDOVER.md` contains the precise restart route for the first missing loop lemma. Remaining geometry: actual family of belt-crossing loops, locally finite regular births at chosen middle points, controlled relative circle isotopies with height schedule, invariant tubes lowering the new 2's and preparing isolated 1/2 pairs, unique transverse connectors, actual cancellation support separation/spread, dual upper construction and full assembly. Do not count these as proved from the analytic prerequisites alone.

## Fixed-wall truth attack — concrete mathematical counterexample

The following is a counterexample to `W2WallTrappedOneFourTrade5D` as stated (a mathematical model, not yet the fully machine-checked model of A1). The *necessary obstruction*, the exact Euclidean control and end-path criterion, and the actual fixed-radius/cut no05 source producer are separate compiled Lean declarations. The model does not merely exhibit a failure of a plan certificate.

Take `P=U=Euc4`, product cylinder with the genuine `a2Euc4EndData`, `a2Euc4Equiv`, `a2Euc4Delta = 1/8`, and compiled `a2Euc4Wctrl.r(x,t)=‖x‖` (exact proper end homotopy tracking, exact loop filling). Let `ST` be the smooth transition (zero for `s≤0`, one for `s≥1`, nondecreasing). Put `R(x)=sqrt(‖x‖²+1/100)`, `u=64(R−1)`,

```
b(u)=ST(2(u+1)) ST(2(1-u)) (1-0.9 ST(16(u-1/16)) ST(24(1/6-u)))
ψ(x)=ST(x₀/R(x)+1/2)
A(t)=1/2+3/2 ST(2t-1/2)
r(x,t)=R(x)-A(t)b(u)ψ(x)/64.
```

All functions are smooth (R strictly positive); `0≤b,ψ≤1`, `1/2≤A≤2`, and `b=0` for `|u|≥1`. Since `0≤R−‖x‖≤1/10` and `0≤A b ψ/64≤1/32`, `|r−‖x‖|≤1/10<1/8`, so r proper. The bottom/top collars `t<1/4`, `t>3/4` have exact r-independence (A constant); use `f=t`. Choose cuts `c_k` in `(k+1−1/6400,k+1+1/6400)` outside the union of critical-value sets of r on the smooth interior and its bottom and top restrictions; these sets have measure zero by Sard, so each interval contains such a value. Then cuts satisfy all strict-monotonic, positioning, separation, and regularity fields of `exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d`. For the first cut write `σ=64(c_0−1)`, so `|σ|<1/100`.

**Bottom separation at c₀.** At `u=1/8` the two outer ST factors equal 1 and the two valley ST factors each equal 1, hence `b=1/10`. At `t=0` we have `A=1/2`, so `64(r−1)≥1/8−1/20=3/40>σ`. Thus the entire sphere `u=1/8` is absent from the bottom sublevel `r≤c₀`. The origin belongs to it (`R=1/10`, b=0), as does the point on the positive first-coordinate axis with `R=1+(1/3)/64`: at that point `b=ψ=1`, so `64(r−1)=1/3−1/2=−1/6<σ`. Consequently `Q={x in bottom sublevel | u(x)<1/8}` is clopen, contains the origin, and excludes this second point.

**First chamber is path connected.** Let `K={r≤c₀}`. Any point can be moved vertically upward to t=1 at fixed x, staying in K because A is nondecreasing. If its R≤c₀, radial contraction to the origin at t=1 stays in K since r≤R and R decreases under contraction. Otherwise bψ>0 and `|u|<1`; hence R is near 1 and `‖x‖/R>1/2`. At fixed norm, move x on its sphere toward the positive first-coordinate axis with first coordinate nondecreasing; explicitly write `x=ρ(s e₀+sqrt(1−s²)v)` with v unit perpendicular to e₀ (at poles choose any such v), interpolate s to 1. ψ nondecreases, so r nonincreases. On the positive axis in this shell ψ=1. Radially decrease R until R=c₀. For `u>.5`, b is nonincreasing as u increases (valley inactive), so decreasing u decreases `u−2b(u)`. For `σ≤u≤.5` outside valley `[1/16,1/6]`, b=1, giving `u−2b≤−1.5<σ`; inside valley b≥.1, giving `u−2b≤1/6−1/5=−1/30<σ`. Thus this radial segment stays in K, then contract to the origin as above. The origin at top connects vertically to its bottom point in K. In particular both separated bottom color witnesses are connected inside K, and every component of K meets bottom (cap-free). The point `(0,1/2)` provides the required interior point in K.

**Other chambers are grounded.** In the adjacent chamber `c₀≤r≤c₁` a point with bψ>0 has `R∈(1−1/64,1+1/64)` and can move at fixed norm toward the negative first-coordinate axis with x₀ nonincreasing, by the analogous sphere path. This makes ψ nonincreasing and r nondecreasing but `r≤R<c₁`; hence it stays in the chamber. On the negative axis ψ=0, so it can move vertically to top with r fixed. Points where bψ=0 can already move vertically at fixed x. Thus every component of this upward-grounded chamber meets the top. For all further chambers, r=R identically because if b≠0 then `r≤R<1+1/64<c₁`; their slices are products and vertical paths ground them at the required end. These are exactly all three cap-free clauses.

**Actual Morse source and contradiction.** The compiled `exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d` takes these chosen r,cuts and f=t with the above regular collars and cap-free clauses; it returns an actual strict wall-trapped no05 S,C with `S.Wctrl=a2Euc4Wctrl`, `S.r_sm=r`, `S.slabCut=c`, local distinctness and cap-free. It uses the real Morse perturbation/self-indexing and already gated complete zero/five elimination, not a new postulate. Projecting any cylinder path to either end horizontally moves r by less than 1/4, since both points have the same horizontal norm and each r differs from it by less than 1/8. Hence `HasControlledEndPaths5D S.toBoundedSpread 1`. The first radial chamber is exactly `slabWindow S 0 0 = K`. If the universal strict trade held, its output would retain the SAME r and cuts and have only indices 2,3. But `w2_no_pure23_same_walls_of_merging_bottom_colors` contradicts the clopen Q and connected witness proved above. This proves the proposed *universal fixed-wall prepared-source* trade is false. The mathematical argument uses the book's ordered Morse handle attachments (BKKPR Ch.20 §20.1 p.284) and the compiled crossing-of-critical-level color sweep; no new assertion of a Morse construction on the chosen radius is left unproved beyond specializing the compiled chosen-radius producer to the explicit model. A1's distinct task is a fully compiled instantiation of this model. `w2_tradeCounter_euc4_controlledEndPaths` and `w2_not_wallTrappedOneFourTrade_of_euc4_model` compiled in `W2TradeCounterCriterion5D` (3784 jobs, standard axioms), so the actual formal model consumer is ready.

**Repair.** Decision 14a allows a corrected statement under a new name. Use `W2PreparedLeveledTrade5D` from actual prepared strict no05 data after the already gated A5e same-level theorem. Preserve exact Wctrl and r_sm, but output a bounded-spread Morse field with vertical collars, not a fixed-wall strict field; no artificial chamber topology is required. `bkkpr20Step1BObligation5D_v2_of_leveledTrade` is the compiled actual consumer, and `w2_leveledTrade_of_already_pure23` proves its branch when the source has no bad indices. `w2_spread_of_height_scheduled_gap_blocks` proves uniform spread for finite height-layer scheduled compact radial block edits using the original field spread in each layer; actual geometric lower/upper moves still open. This is a change in the internal hypothesis only, not the frozen V2 obligation.

## Dependency chain, verified against declarations

| Link | Status | Declaration and remaining input |
|---|---|---|
| Capped data → proper radial control and bottom tracking | PROVED | `exists_proper_control_map_cappedCylinder_with_L0` (SimplyConnectedOrientationAndL0Control5D); stronger `exists_proper_control_map_cappedCylinder_with_L0_and_topPaths`. |
| Control → initial self-indexed Morse structure + collars | PROVED | `exists_wall_trapped_self_indexed_structure_with_L0_and_boundaryCollar_5d`; stronger `exists_capFree_wallTrapped_selfIndexed_with_collar_5d` with small radius and alternating cap-free slabs. Initial wall-trapping is used only as a source, not demanded after surgery. |
| Exact local Morse models for existing critical points | PROVED | `exists_morseGrad2_adapted_structure_5d` (ZeroFiveElimination5D); preserves control/collar and wall signs. W2 `W2PreparedInitial5D.exists_exact_morse_balls` transfers these models to the actual verticalized field, shrinking their closed balls. |
| Initial bounded spread | PROVED | `WallTrappedSelfIndexedStructure.toBoundedSpread`, `CappedBoundaryCollarData5D.toBoundedSpread` (OneFourTradingAndSameLevel5D); W2 `w2_weak_wall_spread_le_four` and `exists_w2_verticalized_boundedSpread_5d` give spread ≤4 after verticalization. `exists_w2_preparedInitial_5d` chains all initial preparation. |
| Controlled paths on ends | PROVED | `hasControlledEndPaths5D_of_L0_and_topPaths`. |
| Controlled joining paths from critical points to the regular lower/upper bands | PROVED (continuation 1) | `w2_exists_controlled_join_below_zero`, `w2_exists_controlled_join_above_five`, `w2_critical_radial_neighborhoods_locallyFinite` in W2ControlledJoiningPaths5D. Each path is in the true interior, stays within radius 1/2 of its start, and the entire critical-indexed family admits locally finite radial neighborhoods. |
| Actual locally finite 0/1 cancellation, and complementary 4/5 cancellation | **CLOSED** | `w2_cancel_one_zero_wallTrapped`, `w2_eliminate_one_five_wallTrapped`, `w2_eliminate_all_zero_five_wallTrapped` eliminate all extremal critical points on the actual cap-free source, maintaining all wall signs and prescribed maps. |
| Cancellation with bounded spread, once the isolated pairs and barriers exist | PROVED (conditional) | `exists_simultaneous_milnor_cancellation_5d`, `exists_boundedSpread_simultaneous_cancellation_of_flowBox_5d`, `exists_uniform_spread_of_flowBox_edits_5d`. W2 wraps these in `W2CancellationBatch5D.realize`, `W2CancellationResult5D.no05`, `W2CancellationBatch5D.realize_no05`. |
| Actual capped data → no05 cap-free source → vertical bounded-spread no05 | **CLOSED** | `exists_w2_no05_capFree_wallTrapped_topShellPaths_5d`, `exists_w2_no05_initial_topShellPaths_5d` preserve tracking and controlled end paths. |
| Global controlled trade 1→3 and 4→2 | MISSING actual geometry | `W2PreparedLeveledTrade5D`; local raw, loop and analytic ingredients proved, complete actual trades and global spread assembly open. |
| Same-level rearrangement before trades | **CLOSED** | `Poincare4DModern.Accept.a5e_closed : W2WallTrappedSameLevel5D_A1`; lead gate passed. Preserves control, radius, cuts, wall widths, critical indices and set. |
| Convert pure same-level 2/3 structure to final input | PROVED | `BoundedSpreadMorseStructure5D.toPure23`, `BoundedSpreadBoundaryCollar5D.toPure23`. |
| Unit verticality of boundary-collar field | PROVED in W2 | Initially missing; now `exists_w2_verticalized_boundedSpread_5d` constructs it and preserves critical germs. `W2CollarVertical5D.transfer` and `W2SurgeryPlan5D.realize` preserve it through every certified surgery. |
| Vertical collar → regular 2/3 package | PROVED (conditional) | `BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d`, and `exists_boundedSpreadCobordismPackage_of_collar_preserving_edit_5d`. |
| Already leveled source → pure 2/3 package plus exact original tracking | PROVED conditional on sole trade | `bkkpr20Step1BObligation5D_v2_of_leveledTrade` applies gated same-level theorem, then sole trade, then exact V2 package/path assembly. |
| S2 prescribed-control actual middle shell paths | PROVED conditional on already constructed pure23 structure with vertical collar and chosen top shell property | `w2_middleShellPaths_of_verticalCollar_5d`, `exists_w2_preparedInitial_topShellPaths_5d`, `step1B_of_v2`; no added residual. |

Initial typing audit: no evident contradiction in the frozen bounded-spread structure/package; properness belongs to the radial map, not bounded height. The control/tracking clause already has an unconditional producer. Legacy wall-trapping after surgery and height same-leveling should not be used as hypotheses.

## Typing attack

* The height of the real capped cylinder is bounded between `-1/2` and `11/2`. It could not itself be proper on a noncompact cylinder, but the frozen type does **not** require that: the proper exhaustion is `r_sm`, close to the proper control map. The height is Morse on the open interior only. The regular package works with compact radial truncations, which is compatible with infinitely many critical points.
* A strict alternating radial derivative at every point of a wall band conflicts with unit verticality on any open collar intersecting that band: the radius is independent of height there. One cannot impose verticality while retaining the old strict wall signs. The bounded-spread type does not require those signs. W2 replaces the strict signs by weak signs on the entire positive-width wall bands and proves the no-crossing bound even with the weak signs. Thus the actual verticalization meets the frozen spread type rather than silently strengthening the legacy type.
* The bottom tracking inequality is exactly the one obtained by the preexisting proper-control-map construction; it is independent of the subsequent height edits as long as Wctrl is preserved. The `BoundedSpreadCobordismPackage5D` fields are produced by the compiled vertical-collar assembly theorem; this removes the previously missing extended-field input (N8), without a claim that arbitrary collar mixtures preserve spread.
* No contradiction to the frozen target itself was found. In particular the cap and regular-package fields are not an extra independent hypothesis once the pure same-level structure with vertical collars has been realized. No change of frozen type proposed under RULES §7.
* The old `ZeroFiveElimination5D` header advertises further stages through a top-level proof of the wall-trapped 0/5 elimination statement. The actual file ends after the adaptation theorem and axiom prints; there is no such unconditional producer. Do not rely on header claims.

## What is new and what remains

### N8 and the local-normal-form part of N10

`BKKPR20_Step1_W2Verticalize5D.lean` proves a unit-vertical interior field and its radius/height derivatives on old collars. A smooth two-set partition of unity on the whole capped cylinder gives a convex combination with the original field, unit vertical on smaller collars covering both boundary components. Outside the supported collar edit the field is identical. The radius derivative in the mixture is the old derivative multiplied by a nonnegative scalar; on the thick alternating walls it thus has the correct weak sign. The new weak wall lemma uses a first-hitting-time and mean-value argument: crossing a wall from below would force a positive derivative in its band, incompatible even with nonpositivity. Analogously for crossing from above. The same alternating-cut argument yields spread at most 4. Strict ascent of the mixed field away from critical points follows from the original ascent and from strict vertical ascent wherever the cutoff is nonzero. The support of the cutoff lies in regular collars, so each critical point has an open neighborhood on which the original field is unchanged.

`exists_w2_preparedInitial_5d` produces the cap-free, locally adapted, unit-vertical bounded-spread input with bottom-homotopy tracking and controlled end paths from the actual capped data at clamped radius. `W2PreparedInitial5D.exists_exact_morse_balls` proves the maximal-atlas Morse chart and exact `morseGrad2` model on a closed ball for every critical point of the resulting field; it does not assume their heights are equal.

### Continuation 1: concrete zero/five geometry and analytic inputs (compiled)

The zero/five stage is now **CLOSED from the stated capped-cylinder data**. The following compiled chain establishes actual geometry rather than replacing one unproved input by another.

| New declaration or module | Concrete proved result |
|---|---|
| `w2_exists_controlled_join_below_zero`, `w2_exists_controlled_join_above_five`, `w2_critical_radial_neighborhoods_locallyFinite` (W2ControlledJoiningPaths5D) | The prescribed end homotopies have smooth-radius displacement <3/8. Vertical compression + a compact tube lemma yields an actual path in the genuine open interior from each point to height below -1/4 or above 21/4 within radial distance <1/2; critical-indexed neighborhoods locally finite in the whole cylinder. |
| `exists_w2_smooth_bottom_joining_family`, `exists_w2_smooth_top_joining_family` | Actual locally finite families of smooth curves in those half-unit neighborhoods, with regular endpoints. |
| `w2_exists_smooth_embedded_arc_avoiding_2d_trace_5d` | 5D smooth embedded arc along any path in an open set, avoiding closed countable smooth 2D traces and fixing endpoints. Generalized the local Sard perturbation argument from dimension four; no general-position existence assumption. |
| `w2_exists_rooted_cancellation_forest`, `w2_reachable_of_clopen_grounded_pieces` (W2Forest5D) | Finite rooted incidence forest with injective choices of edge labels and strictly decreasing distance rank, from grounded components; finite remaining set has a leaf. |
| `exists_w2_singleLevel_core_attachment` (W2SlabCoreAttachment5D) | Actual embedded Morse cores in compact downward-trapped chambers, centers enumerate critical set, exact core height, retraction onto sublevel plus cores. |
| W2SlabColor5D, W2SlabColorSweep5D | Clopen color extension over actual compact core pieces; higher-index connected attaching spheres cannot merge distinct colors. Finite critical-level sweep either extends a color or gives an actual embedded nonloop index-one core with differently colored attaching endpoints. |
| `exists_w2_merging_core_of_min_in_grounded_slab` (W2SlabColorEnds5D) | Mark the local index-zero minimum component; compact top clamp and capfree grounding rule out its color extending all the way through the chamber. Hence an actual merging index-one core exists. This is still a topological core, not yet the selected isolated gradient trajectory. |
| W2ExtremalFlow5D, W2ExtremalStableBranches5D, W2ExtremalFiniteTrap5D, W2ExtremalPairTransits5D | Compact cutoff complete flows, flow agreement, critical accumulation and convergence in a finite compact critical trap, exact local stable axes and incoming saddle branches, exponential index-zero backward rays; forward transit for nonconnecting rays in isolated 0/1 band provided the actual connector and other branch passage are known. |
| W2ExtremalBarrierConstraint5D | A first-integral cutoff on the height plateau must be constant along an orbit remaining in it; connected critical neighborhoods on such an orbit cannot be assigned disjoint boxes. This identifies a restriction on a proposed flow-box construction, not a contradiction to the frozen obligation. |
| `w2_exists_compact_height_normalization`, `w2_exists_invariant_flowBox_cutoff`, `w2_flowBoxBarrierData_of_normalized_tubes` | Produce horizontal invariant cutoffs from actual compact normalized transit tubes. Projection x ↦ Φ(v−F(x), x) is smooth and locally invariant by the flow law and unit height speed; bump on its compact projected set gives the desired cutoff. The product support lies in the compact buffered flow tube. |
| `w2_exists_finite_boundedSpread_cancellation_5d` | For a finite family of actual geometric pairs, no flow-box certificate or stipulated postspread needed. Assign each support its own finite layer; derive (N+1)R+Nd and perform actual cancellation, preserving control, shrinking old collars, and preserving both height and vector-field germs at all surviving critical points. |
| `w2_move_wallTrapped_critical_within_index_band` and `exists_w2_distinct_capFree_wallTrapped_selfIndexed_with_collar_5d` | Same-index local reorderings already available internally: exposed up/down shifts with all other critical values unchanged, local distinctness, compact support in 5-slab block. Actual capfree initial constructor retains this local distinctness, rather than assuming it. |
| `w2_exists_grounded_downward_window`, `exists_w2_merging_core_for_any_min` (W2GroundedChambers5D) | Every actual minimum has a merging 1-core in a downward-trapping window of at most three slabs: a cap-free descending slab or an expanded ascending slab, using the <3/8 controlled homotopy. |
| `exists_w2_exclusive_merging_core_of_min_in_grounded_slab`, `exists_w2_exclusive_merging_core_gap_of_min_in_grounded_slab` (W2SlabColorExclusive5D, W2SlabColorGap5D) | The finite clopen sweep retains the marked minimum as the only minimum in the color, excludes all heights below the marked minimum, and provides a critical-free gap beneath the merger. |
| W2BackwardBasinDensity5D | Countable positive-index backward basins have empty interior by lower-dimensional smooth parametrizations, also on an open transverse section. |
| W2ExtremalColorShift5D | Extend the lower clopen color to the strict critical sublevel by coherent regular-band deformations; transferring it by strict-sublevel inclusion retains arbitrarily small opposite core arms at the new critical height. Index-one negative cones are convex, and color is constant within each cone. |
| `w2_lower_wallTrapped_critical_preserve_incidence` (W2IncidenceReordering5D) | Actual downward finite same-index rearrangement with preservation of the new strict-critical-sublevel inclusion in the old one, additive Morse-height germ at the moved critical, and identity at all new heights ≤ the prescribed lower bound. This adds the incidence control needed for the merging-core argument, instead of postulating it. |

| W2ExtremalColoredAxes5D, W2ExtremalColoredTraps5D | Actual opposite signed exact chart stable axes and compact backward trapping: colored branch converges to the marked minimum, the other transits to the prescribed lower level. Backward convergence forces an actual finite connector from every sufficiently small outgoing sphere at the minimum. |
| W2PrimarySlabConnector5D | One-way primary-slab trapping and thick-wall avoidance for a connecting segment with both endpoints in the same primary slab. Provides an open wall-free primary neighborhood for the whole compact connector. |
| W2WallSafeCancelChart5D, W2WallSafeCancelSetup5D, W2WallSafeCancel5D, W2WallSafeCancelRotated5D | Actual Milnor cancellation refined so that the compact **field** support lies in a prescribed open neighborhood of the connector and its Morse balls, even when the compact height saturation leaves that neighborhood. This is the geometric distinction permitting strict wall signs to survive. Rotated version accepts arbitrary unit connecting directions. |
| `w2_wallTrapped_of_wallSafe_cancellation_5d` and `w2_wallTrapped_of_reverse_wallSafe_cancellation_5d` | Compiled lift of the raw wall-safe cancellation and its reverse to the actual wall-trapped capped cylinder, preserving Wctrl, radius, cuts, wall widths, indices, distinct critical values, surviving germs, and compact support. |
| W2LocalExtremalPreparation5D | Actual compact rearrangements putting a selected critical point above/below all other points of its index in any bounded radial cutoff; compact exact Morse model alignment in any prescribed wall-free open neighborhood; openness of the union of regions avoiding all thick walls. |
| W2ExtremalAnnularFlow5D, W2ExtremalSphereTransits5D, W2ExtremalAnnularConnector5D | Actual compact cutoff with agreement on a buffered annular height band, both-time spread and downward chamber confinement; all Milnor sphere transits in an isolated 0/1 strip given the opposite-colored connector; from the correct opposite stable axes and color, a complete compact cutoff flow, finite connector, positive derivative along it, and opposite branch lower transit. |
| `w2_exists_marked_strict_core`, W2RadialLocality5D, W2PairCharts5D | Actual oriented embedded one-core on the strict old sublevel with the marked lower height bound. Uniform radial bounds for compact slab windows and five-slab shifts; exact aligned Morse balls in disjoint prescribed open neighborhoods. |
| `w2_exists_prepared_zero_pair` (W2ZeroPairPreparation5D) | **Compiled full preparation for ANY actual index-zero critical point** on the cap-free wall-trapped source with local distinctness. It raises the marked min, constructs a genuine merging index-one core, lowers that index-one saddle preserving strict incidence, aligns exact Morse charts, supplies the opposite true/false branch colors, and excludes all other criticals in the buffered annular band. The cumulative support is compact with radius ≤12 around the min; all critical points and maps are unchanged until the cancellation itself. |
| W2DirectedSlabRegular5D, W2DirectedSlabCoreAttachment5D, W2DirectedSlabColorGap5D, W2UpperGrounded5D, W2MarkedReverseStrictCore5D | Compiled actual reverse-height Morse structures on the same manifold (no exchange of the distinct end manifolds), reverse chart and field, top-grounded expanded windows, actual reflected core attachments, and complementary marked 4/5 merging core with strict clopen color. |
| W2ExtremalDirectedAnnularFlow5D, W2ExtremalDirectedConnector5D, W2ExtremalRotatedSphereTransits5D | Both time orientations and either sign of the one-dimensional stable axis, arbitrary outgoing minimum unit direction, and all required strict Milnor sphere transit conditions. |
| `w2_cancel_prepared_zero_pair`, `w2_cancel_one_zero_wallTrapped` | **Actual compact 0/1 Milnor cancellation for any marked critical minimum**: signed connecting direction, actual transits, wall-free vector-field support, compact height support, surviving critical set decreases and remains locally distinct. Complete preparation+edit support lies within radius 12 of the original minimum. |
| `exists_w2_wallTrapped_decreasing_critical_limit`, `w2_eliminate_wallTrapped_from_local_moves` | Countable locally finite iteration enumerating only the initial critical set. Supports of bounded radial width are locally finite in the entire capped cylinder; the actual smooth limit retains common walls and exact indices, the critical set is the intersection of stage critical sets, and local distinctness persists. |
| `w2_eliminate_all_zero_wallTrapped` | **Index-zero elimination CLOSED** from the cap-free initial source and δ≤1/8. No isolation, flow-box, global spread, or surgery-plan hypothesis. The resulting field still has all original strict wall signs; the final verticalization may be delayed until after both extrema have been removed. |
| `w2_raise_wallTrapped_critical_preserve_incidence`, `w2_exists_prepared_five_pair`, `w2_cancel_prepared_five_pair`, `w2_eliminate_one_five_wallTrapped` | **Actual compact 4/5 cancellation**, by genuine height reflection on the same capped cylinder, not interchange of its ends; the same uniform radius-12 bound and preservation of walls, control maps, surviving criticals and distinctness. |
| `w2_eliminate_all_zero_five_wallTrapped`, `exists_w2_no05_capFree_wallTrapped_topShellPaths_5d`, `exists_w2_no05_initial_topShellPaths_5d` | **Both extremal indices eliminated in a single locally finite enumeration**, with strict walls preserved. The actual initial producer and subsequent verticalization retain the original tracking and both end paths. The strict preparatory output is available to A2 before verticalization. |
| `bkkpr20Step1BObligation5D_v2_of_w2TradesAndLevels` and `Accept.step1B_closed` | **First residual removed**. The adopted V2 target now follows from the two geometric residuals assigned to A2 and A1. Both consumer and exact acceptance build succeeded (3778 jobs). |

The prescribed single-target builds of the above modules succeeded. Logs: `build-joining-paths.log`, `build-embedded-arcs.log`, `build-forest.log`, `build-slabcore.log`, `build-slabcolor.log`, `build-slabsweep.log`, `build-slabends.log`, `build-extremal-flow.log`, `build-extremal-pair.log`, `build-extremal-barrier-constraint.log`, `build-flowbox-cutoffs.log`, `build-finite-cancellation.log`, `build-distinct-initial.log`, `build-groundedchambers.log`, `build-slabexclusive.log`, `build-slabgap.log`, `build-backwarddensity.log`, `build-extremal-color-shift.log`, `build-incidence-reorder.log`. Every successfully printed new declaration lists only [propext, Classical.choice, Quot.sound].

The strict-wall cancellation construction permits the height-support saturation to cross the walls while keeping the vector-field support (the straightening near the saddle and thin connecting box) in the primary slab. This distinction is used in the proof of both extremal moves. The compact cancellation and countably locally finite global limit are compiled, as are the reflected upper moves. Decision 7 assigns the remaining 1/4 and same-level geometry to A2 and A1.

### Local surgery and global spread

* `W2CancellationBatch5D` records the exact local Milnor cancellation data and the extra finite-layer flow-box input. It does **not** postulate an edited Morse structure, its spread, its regular cobordism, or final tracking. `W2CancellationBatch5D.realize` derives all the global outputs of the existing cancellation theorem. `W2CancellationResult5D.no05` proves that covering all extrema removes all extrema; `W2CancellationBatch5D.plan_no05` converts that coverage to a geometric plan.
* `W2LocalEditCertificate5D` allows aggregate local surgery: the compact supports (locally finite even in the whole cylinder), local control diameters, finite layers, cutoffs, edited interior height and vector field, and critical/positivity facts, but **no new spread hypothesis**. Its realization supplies a global bounded-spread structure, unchanged Wctrl/r_sm, and smaller collars with old field agreement, by `exists_boundedSpread_flowBox_interiorEdit_5d`. A region can contain many sequential handle moves; no uniform bound on their number within a region is assumed. The certificate requires the barrier construction for the resulting local edits; it does not prove that each such family exists.
* `W2SurgeryPlan5D` is a well-founded inductive plan, with a base case whose index/height goal is already met, an actual cancellation batch, or a general local edit certificate followed by a continuation for the realized data. Its induction theorem gives the global structure, controlling radii under all rounds. In particular, collars shrink with field agreement and are still vertical by `W2CollarVertical5D.transfer`. This handles single batches, successive batches, and aggregate compact edits without assuming that all extrema can be cancelled in one globally disjoint matching. Each round changes the spread bound to `(N+1)R+Nd`; the bound is finite along each realized well-founded plan.
* N9's *analytic bound* is thereby used for actual local edits, not assumed as a universal post-edit spread property. The existence of geometric finite-layer barriers for the required surgeries is still part of the residuals. N10's local normal forms are supplied initially. The global selection and transit/uniqueness conditions for the extremal pairs are now proved by the strict-wall route; other surgeries still require their own geometric construction.

### Named residual (ONE remains)

`W2PreparedLeveledTrade5D` — actual prepared no05 strict source, already exact same-level, bounded-spread pure23 output with same Wctrl/r and vertical collars. The prior `W2WallTrappedOneFourTrade5D` is false by the concrete mathematical model, with full formal model being constructed by A1. The repaired exact V2 consumer is compiled. The remaining geometric work is actual controlled lower and upper trading and uniform spread; fixed walls are not required. The new height schedule analytic theorem removes circular spacing for finite color twists, but no global trade claimed. Same-level is CLOSED by A5e and already gated.

### Literature grounding and OAI reuse

Read local BKKPR (2021), Ch. 20 §20.1 p. 284, where the compact smooth h-cobordism argument explains elimination, 1/4 handle trading, and an ordered 2/3 decomposition. Freedman–Quinn (reformatted 2013), §7.6 p. 115 refers to controlled handle manipulation (Quinn [92], §6.3) giving 2/3 handles, and §7.7 pp. 115–117 treats proper h-cobordisms. These support the intended geometry but do not directly furnish the particular exact locally finite certificates demanded by the Lean proof. No book text copied.

Checked vendored OAI compact handle moves: `OAI.DifferentialTopology.Handles.IndexedSurgeryBatch.remove_zero_handles` (CancelZeroHandles.lean:155) and `SortedTrace.middle_handle_decomposition` (MiddleHandles.lean:145). They work on compact abstract trace decompositions and need extension facts about the levels; they do not give embedded geometric edits of the original capped cylinder with flow-line spread and boundary agreement. No false adapter claimed. Reused the actually applicable `DiffTop` smooth/Morse/gradient-flow and prior Step 1 machinery instead.

## Decision 8/9 — concrete non-vacuity (PROVED)

`Poincare4DModern/Outer/BKKPR20_Step1_W2NonVacuity5D.lean` contains `bkkpr20_step1B_package_nonvacuous`, a genuine nonempty instance on `CappedCylinder (Set.univ : Set Euc4)` with at least one 2-handle and one 3-handle (both actual slab index families inhabited). The model source has actual proper end maps and homotopies (`w2ModelCappedEndData`), chosen proper `Wctrl`, smooth horizontal radial function, and globally vertical regular height `6t−1/2`. In `W2NonVacuityBirth5D`, the local compact 2/3 birth is performed at `(0,1/2)`, the two new critical values are normalized by the actual smooth monotone `w2_exists_pair_height_normalization` to *exactly* 2 and 3, the unedited vertical collar agreements are preserved, and a uniform spread bound and actual regular cobordism package are obtained. This is not just a model of the individual Morse chart or a vacuous empty index type.

Exact theorem (full statement):

```lean
theorem bkkpr20_step1B_package_nonvacuous :
    ∃ S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
        (Homeomorph.Set.univ Euc4) w2ModelRadius,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 2 n)) ∧
      Nonempty (Σ n : ℕ, Fin (S.slabCount 3 n))
```

`PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Outer.BKKPR20_Step1_W2NonVacuity5D`: success, 3736 jobs (`build-nonvacuity-concrete.log`); `build-nonvacuity-source-3.log` and `build-nonvacuity-birth.log` are successful too. Exact output:
```
'Poincare4DModern.Outer.bkkpr20_step1B_package_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This passes the concrete-package witness requirement for Step 1B, without discharging the trade residual.

## Acceptance

Current exact acceptance source (REDUCED, one repaired residual):

```lean
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Poincare4DModern.Accept.A5e

theorem Poincare4DModern.Accept.step1B_closed
    (hTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D) :
    Poincare4DModern.Outer.BKKPR20Step1BObligation5D_v2 :=
  Poincare4DModern.Outer.bkkpr20Step1BObligation5D_v2_of_leveledTrade
    hTrade Poincare4DModern.Accept.a5e_closed

#print axioms Poincare4DModern.Accept.step1B_closed
```

`PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.S1B`
**exit 0**, 3785 jobs (`build-accept-leveled-trade.log`); final pause audit rebuild `build-accept-pause-final.log` also exit 0, 3785 jobs. Exact output:
```
'Poincare4DModern.Accept.step1B_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Files touched and verification

New Lean source files for this lane (100 fresh compiled modules, including both continuations):
- `Poincare4DModern/Outer/BKKPR20_Step1_W2BackwardBasinDensity5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2CancellationBatch5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ChamberCancellation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ControlledJoiningPaths5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2CriticalReordering5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2DirectedSlabColorGap5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2DirectedSlabCoreAttachment5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2DirectedSlabRegular5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2DistinctInitial5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2EmbeddedJoiningArcs5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalAnnularConnector5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalAnnularFlow5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalBarrierConstraint5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalColorShift5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalColoredAxes5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalColoredTraps5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalDirectedAnnularFlow5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalDirectedConnector5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalFiniteTrap5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalFlow5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalJoiningArcs5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalPairTransits5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalRotatedSphereTransits5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalSphereTransits5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ExtremalStableBranches5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2FiniteCancellation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2FivePairCancellation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2FivePairPreparation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2FlowBoxCutoffs5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2Forest5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2GroundedChambers5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2IncidenceReordering5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2LocalEdits5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2LocalExtremalPreparation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2LocallyFiniteCancellation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2MarkedReverseStrictCore5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2MarkedStrictCore5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2MiddleShellPaths5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2NonVacuity5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2NonVacuityBirth5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2NonVacuityHeight5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2NonVacuitySource5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ObligationV2_5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2PairCharts5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2PrimarySlabConnector5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2RadialLocality5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2Reduction5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ReverseWallSafeCancelAssembly5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SlabColor5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SlabColorEnds5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SlabColorExclusive5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SlabColorGap5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SlabColorSweep5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SlabCoreAttachment5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SmoothJoiningCurves5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2SurgeryPlan5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthAssembly5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthBoundedAssembly5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthBoundedRaw5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthHeightShift5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthMorseSphereTransits5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthPairTransits5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeBirthRaw5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeConsumer5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeCounterCriterion5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeCounterSource5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeCounterSourceGradient5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscBottomBridge5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscBottomCollar5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscCrossingArc5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscDirection5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscFill5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscFlowTrace5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscLowerDescent5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeDiscProjection5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeHeightSchedule5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeIteration5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeLimit5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeMiddleHomotopy5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeNoCrossingSpread5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradePairHeight5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeRadialSchedule5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeStatement5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2TradeWallObstruction5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2UpperGrounded5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2UpperIncidence5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2V2AfterExtremalClosure5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2Verticalize5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallSafeCancelAssembly5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallSafeCancelChart5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallSafeCancelRotated5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallSafeCancelSetup5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallSafeCancellation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallTrappedIteration5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2WallTrappedLimit5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ZeroElimination5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ZeroFiveClosure5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ZeroPairCancellation5D.lean`
- `Poincare4DModern/Outer/BKKPR20_Step1_W2ZeroPairPreparation5D.lean`
- `Poincare4DModern/Accept/S1B.lean`

**IN PROGRESS, NOT COMPILED:** no unfinished S1B Lean source files; all 100 W2 Step 1 modules have fresh compiled objects. Missing geometry is precisely the residual and restart steps above. No unfinished proof is imported.

All 100 lane-owned W2 Step 1 modules now have fresh compiled objects, including historic/alternate-route modules not used by current acceptance. Report and logs under `coord_lead/W2/S1B/`, with required handoffs appended to `INTERFACE_NOTES.md`. No root imports added; no Lean files from outside this lane edited; the lane-owned incidence-reordering file was extended additively, and its importers were checked. The authorized Step1B V2 adds exactly the S2 path Prop; frozen bridge and master unchanged. The declaration and implication are announced in INTERFACE_NOTES. No external messages, pushes, Lake clean/update or global builds.

Builds (one lane build at a time, single targets, prescribed PATH):
```sh
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.S1B
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.S1B
```
Import compatibility check (`build-imports.log`): successful (3702 jobs).
Verticalization (`w2vertical_build.log`): successful (3686 jobs, final module 3.0 s).
Integrated acceptance (`build-accept.log`): successful (3707 jobs).
Initial checkpoint after adding exact normal-form extraction (`build-accept-exact-germs.log`): successful (3707 jobs, final module 2.0 s). Historical V2 checkpoint (`build-accept-v2.log`): successful (3729 jobs, final module 2.7 s). Only linter warnings (e.g. unused section variable), no errors.

Successful single-target build logs (both continuations): `build-accept-after-samelevel.log` (3785 jobs), `build-accept-after05.log` (3778 jobs), `build-accept-exact-germs.log` (3707 jobs), `build-accept-final-audit.log` (3778 jobs), `build-accept-leveled-trade.log` (3785 jobs), `build-accept-pause-final.log` (3785 jobs), `build-accept-trade-repaired.log` (3780 jobs), `build-accept-v2.log` (3729 jobs), `build-accept.log` (3707 jobs), `build-backwarddensity.log` (3708 jobs), `build-chamber-cancellation.log` (3705 jobs), `build-directed-color.log` (3666 jobs), `build-directed-core.log` (3665 jobs), `build-directed-regular.log` (3664 jobs), `build-distinct-initial.log` (3687 jobs), `build-embedded-arcs.log` (3709 jobs), `build-extremal-annular-connector.log` (3719 jobs), `build-extremal-barrier-constraint.log` (3708 jobs), `build-extremal-color-shift.log` (3656 jobs), `build-extremal-colored-traps.log` (3716 jobs), `build-extremal-directed-rotated.log` (3726 jobs), `build-extremal-flow.log` (3707 jobs), `build-extremal-joining-arcs.log` (3710 jobs), `build-extremal-pair.log` (3710 jobs), `build-finite-cancellation.log` (3695 jobs), `build-five-pair-cancel.log` (3748 jobs), `build-five-pair-prep.log` (3733 jobs), `build-flowbox-cutoffs.log` (3693 jobs), `build-forest.log` (2796 jobs), `build-groundedchambers.log` (3577 jobs), `build-imports.log` (3702 jobs), `build-incidence-reorder.log` (3687 jobs), `build-joining-paths.log` (3707 jobs), `build-local-extremal-prep.log` (3689 jobs), `build-locally-finite-cancellation-2.log` (3706 jobs), `build-marked-strict-core.log` (3720 jobs), `build-nonvacuity-birth.log` (3734 jobs), `build-nonvacuity-concrete.log` (3736 jobs), `build-nonvacuity-source-3.log` (3687 jobs), `build-pair-charts.log` (3690 jobs), `build-primary-slab.log` (3692 jobs), `build-radial-locality.log` (3694 jobs), `build-reverse-strict-core.log` (3724 jobs), `build-reverse-wall-safe-assembly-2.log` (3699 jobs), `build-slabcolor.log` (3571 jobs), `build-slabcore.log` (3570 jobs), `build-slabends.log` (3576 jobs), `build-slabexclusive.log` (3578 jobs), `build-slabgap.log` (3579 jobs), `build-slabsweep.log` (3572 jobs), `build-trade-birth-height-shift-2.log` (3700 jobs), `build-trade-birth-raw.log` (3696 jobs), `build-trade-birth-sphere-transits-5.log` (3718 jobs), `build-trade-counter-criterion-2.log` (3784 jobs), `build-trade-counter-gradient.log` (3686 jobs), `build-trade-counter-source.log` (3778 jobs), `build-trade-disc-bottom-bridge-4.log` (3708 jobs), `build-trade-disc-bottom-collar-2.log` (3720 jobs), `build-trade-disc-crossing-arc-4.log` (3726 jobs), `build-trade-disc-direction-2.log` (3727 jobs), `build-trade-disc-fill.log` (3711 jobs), `build-trade-disc-flowtrace-4.log` (3730 jobs), `build-trade-disc-lower-descent-2.log` (3738 jobs), `build-trade-disc-projection-2.log` (3731 jobs), `build-trade-height-schedule-2.log` (3685 jobs), `build-trade-iteration.log` (3779 jobs), `build-trade-leveled-consumer.log` (3779 jobs), `build-trade-limit-2.log` (3688 jobs), `build-trade-middle-homotopy-3.log` (3780 jobs), `build-trade-no-crossing-spread-2.log` (3686 jobs), `build-trade-pair-height.log` (3701 jobs), `build-trade-radial-schedule-3.log` (3686 jobs), `build-trade-statement.log` (3777 jobs), `build-trade-wall-obstruction.log` (3778 jobs), `build-upper-grounded.log` (3668 jobs), `build-upper-incidence.log` (3688 jobs), `build-v2-2.log` (3728 jobs), `build-wall-safe-assembly-2.log` (3698 jobs), `build-wall-safe-cancel.log` (3664 jobs), `build-wall-safe-chart-2.log` (3657 jobs), `build-wall-safe-rotated.log` (3665 jobs), `build-wall-safe-setup.log` (3660 jobs), `build-wall-trapped-iteration.log` (3709 jobs), `build-zero-elimination.log` (3744 jobs), `build-zero-five-closure.log` (3776 jobs), `build-zero-pair-cancel-2.log` (3741 jobs), `build-zero-pair-prep.log` (3726 jobs), `w2vertical_build.log` (3686 jobs).

Frozen SHA-256, checked unchanged against RULES prefixes:

```
b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean
20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533  Poincare4DModern/Core/TwoScaleDETInterface4D.lean
6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123  Poincare4DModern/Core/TwoScaleProp16Interface4D.lean
d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a  Poincare4DModern/Final/MasterReduction.lean
e184ae98bf7e313fedd392c78cc12d1cd2ddf55a47b703241f4c58b03582d524  Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridgeV2_5D.lean
6c524fc057426fb2f1b37b137a0994e62a240aea621b0071f63c814ca907495e  Poincare4DModern/Outer/BKKPR20_Step1_W2ObligationV2_5D.lean
00f298817838c8eb02a006c083a45c2fb6879679d103cb8c98178a6094d3c4cd  Poincare4DModern/Final/MasterReductionV2.lean
```

### Exact current acceptance axiom output

```
info: Poincare4DModern/Accept/S1B.lean:10:0: 'Poincare4DModern.Accept.step1B_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Other new-theorem axiom outputs, unmodified from the successful build logs:
```
info: Poincare4DModern/Outer/BKKPR20_Step1_W2Verticalize5D.lean:467:0: 'Poincare4DModern.Outer.w2_weak_wall_spread_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2Verticalize5D.lean:468:0: 'Poincare4DModern.Outer.w2_verticalInteriorVF_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2Verticalize5D.lean:469:0: 'Poincare4DModern.Outer.exists_w2_verticalized_boundedSpread_5d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2LocalEdits5D.lean:108:0: 'Poincare4DModern.Outer.W2LocalEditCertificate5D.realizeResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2LocalEdits5D.lean:109:0: 'Poincare4DModern.Outer.W2LocalEditCertificate5D.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2LocalEdits5D.lean:110:0: 'Poincare4DModern.Outer.W2HasControlledEndPaths5D.congr_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2CancellationBatch5D.lean:197:0: 'Poincare4DModern.Outer.W2CancellationBatch5D.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2CancellationBatch5D.lean:198:0: 'Poincare4DModern.Outer.W2CancellationResult5D.no05' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2CancellationBatch5D.lean:199:0: 'Poincare4DModern.Outer.W2CancellationBatch5D.realize_no05' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2SurgeryPlan5D.lean:93:0: 'Poincare4DModern.Outer.W2SurgeryPlan5D.realize' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2SurgeryPlan5D.lean:94:0: 'Poincare4DModern.Outer.W2CancellationBatch5D.plan_no05' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2SurgeryPlan5D.lean:95:0: 'Poincare4DModern.Outer.W2CollarVertical5D.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2Reduction5D.lean:244:0: 'Poincare4DModern.Outer.W2PreparedInitial5D.exists_exact_morse_balls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2Reduction5D.lean:245:0: 'Poincare4DModern.Outer.exists_w2_preparedInitial_5d' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Outer/BKKPR20_Step1_W2Reduction5D.lean:246:0: 'Poincare4DModern.Outer.bkkpr20Step1BObligation5D_of_w2Plans' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Historical checkpoint appendix — full initial theorem statements and named residual definitions

All names below are in `Poincare4DModern.Outer`, with the section variables/instances declared in the corresponding source. In particular, apart from explicitly universal residual definitions, the shared geometry context is `{P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}`. The verticalization module also has the generic real-valued barrier lemma. The following statements are from the initial checkpoint; the active residual list is above. The statements are reproduced without proofs from the compiled sources. The certificate structure signatures are included so the geometric residuals are precise.

### BKKPR20_Step1_W2Verticalize5D.lean

```lean
private lemma w2_weak_upper_barrier_Icc {g : ℝ → ℝ} {T L η : ℝ} (_hT : 0 ≤ T) (hη : 0 < η)
    (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_neg : ∀ t ∈ Set.Ioo 0 T, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
    (h0 : g 0 < L) :
    ∀ t ∈ Set.Icc 0 T, g t < L

theorem w2_weak_wall_spread_le_four
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (heven : ∀ k w, |S.r_sm w.1 - S.slabCut (2 * k)| ≤ S.δ_wall (2 * k) →
      0 ≤ Y.lieDeriv (S.r_sm ∘ Subtype.val) w)
    (hodd : ∀ k w, |S.r_sm w.1 - S.slabCut (2 * k + 1)| ≤ S.δ_wall (2 * k + 1) →
      Y.lieDeriv (S.r_sm ∘ Subtype.val) w ≤ 0)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → CappedInterior U}
    (hγ : IsPosCollinearCurve Y γ a b) :
    |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ 4

theorem w2_verticalInteriorVF_collar
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (w : CappedInterior U) (hw : w.1 ∈ C.V₀ ∪ C.V₁) :
    (w2_verticalInteriorVF : SmoothVectorField 5 (CappedInterior U)).lieDeriv
      (S.r_sm ∘ Subtype.val) w = 0 ∧
    0 < (w2_verticalInteriorVF : SmoothVectorField 5 (CappedInterior U)).lieDeriv
      (S.F_self ∘ Subtype.val) w

theorem exists_w2_verticalized_boundedSpread_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.F_self = S.F_self ∧ S'.critIdx = S.critIdx ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
        tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S'.X_self.toFun w) =
          EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) ∧
      (∀ w : CappedInterior U, w.1 ∉ C.V₀ ∪ C.V₁ → S'.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
          ∀ x ∈ V, S'.X_self.toFun x = S.X_self.toFun x)

```

### BKKPR20_Step1_W2CancellationBatch5D.lean

```lean
structure W2CancellationBatch5D (S : BoundedSpreadMorseStructure5D hU D eU δ) where
  ι : Type
  W₀ : ι → Set (CappedInterior U)
  K_cut₀ : ι → Set (CappedInterior U)
  hW₀_open : ∀ i, IsOpen (W₀ i)
  hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i)
  hW₀_pw : Pairwise (Disjoint on W₀)
  hW₀_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W₀ i)
  X_cut₀ : ι → SmoothVectorField 5 (CappedInterior U)
  hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = S.X_self.toFun x
  hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0
  Φ₀ : ι → ℝ → CappedInterior U → CappedInterior U
  hΦ₀0 : ∀ i x, Φ₀ i 0 x = x
  hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x
  hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i))
  hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ
  k : ι → Fin 5
  p : ι → CappedInterior U
  q : ι → CappedInterior U
  a : ι → ℝ
  b : ι → ℝ
  r_p : ι → ℝ
  r_q : ι → ℝ
  s_p : ι → ℝ
  s_q : ι → ℝ
  T₀ : ι → ℝ
  hrp : ∀ i, 0 < r_p i
  hrq : ∀ i, 0 < r_q i
  hsp : ∀ i, 0 < s_p i
  hsp_lt : ∀ i, s_p i < r_p i / 4
  hsq : ∀ i, 0 < s_q i
  hsq_lt : ∀ i, s_q i < r_q i / 5
  hT₀ : ∀ i, 0 < T₀ i
  hFa_p : ∀ i, a i < S.F_self (p i).1 - (r_p i) ^ 2
  hFpq_lt : ∀ i, S.F_self (p i).1 + (r_p i) ^ 2 < S.F_self (q i).1 - (r_q i) ^ 2
  hFq_b : ∀ i, S.F_self (q i).1 + (r_q i) ^ 2 < b i
  hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x
  φ_p : ι → OpenPartialHomeomorph (CappedInterior U) Euc5
  φ_q : ι → OpenPartialHomeomorph (CappedInterior U) Euc5
  hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U)
  hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U)
  hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target
  hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target
  hp_zero : ∀ i, (φ_p i).symm 0 = p i
  hq_zero : ∀ i, (φ_q i).symm 0 = q i
  hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i
  hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i
  hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i))
  hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), S.F_self ((φ_p i).symm y).1 = S.F_self (p i).1 + morseQuad (k i).1 5 y
  hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), S.F_self ((φ_q i).symm y).1 = S.F_self (q i).1 + morseQuad ((k i).1 + 1) 5 y
  hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) S.X_self.toFun y = morseGrad2 (k i).1 y
  hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) S.X_self.toFun y = morseGrad2 ((k i).1 + 1) y
  hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i
  hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i))
  hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))))
  htrans : ∀ i, ∀ (P_ret : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P_ret 0 = 0 → τ 0 = T₀ i → HasFDerivAt P_ret L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P_ret w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0
  hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_p i).symm y)).1
  hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_q i).symm y)).1
  hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_q i).symm y)).1 < a i
  hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_p i).symm y)).1 < a i
  N : ℕ
  layer : ι → Fin N
  W : ι → Set (CappedInterior U)
  hW : ∀ i, IsOpen (W i)
  hW_disj : Pairwise (Disjoint on W)
  hW_lf : LocallyFinite W
  hW₀W : ∀ i, W₀ i ⊆ W i
  B : FlowBoxBarrierData5D W₀ W (S.F_self ∘ Subtype.val) S.X_self layer
  hχ_other : ∀ i j, i ≠ j → ∀ x ∈ W₀ j, B.χ i x = 0
  d : ℝ
  hd : 0 ≤ d
  hrW₀ : ∀ i x, x ∈ W₀ i → ∀ y, y ∈ W₀ i →
      |S.r_sm y.1 - S.r_sm x.1| ≤ d

structure W2CancellationResult5D {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) (C : BoundedSpreadBoundaryCollar5D S) where
  S' : BoundedSpreadMorseStructure5D hU D eU δ
  C' : BoundedSpreadBoundaryCollar5D S'
  K_supp : batch.ι → Set (CappedInterior U)
  Wctrl_eq : S'.Wctrl = S.Wctrl
  r_sm_eq : S'.r_sm = S.r_sm
  spread_eq : S'.R_spread = (batch.N + 1 : ℝ) * S.R_spread + batch.N * batch.d
  supports : ∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ batch.W₀ i ∧
    K_supp i ⊆ {x | batch.a i < S.F_self x.1 ∧ S.F_self x.1 < batch.b i}
  F_out : ∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) →
    S'.F_self x.1 = S.F_self x.1
  X_out : ∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) →
    S'.X_self.toFun x = S.X_self.toFun x
  crit_survives : ∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ batch.W₀ i
  crit_preserved : ∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
    S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1
  V₀_subset : C'.V₀ ⊆ C.V₀
  V₁_subset : C'.V₁ ⊆ C.V₁
  collar_agrees : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
    S'.X_self.toFun w = S.X_self.toFun w

theorem W2CancellationBatch5D.realize {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) (C : BoundedSpreadBoundaryCollar5D S) :
    Nonempty (W2CancellationResult5D batch C)

def W2No05 (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    (S.critIdx w).1 ≠ 0 ∧ (S.critIdx w).1 ≠ 5

def W2CancellationBatch5D.Covers05 {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    ((S.critIdx w).1 = 0 ∨ (S.critIdx w).1 = 5) → ∃ i, w ∈ batch.W₀ i

theorem W2CancellationResult5D.no05 {S : BoundedSpreadMorseStructure5D hU D eU δ}
    {batch : W2CancellationBatch5D S} {C : BoundedSpreadBoundaryCollar5D S}
    (R : W2CancellationResult5D batch C) (hCover : batch.Covers05) : W2No05 R.S'

theorem W2CancellationBatch5D.realize_no05
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) (C : BoundedSpreadBoundaryCollar5D S)
    (hCover : batch.Covers05) :
    ∃ R : W2CancellationResult5D batch C, W2No05 R.S'

```

### BKKPR20_Step1_W2LocalEdits5D.lean

```lean
structure W2LocalEditCertificate5D (S : BoundedSpreadMorseStructure5D hU D eU δ) where
  ι : Type
  N : ℕ
  K : ι → Set (CappedInterior U)
  W : ι → Set (CappedInterior U)
  layer : ι → Fin N
  hK_cpt : ∀ i, IsCompact (K i)
  hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i)
  hW : ∀ i, IsOpen (W i)
  hdisj : Pairwise (Disjoint on W)
  hlf : LocallyFinite W
  hKW : ∀ i, K i ⊆ W i
  d : ℝ
  hd : 0 ≤ d
  hrK : ∀ i x, x ∈ K i → ∀ y, y ∈ K i → |S.r_sm y.1 - S.r_sm x.1| ≤ d
  g : CappedInterior U → ℝ
  Y : SmoothVectorField 5 (CappedInterior U)
  B : FlowBoxBarrierData5D K W g Y layer
  idx : CappedInterior U → Fin 6
  hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g
  hg_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → g w = S.F_self w.1
  hY_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → Y.toFun w = S.X_self.toFun w
  hg_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g w ∧ g w < 11 / 2
  hg_morse : IsMorse 5 g
  hcrit_fin : ∀ R : ℝ, {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ R}.Finite
  hidx : ∀ p : CappedInterior U, IsCriticalPt 5 g p →
    ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
      p ∈ φ'.source → φ' p = 0 →
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
      (∀ y ∈ φ'.target, g (φ'.symm y) = g p + morseQuad k' 5 y) → k' = (idx p).1
  hself : ∀ w : CappedInterior U, IsCriticalPt 5 g w →
    g w ∈ Ioo (((idx w).1 : ℝ) - 1 / 4) (((idx w).1 : ℝ) + 1 / 4)
  hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x
  hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x

theorem W2LocalEditCertificate5D.realize
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) (E : W2LocalEditCertificate5D S) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧
      S'.R_spread = (E.N + 1 : ℝ) * S.R_spread + E.N * E.d ∧
      S'.F_self ∘ Subtype.val = E.g ∧ S'.X_self = E.Y ∧ S'.critIdx = E.idx ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w)

theorem W2HasControlledEndPaths5D.congr_radius
    {S S' : BoundedSpreadMorseStructure5D hU D eU δ}
    {A : ℝ} (H : HasControlledEndPaths5D S A) (hr : S'.r_sm = S.r_sm) :
    HasControlledEndPaths5D S' A

structure W2LocalEditResult5D
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (E : W2LocalEditCertificate5D S) (C : BoundedSpreadBoundaryCollar5D S) where
  S' : BoundedSpreadMorseStructure5D hU D eU δ
  C' : BoundedSpreadBoundaryCollar5D S'
  Wctrl_eq : S'.Wctrl = S.Wctrl
  r_sm_eq : S'.r_sm = S.r_sm
  spread_eq : S'.R_spread = (E.N + 1 : ℝ) * S.R_spread + E.N * E.d
  F_eq : S'.F_self ∘ Subtype.val = E.g
  X_eq : S'.X_self = E.Y
  idx_eq : S'.critIdx = E.idx
  V₀_subset : C'.V₀ ⊆ C.V₀
  V₁_subset : C'.V₁ ⊆ C.V₁
  collar_agrees : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
    S'.X_self.toFun w = S.X_self.toFun w

theorem W2LocalEditCertificate5D.realizeResult
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (E : W2LocalEditCertificate5D S) (C : BoundedSpreadBoundaryCollar5D S) :
    Nonempty (W2LocalEditResult5D E C)

```

### BKKPR20_Step1_W2SurgeryPlan5D.lean

```lean
inductive W2SurgeryPlan5D
    (goal : BoundedSpreadMorseStructure5D hU D eU δ → Prop) :
    (S : BoundedSpreadMorseStructure5D hU D eU δ) → BoundedSpreadBoundaryCollar5D S → Prop
  | done {S C} (h : goal S) : W2SurgeryPlan5D goal S C
  | edit {S C} (E : W2LocalEditCertificate5D S)
      (next : ∀ R : W2LocalEditResult5D E C, W2SurgeryPlan5D goal R.S' R.C') :
      W2SurgeryPlan5D goal S C
  | cancel {S C} (B : W2CancellationBatch5D S)
      (next : ∀ R : W2CancellationResult5D B C, W2SurgeryPlan5D goal R.S' R.C') :
      W2SurgeryPlan5D goal S C

theorem W2SurgeryPlan5D.realize
    {goal : BoundedSpreadMorseStructure5D hU D eU δ → Prop}
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (plan : W2SurgeryPlan5D goal S C) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ goal S' ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w)

theorem W2CancellationBatch5D.plan_no05
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) (B : W2CancellationBatch5D S)
    (hCover : B.Covers05) : W2SurgeryPlan5D W2No05 S C

def W2CollarVertical5D
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) : Prop :=
  ∀ w : CappedInterior U, w.1 ∈ C.V₀ ∪ C.V₁ →
    tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S.X_self.toFun w) =
      EuclideanSpace.single (4 : Fin 5) (1 : ℝ)

theorem W2CollarVertical5D.transfer
    {S S' : BoundedSpreadMorseStructure5D hU D eU δ}
    {C : BoundedSpreadBoundaryCollar5D S} {C' : BoundedSpreadBoundaryCollar5D S'}
    (h : W2CollarVertical5D C) (hV₀ : C'.V₀ ⊆ C.V₀) (hV₁ : C'.V₁ ⊆ C.V₁)
    (hagree : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
      S'.X_self.toFun w = S.X_self.toFun w) :
    W2CollarVertical5D C'

```

### BKKPR20_Step1_W2Reduction5D.lean

```lean
def W2CapFreeSlabs5D (T : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  (∀ w : CappedCylinder U, T.r_sm w ≤ T.slabCut 0 →
    (connectedComponentIn {z : CappedCylinder U | T.r_sm z ≤ T.slabCut 0} w ∩
      Set.range (cappedBottom U)).Nonempty) ∧
  (∀ (k : ℕ) (w : CappedCylinder U), T.slabCut (2 * k + 1) ≤ T.r_sm w →
    T.r_sm w ≤ T.slabCut (2 * k + 2) →
    (connectedComponentIn {z : CappedCylinder U |
      T.slabCut (2 * k + 1) ≤ T.r_sm z ∧ T.r_sm z ≤ T.slabCut (2 * k + 2)} w ∩
      Set.range (cappedBottom U)).Nonempty) ∧
  (∀ (k : ℕ) (w : CappedCylinder U), T.slabCut (2 * k) ≤ T.r_sm w →
    T.r_sm w ≤ T.slabCut (2 * k + 1) →
    (connectedComponentIn {z : CappedCylinder U |
      T.slabCut (2 * k) ≤ T.r_sm z ∧ T.r_sm z ≤ T.slabCut (2 * k + 1)} w ∩
      Set.range (cappedTop U)).Nonempty)

def W2AdaptedCriticalGerms5D (T : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  ∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p →
    ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (R : ℝ),
      p ∈ φ.source ∧ φ p = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
      (∀ y ∈ φ.target, T.F_self (φ.symm y).1 = T.F_self p.1 + morseQuad (T.critIdx p).1 5 y) ∧
      0 < R ∧ Metric.closedBall (0 : Euc5) R ⊆ φ.target ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2),
        chartVec φ T.X_self.toFun y = morseGrad2 (T.critIdx p).1 y)

def W2PreparedInitial5D (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∃ T : WallTrappedSelfIndexedStructure hU D eU δ,
    W2CapFreeSlabs5D T ∧ W2AdaptedCriticalGerms5D T ∧
    S.Wctrl = T.Wctrl ∧ S.r_sm = T.r_sm ∧ S.F_self = T.F_self ∧ S.critIdx = T.critIdx ∧
    ∀ w : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w →
      ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
        ∀ x ∈ V, S.X_self.toFun x = T.X_self.toFun x

theorem W2PreparedInitial5D.exists_exact_morse_balls
    {S : BoundedSpreadMorseStructure5D hU D eU δ} (H : W2PreparedInitial5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (R : ℝ),
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
      p ∈ φ.source ∧ φ p = 0 ∧ φ.symm 0 = p ∧
      0 < R ∧ Metric.closedBall (0 : Euc5) R ⊆ φ.target ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R,
        S.F_self (φ.symm y).1 = S.F_self p.1 + morseQuad (S.critIdx p).1 5 y) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R,
        chartVec φ S.X_self.toFun y = morseGrad2 (S.critIdx p).1 y)

theorem exists_w2_preparedInitial_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
      W2PreparedInitial5D S ∧ W2CollarVertical5D C ∧ HasControlledEndPaths5D S 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))

def W2Pure23 (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3

def W2SameLevel (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    S.F_self w.1 = ((S.critIdx w).1 : ℝ)

def W2ZeroFivePlanHyp5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2PreparedInitial5D S →
    HasControlledEndPaths5D S 1 → W2CollarVertical5D C →
    W2SurgeryPlan5D W2No05 S C

def W2OneFourPlanHyp5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S →
    HasControlledEndPaths5D S 1 → W2CollarVertical5D C →
    W2SurgeryPlan5D W2Pure23 S C

def W2SameLevelPlanHyp5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2Pure23 S →
    HasControlledEndPaths5D S 1 → W2CollarVertical5D C →
    W2SurgeryPlan5D (fun S' => W2Pure23 S' ∧ W2SameLevel S') S C

theorem bkkpr20Step1BObligation5D_of_w2Plans
    (hElim : W2ZeroFivePlanHyp5D) (hTrade : W2OneFourPlanHyp5D)
    (hLevel : W2SameLevelPlanHyp5D) : BKKPR20Step1BObligation5D

```

## Continuation theorem signatures (compiled)

Public theorem/lemma inventory of the compiled new modules, with full statement headers reproduced from their sources, without proof bodies. Each signature is in its own module namespace and section-variable context (the files above supply the exact implicit context). The concrete witness statement is already reproduced in the Decision 8/9 section.

### BKKPR20_Step1_W2BackwardBasinDensity5D.lean

```lean
theorem w2_morseGrad2_backward_stable_axis_5d
    {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (-morseGrad2 k (y t)) t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ R)
    (i : Fin 5) (hi : i.1 < k) : y 0 i = 0

theorem w2_convergent_backward_flow_enters_stable_axis_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hlim : Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p) (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y) :
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ t ≥ T, Φ (-t) x ∈ φ.source ∧ φ (Φ (-t) x) ∈ Metric.ball (0 : Euc5) R ∧
        ∀ i : Fin 5, i.1 < k → φ (Φ (-t) x) i = 0)

theorem w2_dense_complement_of_countable_four_traces
    {ι : Type*} [Countable ι] (s : ι → Set Euc4') (f : ι → Euc4' → M)
    (hf : ∀ i, MDifferentiableOn (𝓘(ℝ,Euc4')) (𝓘(ℝ,Euc5)) (f i) (s i)) :
    Dense ((⋃ i, f i '' s i)ᶜ)

theorem w2_dense_avoid_backward_nonmin_limits
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ a b x, Φ a (Φ b x) = Φ (a+b) x)
    (hΦsm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {ι : Type*} [Countable ι] (p : ι → M) (k : ι → ℕ) (R : ι → ℝ)
    (φ : ι → OpenPartialHomeomorph M Euc5)
    (hk : ∀ i, 1 ≤ k i)
    (hR : ∀ i, 0 < R i)
    (hφma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hφzero : ∀ i, (φ i).symm 0 = p i)
    (hcb : ∀ i, Metric.closedBall (0:Euc5) (R i) ⊆ (φ i).target)
    (hmodel : ∀ i y, y ∈ Metric.closedBall (0:Euc5) (R i) →
      chartVec (φ i) X.toFun y = morseGrad2 (k i) y) :
    Dense {x : M | ∀ i, ¬ Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 (p i))}

theorem w2_backward_limit_time_shift_iff
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ a b x, Φ a (Φ b x) = Φ (a+b) x)
    (x p : M) (s : ℝ) :
    Tendsto (fun t : ℝ => Φ (-t) (Φ s x)) atTop (𝓝 p) ↔
      Tendsto (fun t : ℝ => Φ (-t) x) atTop (𝓝 p)

theorem w2_dense_avoid_on_open_flow_section
    (Φ : ℝ → M → M) (bad : Set M)
    (hbad : ∀ t x, Φ t x ∈ bad ↔ x ∈ bad)
    (hdense : Dense badᶜ)
    {N T : Type*} [TopologicalSpace N] [TopologicalSpace T] [Nonempty T]
    {W : Set M} (hW : IsOpen W)
    (ψ : N × T ≃ₜ W) (τ : T → ℝ) (σ : N → M)
    (hψ : ∀ y t, (ψ (y,t)).1 = Φ (τ t) (σ y)) :
    Dense {y : N | σ y ∉ bad}
```

### BKKPR20_Step1_W2ChamberCancellation5D.lean

```lean
theorem W2CompactCancellation5D.refl
    (S : BoundedSpreadMorseStructure5D hU D eU δ) :
    W2CompactCancellation5D S S (∅ : Set (CappedInterior U))

theorem W2CompactCancellation5D.trans
    {S T V : BoundedSpreadMorseStructure5D hU D eU δ}
    {K L : Set (CappedInterior U)}
    (h : W2CompactCancellation5D S T K) (h' : W2CompactCancellation5D T V L) :
    W2CompactCancellation5D S V (K ∪ L)

theorem W2CompactCancellation5D.exists_collar
    {S T : BoundedSpreadMorseStructure5D hU D eU δ}
    {K : Set (CappedInterior U)} (h : W2CompactCancellation5D S T K)
    (C : BoundedSpreadBoundaryCollar5D S) :
    ∃ C' : BoundedSpreadBoundaryCollar5D T,
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → T.X_self.toFun w = S.X_self.toFun w)

theorem W2CompactCancellation5D.bad_subset
    {S T : BoundedSpreadMorseStructure5D hU D eU δ}
    {K : Set (CappedInterior U)} (h : W2CompactCancellation5D S T K)
    (W : Set (CappedInterior U)) (J : Set (Fin 6)) :
    W2ChamberBadCriticals5D T W J ⊆ W2ChamberBadCriticals5D S W J

theorem w2_chamberBad_finite
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (W : Set (CappedInterior U)) (J : Set (Fin 6)) {B : ℝ}
    (hB : ∀ w ∈ W, S.r_sm w.1 ≤ B) :
    (W2ChamberBadCriticals5D S W J).Finite

theorem w2_cancel_all_in_finite_chamber
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (W : Set (CappedInterior U)) (J : Set (Fin 6))
    (hfinite : (W2ChamberBadCriticals5D S W J).Finite)
    (hstep : ∀ (T : BoundedSpreadMorseStructure5D hU D eU δ) (K : Set (CappedInterior U)),
      W2CompactCancellation5D S T K → K ⊆ W →
      ∀ p ∈ W2ChamberBadCriticals5D T W J,
      ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ) (K' : Set (CappedInterior U)),
        W2CompactCancellation5D T T' K' ∧ K' ⊆ W ∧ ¬ IsCriticalPt 5 (T'.F_self ∘ Subtype.val) p) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (K : Set (CappedInterior U)),
      W2CompactCancellation5D S T K ∧ K ⊆ W ∧ W2ChamberBadCriticals5D T W J = ∅
```

### BKKPR20_Step1_W2ControlledJoiningPaths5D.lean

```lean
theorem continuous_w2PushOffBoundary :
    Continuous (w2PushOffBoundary (U := U))

theorem w2PushOffBoundary_mem_interior (s : unitInterval) (w : CappedCylinder U)
    (h : 0 < (s : ℝ) ∨ w ∈ CappedInterior U) :
    w2PushOffBoundary (s, w) ∈ CappedInterior U

theorem w2_exists_interior_join
    {O V : Set (CappedCylinder U)} (hO : IsOpen O) (hV : IsOpen V)
    {p : CappedInterior U} {b : CappedCylinder U} (hb : b ∈ V)
    (γ : Path p.1 b) (hγ : ∀ t, γ t ∈ O) :
    ∃ (q : CappedInterior U) (α : Path p q), q.1 ∈ V ∧ ∀ t, (α t).1 ∈ O

theorem w2_bottom_track_radius_bound
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm (D.R₀ (t,w)) - S.r_sm w| < 3 / 8

theorem w2_top_track_radius_bound
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm (D.R₁ (t,w)) - S.r_sm w| < 3 / 8

theorem w2_exists_controlled_join_below_zero
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (p : CappedInterior U) :
    ∃ (q : CappedInterior U) (γ : Path p q),
      S.F_self q.1 < -(1 / 4 : ℝ) ∧
      ∀ t, |S.r_sm (γ t).1 - S.r_sm p.1| < 1 / 2

theorem w2_exists_controlled_join_above_five
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (p : CappedInterior U) :
    ∃ (q : CappedInterior U) (γ : Path p q),
      21 / 4 < S.F_self q.1 ∧
      ∀ t, |S.r_sm (γ t).1 - S.r_sm p.1| < 1 / 2

theorem w2_critical_radial_neighborhoods_locallyFinite
    (S : BoundedSpreadMorseStructure5D hU D eU δ) :
    LocallyFinite (fun p : {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w} =>
      {w : CappedCylinder U | |S.r_sm w - S.r_sm p.1.1| < 1 / 2})
```

### BKKPR20_Step1_W2CriticalReordering5D.lean

```lean
theorem w2_move_wallTrapped_critical_within_index_band
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m)
    {lo hi : ℝ}
    (hlo : ((S.critIdx p).1 : ℝ) - 1 / 4 ≤ lo)
    (hhi : hi ≤ ((S.critIdx p).1 : ℝ) + 1 / 4)
    (hlt : lo < hi) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 ∈ Set.Ioo lo hi ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1)
```

### BKKPR20_Step1_W2DirectedSlabColorGap5D.lean

```lean
theorem w2DirectedSlabSublevel_mono (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) {a b : ℝ} (hab : a ≤ b) :
    w2DirectedSlabSublevel S A n R a ⊆ w2DirectedSlabSublevel S A n R b

theorem isCompact_w2DirectedSlabSublevel (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    (n R : ℕ) (a : ℝ) : IsCompact (w2DirectedSlabSublevel S A n R a)

theorem W2DirectedMergingCore5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a a' b : ℝ}
    {C : Set (w2DirectedSlabSublevel S A n R a)} {C' : Set (w2DirectedSlabSublevel S A n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2DirectedMergingCore5D S A n R a' b C') :
    W2DirectedMergingCore5D S A n R a b C

theorem W2DirectedMergingCore5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b b' : ℝ}
    {C : Set (w2DirectedSlabSublevel S A n R a)}
    (hbb' : b ≤ b') (H : W2DirectedMergingCore5D S A n R a b C) :
    W2DirectedMergingCore5D S A n R a b' C

theorem w2_directed_extend_slab_color_of_regular_band
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) p)
    (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C) :
    ∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E

theorem w2_directed_extend_slab_color_or_merging_singleLevel
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 ≤ b → A.F_self p.1 = v)
    (hne : ∃ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧
      p.1 ∈ slabWindow S n R ∧ A.F_self p.1 = v)
    (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C) :
    (∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2DirectedMergingCore5D S A n R a b C

theorem mem_w2DirectedSlabCriticalValues_iff
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) (n R : ℕ) (a b v : ℝ) :
    v ∈ w2DirectedSlabCriticalValues S A n R a b ↔
      ∃ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧
        p.1 ∈ slabWindow S n R ∧ a < A.F_self p.1 ∧ A.F_self p.1 < b ∧ A.F_self p.1 = v

theorem W2DirectedOnlyMinInColor.of_no_new
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b : ℝ}
    {p : CappedInterior U} {C : Set (w2DirectedSlabSublevel S A n R a)}
    {E : Set (w2DirectedSlabSublevel S A n R b)}
    (H : W2DirectedOnlyMinInColor S A n R a p C) (hCE : W2ColorExtends C E)
    (hno : ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
      (A.critIdx q).1 = 0 → q.1 ∈ w2DirectedSlabSublevel S A n R b → A.F_self q.1 ≤ a) :
    W2DirectedOnlyMinInColor S A n R b p E

theorem w2_directed_extend_regular_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ A.F_self q.1 → A.F_self q.1 ≤ b → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) q)
    (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a))
    (hC : IsClopen C) (hOnly : W2DirectedOnlyMinInColor S A n R a p C) :
    ∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2DirectedOnlyMinInColor S A n R b p E

theorem w2_directed_extend_zeroLevel_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo (-(1/4:ℝ)) (1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U,
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) q → q.1 ∈ slabWindow S n R →
      a ≤ A.F_self q.1 → A.F_self q.1 ≤ b → A.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ A.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a))
    (hC : IsClopen C) (hOnly : W2DirectedOnlyMinInColor S A n R a p C) :
    ∃ F : Set (w2DirectedSlabSublevel S A n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2DirectedOnlyMinInColor S A n R b p F

theorem w2_directed_color_lower_bound_of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b c : ℝ}
    {C : Set (w2DirectedSlabSublevel S A n R a)} {E : Set (w2DirectedSlabSublevel S A n R b)}
    (hca : c ≤ a) (hCE : W2ColorExtends C E)
    (hC : ∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → c ≤ A.F_self x.1) :
    ∀ x : w2DirectedSlabSublevel S A n R b, x ∈ E → c ≤ A.F_self x.1

theorem W2DirectedMergingCoreExclusiveGap5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a a' b : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2DirectedSlabSublevel S A n R a)} {C' : Set (w2DirectedSlabSublevel S A n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2DirectedMergingCoreExclusiveGap5D S A n R a' b minPt C') :
    W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C

theorem W2DirectedMergingCoreExclusiveGap5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {A : W2DirectedMorseData5D S} {n R : ℕ} {a b b' : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2DirectedSlabSublevel S A n R a)}
    (hbb' : b ≤ b') (H : W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C) :
    W2DirectedMergingCoreExclusiveGap5D S A n R a b' minPt C

theorem w2_directed_extend_color_only_min_or_merging_singleLevel_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
      q.1 ∈ slabWindow S n R → a ≤ A.F_self q.1 → A.F_self q.1 ≤ b → A.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ A.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a))
    (hC : IsClopen C) (hOnly : W2DirectedOnlyMinInColor S A n R a p C) :
    (∃ F : Set (w2DirectedSlabSublevel S A n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2DirectedOnlyMinInColor S A n R b p F) ∨ W2DirectedMergingCoreExclusiveGap5D S A n R a b p C

theorem w2_directed_sweep_only_min_or_merging_core_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → A.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → A.F_self p.1 ≠ b)
    (minPt : CappedInterior U) (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C)
    (hOnly : W2DirectedOnlyMinInColor S A n R a minPt C) :
    (∃ E : Set (w2DirectedSlabSublevel S A n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2DirectedOnlyMinInColor S A n R b minPt E) ∨
      W2DirectedMergingCoreExclusiveGap5D S A n R a b minPt C

theorem exists_w2_directed_marked_minimum_exclusive_color_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S) (n R : ℕ)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (A.F_self ∘ Subtype.val) p)
    (hidx : (A.critIdx p).1 = 0) :
    ∃ (a : ℝ), -(1/2:ℝ) < a ∧ A.F_self p.1 < a ∧ a < 3/4 ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (A.F_self ∘ Subtype.val) q →
        q.1 ∈ slabWindow S n R → A.F_self q.1 ≠ a) ∧
      ∃ (C : Set (w2DirectedSlabSublevel S A n R a))
        (hp_a : p.1 ∈ w2DirectedSlabSublevel S A n R a),
        IsClopen C ∧ (⟨p.1,hp_a⟩ : w2DirectedSlabSublevel S A n R a) ∈ C ∧
        W2DirectedOnlyMinInColor S A n R a p C ∧
        (∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → A.F_self p.1 ≤ A.F_self x.1) ∧
        (∀ x : CappedCylinder U, ∀ hx : x ∈ w2DirectedSlabSublevel S A n R a,
          x ∉ CappedInterior U → (⟨x,hx⟩ : w2DirectedSlabSublevel S A n R a) ∉ C)
```

### BKKPR20_Step1_W2DirectedSlabCoreAttachment5D.lean

```lean
theorem exists_w2_directed_singleLevel_core_attachment
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    (k : Fin 6) {v a b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4))
    (ha : -(1 / 2 : ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11 / 2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 ≤ b → A.F_self p.1 = v) :
    let Crit : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (A.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
        a ≤ A.F_self p.1 ∧ A.F_self p.1 ≤ b}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ A.F_self w ≤ b}
    Crit.Nonempty →
    ∃ (N : ℕ) (ε : ℝ) (e : Fin N → DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1) → CappedInterior U),
      0 < ε ∧ a < v - ε ∧ v + ε < b ∧
      (∀ i, Topology.IsEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ i p, (e i p).1 ∈ slabWindow S n R) ∧
      (Set.range (fun i => e i (⟨0, Metric.mem_closedBall_self zero_le_one⟩,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = Crit) ∧
      (∀ i (u : DiffTop.unitDisk k.1),
        A.F_self (e i (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).1 = v - ε * ‖u.1‖ ^ 2) ∧
      let B : Set (CappedCylinder U) :=
        {w | w ∈ slabWindow S n R ∧ A.F_self w ≤ v - ε} ∪
          ⋃ i, Set.range (fun u : DiffTop.unitDisk k.1 =>
            (e i (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).1)
      B ⊆ X_hi ∧ ∃ π : X_hi → B, Continuous π ∧
        ∀ x : X_hi, x.1 ∈ B → (π x).1 = x.1
```

### BKKPR20_Step1_W2DirectedSlabRegular5D.lean

```lean
theorem w2_reverse_crit_iff (S : WallTrappedSelfIndexedStructure hU D eU δ) (w : CappedInterior U) :
    IsCriticalPt 5 ((W2DirectedMorseData5D.reverse S).F_self ∘ Subtype.val) w ↔
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) w

theorem w2_reverse_exact_morse_ball_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ,Euc 5)) ∞ M]
    (F : M → ℝ) (X : SmoothVectorField 5 M) (p : M) {k : ℕ} (hk : k ≤ 5)
    (φ : OpenPartialHomeomorph M (Euc 5))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ M)
    (hp : p ∈ φ.source) (hzero : φ p = 0)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0:Euc 5) R ⊆ φ.target)
    (hquad : ∀ y ∈ Metric.closedBall (0:Euc 5) R, F (φ.symm y) = F p + morseQuad k 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc 5) R, chartVec φ X.toFun y = morseGrad2 k y) :
    ∃ ψ : OpenPartialHomeomorph M (Euc 5),
      ψ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc 5)) ∞ M ∧ p ∈ ψ.source ∧ ψ p = 0 ∧ ψ.symm 0 = p ∧
      Metric.closedBall (0:Euc 5) R ⊆ ψ.target ∧
      ψ.symm '' Metric.closedBall (0:Euc 5) R = φ.symm '' Metric.closedBall (0:Euc 5) R ∧
      (∀ y ∈ Metric.closedBall (0:Euc 5) R,
        5-F (ψ.symm y) = 5-F p + morseQuad (5-k) 5 y) ∧
      ∀ y ∈ Metric.closedBall (0:Euc 5) R, chartVec ψ X.neg.toFun y = morseGrad2 (5-k) y

theorem w2_directed_forward_wall_signs (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (he : Even (n+R)) : W2DirectedSlabWallSigns S n R (W2DirectedMorseData5D.forward S).X_self

theorem w2_directed_reverse_wall_signs (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (ho : Odd (n+R)) : W2DirectedSlabWallSigns S n R (W2DirectedMorseData5D.reverse S).X_self

lemma mem_w2_directed_interior_band
    {g : CappedCylinder U → ℝ}
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1/2:ℝ) ∨ g (cappedBottom U x) = 11/2)
    (hg_top : ∀ u : U, g (cappedTop U u) = -(1/2:ℝ) ∨ g (cappedTop U u) = 11/2)
    {w : CappedCylinder U} (hlo : -(1/2:ℝ) < g w) (hhi : g w < 11/2) : w ∈ CappedInterior U

lemma isCompact_w2_directed_slab_band
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    {g : CappedCylinder U → ℝ} (hg_cont : Continuous g)
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ) ∨ g (cappedBottom U x) = 11/2)
    (hg_top : ∀ u : U, g (cappedTop U u) = -(1 / 2 : ℝ) ∨ g (cappedTop U u) = 11/2)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    IsCompact {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ g w.1 ∧ g w.1 ≤ b}

theorem exists_w2_directed_regular_sublevel_retraction
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ}
    {g : CappedCylinder U → ℝ} (hg_cont : Continuous g)
    (hg_sm : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (g ∘ Subtype.val : CappedInterior U → ℝ))
    (hg_bot : ∀ x : P, g (cappedBottom U x) = -(1 / 2 : ℝ) ∨ g (cappedBottom U x) = 11/2)
    (hg_top : ∀ u : U, g (cappedTop U u) = -(1 / 2 : ℝ) ∨ g (cappedTop U u) = 11/2)
    (X : SmoothVectorField 5 (CappedInterior U))
    (hX_walls : W2DirectedSlabWallSigns S n R X)
    {a b : ℝ} (ha : -(1 / 2 : ℝ) < a) (hab : a ≤ b) (hb : b < 11 / 2)
    (hX_pos : ∀ w : CappedInterior U, w.1 ∈ slabWindow S n R → a ≤ g w.1 → g w.1 ≤ b →
      0 < X.lieDeriv (g ∘ Subtype.val) w) :
    let X_lo : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ g w ≤ a}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ g w ≤ b}
    let hsub : X_lo ⊆ X_hi := fun _ hw => ⟨hw.1, hw.2.trans hab⟩
    (∃ H : C(unitInterval × X_hi, X_hi),
      (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x)).1 ∈ X_lo) ∧
      (∀ t x, x.1 ∈ X_lo → H (t, x) = x))
```

### BKKPR20_Step1_W2DistinctInitial5D.lean

```lean
theorem exists_w2_distinct_capFree_wallTrapped_selfIndexed_with_collar_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ S.slabCut 0 →
        (connectedComponentIn {z : CappedCylinder U | S.r_sm z ≤ S.slabCut 0} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), S.slabCut (2 * k + 1) ≤ S.r_sm w → S.r_sm w ≤ S.slabCut (2 * k + 2) →
        (connectedComponentIn {z : CappedCylinder U | S.slabCut (2 * k + 1) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2 * k + 2)} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), S.slabCut (2 * k) ≤ S.r_sm w → S.r_sm w ≤ S.slabCut (2 * k + 1) →
        (connectedComponentIn {z : CappedCylinder U | S.slabCut (2 * k) ≤ S.r_sm z ∧ S.r_sm z ≤ S.slabCut (2 * k + 1)} w ∩
          Set.range (cappedTop U)).Nonempty) ∧ W2LocalDistinctCriticalHeights5D S
```

### BKKPR20_Step1_W2EmbeddedJoiningArcs5D.lean

```lean
theorem w2_exists_smooth_embedded_arc_avoiding_2d_trace_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ), γ t ∈ U \ Z) ∧
      Set.InjOn γ (Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ)) ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0)
```

### BKKPR20_Step1_W2ExtremalAnnularConnector5D.lean

```lean
theorem exists_w2_annular_colored_connector_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n N : ℕ} (heven : Even (n+N))
    (p q : CappedInterior U)
    {d A B A₀ B₀ ε Rp Rq sp sq : ℝ} (hε : 0 < ε)
    (hA : -(1/2:ℝ) < A) (hB : B < 11/2) (hA₀ : A₀ < A) (hB₀ : B < B₀)
    (hRp : 0 < Rp) (hRq : 0 < Rq) (hsp : 0 < sp) (hspRp : sp < Rp)
    (hsq : 0 < sq) (hsqRq : sq < Rq)
    (hpa : A < S.F_self p.1 - Rp^2) (hpq : S.F_self p.1 + Rp^2 < S.F_self q.1 - Rq^2)
    (hqb : S.F_self q.1 + Rq^2 < B)
    (hNocrit : ∀ z : CappedInterior U,
      |S.r_sm z.1 - S.r_sm p.1| < d+4+ε → A₀ < S.F_self z.1 → S.F_self z.1 < B₀ →
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) z → z=p ∨ z=q)
    {φp φq : OpenPartialHomeomorph (CappedInterior U) Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp,
      S.F_self (φp.symm y).1 = S.F_self p.1 + morseQuad 0 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq,
      S.F_self (φq.symm y).1 = S.F_self q.1 + morseQuad 1 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp S.X_self.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq S.X_self.toFun y = morseGrad2 1 y)
    (hrball : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      |S.r_sm z.1 - S.r_sm p.1| ≤ d)
    (hchq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq,
      φq.symm y ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n N) (n+N))
    (C : Set {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ S.F_self z.1 < S.F_self q.1})
    (hC : IsClopen C)
    (hpCdom : p ∈ {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ S.F_self z.1 < S.F_self q.1})
    (hxCdom : φq.symm (insertCoord (0 : Fin 5) (0,sq)) ∈
      {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ S.F_self z.1 < S.F_self q.1})
    (hyCdom : φq.symm (insertCoord (0 : Fin 5) (0,-sq)) ∈
      {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ S.F_self z.1 < S.F_self q.1})
    (hpC : ⟨p,hpCdom⟩ ∈ C)
    (hxC : ⟨φq.symm (insertCoord (0 : Fin 5) (0,sq)),hxCdom⟩ ∈ C)
    (hyC : ⟨φq.symm (insertCoord (0 : Fin 5) (0,-sq)),hyCdom⟩ ∉ C)
    (hCb : ∀ z ∈ C, A < S.F_self z.1.1) :
    let M := CappedInterior U
    let F : M → ℝ := S.F_self ∘ Subtype.val
    let r : M → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r p| ≤ d+4 ∧ A ≤ F z ∧ F z ≤ B}
    let V := {z | |r z-r p| < d+4+ε ∧ A₀ < F z ∧ F z < B₀}
    let xp := φq.symm (insertCoord (0 : Fin 5) (0,sq))
    let xn := φq.symm (insertCoord (0 : Fin 5) (0,-sq))
    ∃ (Y : SmoothVectorField 5 M) (W K_cut : Set M) (Φ : ℝ → M → M) (u : Euc5) (T : ℝ),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = S.X_self.toFun z) ∧ (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, z ≠ p → z ≠ q → 0 < S.X_self.lieDeriv F z) ∧
      ((φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq) ⊆ W) ∧
      (∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
        ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) ∧
      ‖u‖=sp ∧ 0<T ∧ Φ T (φp.symm u)=xp ∧
      (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm u) ∈ W) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < S.X_self.lieDeriv F (Φ t (φp.symm u))) ∧
      (∃ T' > 0, (∀ t ∈ Set.Icc (-T') 0, Φ t xn ∈ W) ∧ F (Φ (-T') xn)=A)
```

### BKKPR20_Step1_W2ExtremalAnnularFlow5D.lean

```lean
theorem exists_w2_annular_band_cutoff_flow_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (r₀ R a b a₀ b₀ ε : ℝ) (hε : 0 < ε)
    (ha : -(1/2:ℝ) < a) (hb : b < 11/2)
    (ha₀ : a₀ < a) (hb₀ : b < b₀) :
    let F : CappedInterior U → ℝ := S.F_self ∘ Subtype.val
    let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r₀| ≤ R+S.R_spread ∧ a ≤ F z ∧ F z ≤ b}
    let V := {z | |r z-r₀| < R+S.R_spread+ε ∧ a₀ < F z ∧ F z < b₀}
    ∃ (Y : SmoothVectorField 5 (CappedInterior U)) (W K_cut : Set (CappedInterior U))
      (Φ : ℝ → CappedInterior U → CappedInterior U),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = S.X_self.toFun z) ∧
      (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∃ η : CappedInterior U → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ z, η z ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z, Y.toFun z = η z • S.X_self.toFun z)) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, ¬ IsCriticalPt 5 F z → 0 < Y.lieDeriv F z) ∧
      (∀ z t, |r (Φ t z)-r z| ≤ S.R_spread) ∧
      (∀ z, |r z-r₀| ≤ R → ∀ t, a ≤ F (Φ t z) → F (Φ t z) ≤ b → Φ t z ∈ K)

theorem w2_scaled_flow_descending_chamber_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U)) (η : CappedInterior U → ℝ)
    (hη : ∀ z, 0 ≤ η z) (hY : ∀ z, Y.toFun z = η z • S.X_self.toFun z)
    (Φ : ℝ → CappedInterior U → CappedInterior U)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦcurve : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    {n R : ℕ} (heven : Even (n+R)) (x : CappedInterior U)
    (hx : x ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R)) :
    ∀ t ≥ 0, Φ (-t) x ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R)

theorem w2_isCompact_descending_chamber_band_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) {a b : ℝ}
    (ha : -(1/2:ℝ) < a) (hb : b < 11/2) :
    IsCompact {w : CappedInterior U | w.1 ∈ slabWindow S n R ∧ a ≤ S.F_self w.1 ∧ S.F_self w.1 ≤ b}
```

### BKKPR20_Step1_W2ExtremalBarrierConstraint5D.lean

```lean
theorem w2_barrier_cutoff_constant_on_plateau_orbit_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ}
    {X : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W F X layer) (i : ι)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hplateau : ∀ t : ℝ, |F (γ t) - B.v (layer i)| ≤ B.Δ i) :
    ∀ s t : ℝ, B.χ i (γ s) = B.χ i (γ t)

theorem w2_barrier_box_contains_plateau_orbit_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ}
    {X : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W F X layer) (i : ι)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hplateau : ∀ t : ℝ, |F (γ t) - B.v (layer i)| ≤ B.Δ i)
    (t₀ : ℝ) (h₀ : γ t₀ ∈ K i) :
    ∀ t : ℝ, γ t ∈ W i

theorem w2_barrier_box_contains_plateau_limit_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ}
    {X : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W F X layer) (i : ι)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hplateau : ∀ t : ℝ, |F (γ t) - B.v (layer i)| ≤ B.Δ i)
    (t₀ : ℝ) (h₀ : γ t₀ ∈ K i)
    (p : M) (hp : Tendsto γ atTop (𝓝 p))
    (hpplateau : |F p - B.v (layer i)| ≤ B.Δ i) :
    p ∈ W i
```

### BKKPR20_Step1_W2ExtremalColorShift5D.lean

```lean
theorem w2_downward_blend_strictSublevel_subset
    {M : Type*} (F : M → ℝ) (ρ : M → ℝ)
    (hρ : ∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1)
    (φ : ℝ → ℝ) (hφ : Monotone φ) {v c : ℝ} (hcv : c ≤ v) (hφv : φ v = c) :
    {x | (1 - ρ x) * F x + ρ x * φ (F x) < c} ⊆ {x | F x < v}

theorem w2_clopen_color_iff_along_preconnected
    {A B : Type*} [TopologicalSpace A] [PreconnectedSpace A] [TopologicalSpace B]
    (C : Set B) (hC : IsClopen C) (f : A → B) (hf : Continuous f) (x y : A) :
    f x ∈ C ↔ f y ∈ C

theorem w2_clopen_extension_unique_of_deformation
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (H : C(unitInterval × B, B))
    (hH0 : ∀ x, H (0,x) = x)
    (hH1 : ∀ x, (H (1,x)).1 ∈ A)
    (C : Set A) (D E : Set B) (hD : IsClopen D) (hE : IsClopen E)
    (hCD : W2ColorExtends C D) (hCE : W2ColorExtends C E) : D = E

theorem w2_lower_shift_keeps_opposite_core_arms
    {X : Type*} [TopologicalSpace X] (K : Set X) (F G : X → ℝ) {v c ε : ℝ}
    (hε : 0 < ε)
    (hsub : {x | x ∈ K ∧ G x < c} ⊆ {x | x ∈ K ∧ F x < v})
    (q : X) (e : Set.Icc (-1 : ℝ) 1 → X) (he : Continuous e)
    (hcenter : e ⟨0,by norm_num⟩ = q)
    (hheight : ∀ t, e t ∈ K ∧ F (e t) = v - ε * t.1 ^ 2)
    (hgerm : ∀ᶠ x in 𝓝 q, G x = F x + (c-v))
    (C : Set {x | x ∈ K ∧ F x < v}) (hC : IsClopen C)
    (hp : (⟨e ⟨1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∈ C)
    (hn : (⟨e ⟨-1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨-1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∉ C)
    (δ : ℝ) (hδ : 0 < δ) :
    let B := {x | x ∈ K ∧ G x < c}
    ∃ (C' : Set B) (r : ℝ)
      (hr : 0 < r) (hrδ : r < δ) (hr1 : r ≤ 1),
      IsClopen C' ∧
      ∃ (hpos : e ⟨r,⟨by linarith,hr1⟩⟩ ∈ B)
        (hneg : e ⟨-r,⟨by linarith,by linarith⟩⟩ ∈ B),
        (⟨e ⟨r,⟨by linarith,hr1⟩⟩,hpos⟩ : B) ∈ C' ∧
        (⟨e ⟨-r,⟨by linarith,by linarith⟩⟩,hneg⟩ : B) ∉ C'

theorem w2_morseQuad_one_eq_drop (y : Euc5) :
    morseQuad 1 5 y = ‖dropCoord (0 : Fin 5) y‖ ^ 2 - (y (0 : Fin 5)) ^ 2

theorem w2_morse_one_cone_convex (R σ : ℝ) :
    Convex ℝ {y : Euc5 | ‖y‖ < R ∧ ‖dropCoord (0 : Fin 5) y‖ < σ * y (0 : Fin 5)}

theorem w2_morse_one_color_along_axis
    {R s : ℝ} (hs : 0 < s) (hsR : s < R)
    (C : Set {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}) (hC : IsClopen C)
    (z : {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}) :
    ∃ (b : ℝ) (hb : b = s ∨ b = -s)
      (h : insertCoord (0 : Fin 5) (0,b) ∈ {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}),
      (z.1 (0 : Fin 5) > 0 ↔ b = s) ∧
      (z ∈ C ↔ (⟨insertCoord (0 : Fin 5) (0,b),h⟩ :
        {y : Euc5 | ‖y‖ < R ∧ morseQuad 1 5 y < 0}) ∈ C)

theorem w2_extend_slab_color_to_strict_height
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a v : ℝ} (ha : -(1/2:ℝ) < a) (hav : a < v) (hv : v < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 < v → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    let B : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w < v}
    ∃ E : Set B, IsClopen E ∧ W2ColorExtends C E
```

### BKKPR20_Step1_W2ExtremalColoredAxes5D.lean

```lean
theorem w2_core_color_positive_negative
    {X : Type*} [TopologicalSpace X] (K : Set X) (F : X → ℝ) {v ε : ℝ}
    (hε : 0 < ε) (e : Set.Icc (-1 : ℝ) 1 → X) (he : Continuous e)
    (hheight : ∀ t, e t ∈ K ∧ F (e t) = v - ε * t.1 ^ 2)
    (C : Set {x | x ∈ K ∧ F x < v}) (hC : IsClopen C)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : (⟨e ⟨1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∈ C)
    (hn : (⟨e ⟨-1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨-1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∉ C) :
    let A := {x | x ∈ K ∧ F x < v}
    ∃ (hpos : e ⟨r,⟨by linarith,hr1⟩⟩ ∈ A)
      (hneg : e ⟨-r,⟨by linarith,by linarith⟩⟩ ∈ A),
      (⟨e ⟨r,⟨by linarith,hr1⟩⟩,hpos⟩ : A) ∈ C ∧
      (⟨e ⟨-r,⟨by linarith,by linarith⟩⟩,hneg⟩ : A) ∉ C

theorem w2_shifted_core_exact_axes_opposite
    {X : Type*} [TopologicalSpace X] (K : Set X) (F G : X → ℝ) {v c ε : ℝ}
    (hε : 0 < ε)
    (hsub : {x | x ∈ K ∧ G x < c} ⊆ {x | x ∈ K ∧ F x < v})
    (q : X) (e : Set.Icc (-1 : ℝ) 1 → X) (he : Continuous e)
    (hcenter : e ⟨0,by norm_num⟩ = q)
    (hheight : ∀ t, e t ∈ K ∧ F (e t) = v - ε * t.1 ^ 2)
    (hgerm : ∀ᶠ x in 𝓝 q, G x = F x + (c-v))
    (C : Set {x | x ∈ K ∧ F x < v}) (hC : IsClopen C)
    (hp : (⟨e ⟨1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∈ C)
    (hn : (⟨e ⟨-1,by norm_num⟩, (hheight _).1, by
      rw [(hheight ⟨-1,by norm_num⟩).2]; norm_num <;> linarith⟩ : {x | x ∈ K ∧ F x < v}) ∉ C)
    (φ : OpenPartialHomeomorph X Euc5) {R s : ℝ} (hs : 0 < s) (hsR : s < R)
    (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hq : φ.symm 0 = q)
    (hKφ : ∀ y ∈ Metric.closedBall (0 : Euc5) R, φ.symm y ∈ K)
    (hquad : ∀ y ∈ Metric.closedBall (0 : Euc5) R, G (φ.symm y) = c + morseQuad 1 5 y) :
    let A := {x | x ∈ K ∧ F x < v}
    let B := {x | x ∈ K ∧ G x < c}
    let xp := φ.symm (EuclideanSpace.single (0 : Fin 5) s)
    let xn := φ.symm (EuclideanSpace.single (0 : Fin 5) (-s))
    ∃ (E : Set B) (hxp : xp ∈ B) (hxn : xn ∈ B),
      IsClopen E ∧ W2ColorExtends C E ∧
      (((⟨xp,hxp⟩ : B) ∈ E ∧ (⟨xn,hxn⟩ : B) ∉ E) ∨
        ((⟨xn,hxn⟩ : B) ∈ E ∧ (⟨xp,hxp⟩ : B) ∉ E))
```

### BKKPR20_Step1_W2ExtremalColoredTraps5D.lean

```lean
theorem w2_negated_integral_curve_5d
    (X : SmoothVectorField 5 M) (γ : ℝ → M) (hγ : X.IsIntegralCurve γ Set.univ) :
    X.neg.IsIntegralCurve (fun t => γ (-t)) Set.univ

theorem w2_backward_tendsto_critical_of_finite_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) {a : ℝ} (hbd : ∀ t ≥ 0, a ≤ F (Φ (-t) x))
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ (-t) x ∈ K)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (hfinite : {z ∈ K | IsCriticalPt 5 F z}.Finite) :
    ∃ z ∈ K, IsCriticalPt 5 F z ∧ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)

theorem w2_backward_pair_of_opposite_colors_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (p q x y : M) {a c : ℝ} (hqheight : F q = c)
    (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z = p ∨ z = q)
    (hxa : a < F x) (hya : a < F y)
    (htrap : ∀ z ∈ ({x,y} : Set M), ∀ t ≥ 0, a ≤ F (Φ (-t) z) → Φ (-t) z ∈ K)
    (hp : p ∈ {z | z ∈ W ∧ F z < c})
    (hx : x ∈ {z | z ∈ W ∧ F z < c})
    (hy : y ∈ {z | z ∈ W ∧ F z < c})
    (C : Set {z | z ∈ W ∧ F z < c}) (hC : IsClopen C)
    (hpC : ⟨p,hp⟩ ∈ C) (hxC : ⟨x,hx⟩ ∈ C) (hyC : ⟨y,hy⟩ ∉ C)
    (hCb : ∀ z ∈ C, a < F z.1) :
    Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) ∧
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ (-t) y ∈ W) ∧ F (Φ (-T) y) = a

theorem w2_backward_min_limit_meets_outgoing_sphere_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hlim : Tendsto (fun t => Φ (-t) x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R s : ℝ} (hs : 0 < s) (hsR : s < R)
    (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p)
    (hquad : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad 0 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y)
    (hxf : F p + s ^ 2 < F x) {a : ℝ} (ha : a ≤ F p + s ^ 2)
    (W : Set M) (htrap : ∀ t ≥ 0, a ≤ F (Φ (-t) x) → Φ (-t) x ∈ W) :
    ∃ (u : Euc5) (T : ℝ), ‖u‖ = s ∧ 0 < T ∧ Φ T (φ.symm u) = x ∧
      (∀ t ∈ Set.Icc 0 T, Φ t (φ.symm u) ∈ W)
```

### BKKPR20_Step1_W2ExtremalDirectedAnnularFlow5D.lean

```lean
theorem w2_directed_forward_spread (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → CappedInterior U)
    (hγ : IsPosCollinearCurve (W2DirectedMorseData5D.forward S).X_self γ a b) :
    |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4

theorem w2_directed_reverse_spread (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → CappedInterior U)
    (hγ : IsPosCollinearCurve (W2DirectedMorseData5D.reverse S).X_self γ a b) :
    |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4

theorem w2_directed_lieDeriv_nn (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S) (z : CappedInterior U) :
    0 ≤ Dg.X_self.lieDeriv (Dg.F_self ∘ Subtype.val) z

theorem exists_w2_directed_annular_band_cutoff_flow_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S)
    (hspreadX : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve Dg.X_self γ a b → |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4)
    (r₀ R a b a₀ b₀ ε : ℝ) (hε : 0 < ε)
    (ha : -(1/2:ℝ) < a) (hb : b < 11/2)
    (ha₀ : a₀ < a) (hb₀ : b < b₀) :
    let F : CappedInterior U → ℝ := Dg.F_self ∘ Subtype.val
    let r : CappedInterior U → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r₀| ≤ R+(4:ℝ) ∧ a ≤ F z ∧ F z ≤ b}
    let V := {z | |r z-r₀| < R+(4:ℝ)+ε ∧ a₀ < F z ∧ F z < b₀}
    ∃ (Y : SmoothVectorField 5 (CappedInterior U)) (W K_cut : Set (CappedInterior U))
      (Φ : ℝ → CappedInterior U → CappedInterior U),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = Dg.X_self.toFun z) ∧
      (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∃ η : CappedInterior U → ℝ, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ z, η z ∈ Set.Icc (0:ℝ) 1) ∧ (∀ z, Y.toFun z = η z • Dg.X_self.toFun z)) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, ¬ IsCriticalPt 5 F z → 0 < Y.lieDeriv F z) ∧
      (∀ z t, |r (Φ t z)-r z| ≤ (4:ℝ)) ∧
      (∀ z, |r z-r₀| ≤ R → ∀ t, a ≤ F (Φ t z) → F (Φ t z) ≤ b → Φ t z ∈ K)

theorem w2_scaled_directed_flow_descending_chamber_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (Dg : W2DirectedMorseData5D S)
    {n R : ℕ} (hWall : W2DirectedSlabWallSigns S n R Dg.X_self)
    (Y : SmoothVectorField 5 (CappedInterior U)) (η : CappedInterior U → ℝ)
    (hη : ∀ z, 0 ≤ η z) (hY : ∀ z, Y.toFun z = η z • Dg.X_self.toFun z)
    (Φ : ℝ → CappedInterior U → CappedInterior U)
    (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦcurve : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    (x : CappedInterior U)
    (hx : x ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R)) :
    ∀ t ≥ 0, Φ (-t) x ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R)
```

### BKKPR20_Step1_W2ExtremalDirectedConnector5D.lean

```lean
theorem exists_w2_directed_annular_colored_connector_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (Dg : W2DirectedMorseData5D S)
    (hspreadX : ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
      IsPosCollinearCurve Dg.X_self γ a b → |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ 4)
    {n N : ℕ} (hWall : W2DirectedSlabWallSigns S n N Dg.X_self)
    (p q : CappedInterior U)
    {d A B A₀ B₀ ε Rp Rq sp sq : ℝ} (hε : 0 < ε)
    (hA : -(1/2:ℝ) < A) (hB : B < 11/2) (hA₀ : A₀ < A) (hB₀ : B < B₀)
    (hRp : 0 < Rp) (hRq : 0 < Rq) (hsp : 0 < sp) (hspRp : sp < Rp)
    (hsq : 0 < sq) (hsqRq : sq < Rq) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hpa : A < Dg.F_self p.1 - Rp^2) (hpq : Dg.F_self p.1 + Rp^2 < Dg.F_self q.1 - Rq^2)
    (hqb : Dg.F_self q.1 + Rq^2 < B)
    (hNocrit : ∀ z : CappedInterior U,
      |S.r_sm z.1 - S.r_sm p.1| < d+4+ε → A₀ < Dg.F_self z.1 → Dg.F_self z.1 < B₀ →
      IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) z → z=p ∨ z=q)
    {φp φq : OpenPartialHomeomorph (CappedInterior U) Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp,
      Dg.F_self (φp.symm y).1 = Dg.F_self p.1 + morseQuad 0 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq,
      Dg.F_self (φq.symm y).1 = Dg.F_self q.1 + morseQuad 1 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp Dg.X_self.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq Dg.X_self.toFun y = morseGrad2 1 y)
    (hrball : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      |S.r_sm z.1 - S.r_sm p.1| ≤ d)
    (hchq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq,
      φq.symm y ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n N) (n+N))
    (C : Set {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hC : IsClopen C)
    (hpCdom : p ∈ {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hxCdom : φq.symm (insertCoord (0 : Fin 5) (0,σ*sq)) ∈
      {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hyCdom : φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq))) ∈
      {z : CappedInterior U | z.1 ∈ slabWindow S n N ∧ Dg.F_self z.1 < Dg.F_self q.1})
    (hpC : ⟨p,hpCdom⟩ ∈ C)
    (hxC : ⟨φq.symm (insertCoord (0 : Fin 5) (0,σ*sq)),hxCdom⟩ ∈ C)
    (hyC : ⟨φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq))),hyCdom⟩ ∉ C)
    (hCb : ∀ z ∈ C, A < Dg.F_self z.1.1) :
    let M := CappedInterior U
    let F : M → ℝ := Dg.F_self ∘ Subtype.val
    let r : M → ℝ := S.r_sm ∘ Subtype.val
    let K := {z | |r z-r p| ≤ d+4 ∧ A ≤ F z ∧ F z ≤ B}
    let V := {z | |r z-r p| < d+4+ε ∧ A₀ < F z ∧ F z < B₀}
    let xp := φq.symm (insertCoord (0 : Fin 5) (0,σ*sq))
    let xn := φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq)))
    ∃ (Y : SmoothVectorField 5 M) (W K_cut : Set M) (Φ : ℝ → M → M) (u : Euc5) (T : ℝ),
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ V ∧
      (∀ z ∈ W, Y.toFun z = Dg.X_self.toFun z) ∧ (∀ z ∉ K_cut, Y.toFun z = 0) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ s t z, Φ s (Φ t z) = Φ (s+t) z) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ) ∧
      (∀ z, 0 ≤ Y.lieDeriv F z) ∧
      (∀ z ∈ W, z ≠ p → z ≠ q → 0 < Dg.X_self.lieDeriv F z) ∧
      ((φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq) ⊆ W) ∧
      (∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
        ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) ∧
      ‖u‖=sp ∧ 0<T ∧ Φ T (φp.symm u)=xp ∧
      (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm u) ∈ W) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < Dg.X_self.lieDeriv F (Φ t (φp.symm u))) ∧
      (∃ T' > 0, (∀ t ∈ Set.Icc (-T') 0, Φ t xn ∈ W) ∧ F (Φ (-T') xn)=A)
```

### BKKPR20_Step1_W2ExtremalFiniteTrap5D.lean

```lean
theorem w2_tendsto_unique_limit_of_finite_trap_5d
    (γ : ℝ → M) (hγ : Continuous γ)
    {K C : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, γ t ∈ K)
    (hC : C.Finite) (hclusters : ∀ p ∈ K, MapClusterPt p atTop γ → p ∈ C) :
    ∃ p ∈ K ∩ C, Tendsto γ atTop (𝓝 p)

theorem w2_tendsto_critical_of_finite_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ t x ∈ K)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (hfinite : {p ∈ K | IsCriticalPt 5 F p}.Finite) :
    ∃ p ∈ K, IsCriticalPt 5 F p ∧ Tendsto (fun t => Φ t x) atTop (𝓝 p)
```

### BKKPR20_Step1_W2ExtremalFlow5D.lean

```lean
theorem exists_w2_compact_cutoff_flow_5d
    (X : SmoothVectorField 5 M) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (Y : SmoothVectorField 5 M) (W K_cut : Set M) (Φ : ℝ → M → M),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ K_cut ∧ IsCompact K_cut ∧ K_cut ⊆ U ∧
      (∀ x ∈ W, Y.toFun x = X.toFun x) ∧
      (∀ x ∉ K_cut, Y.toFun x = 0) ∧
      (∃ (η : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ η ∧
        (∀ x, η x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x, Y.toFun x = η x • X.toFun x)) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)

theorem w2_flow_agrees_on_segment_5d
    {X Y : SmoothVectorField 5 M} {W : Set M} (hW : IsOpen W)
    (hYX : ∀ x ∈ W, Y.toFun x = X.toFun x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : X.IsIntegralCurve γ I)
    {T : ℝ} (hTI : Set.uIcc 0 T ⊆ I)
    (hγW : ∀ t ∈ Set.uIcc 0 T, γ t ∈ W) :
    ∀ t ∈ Set.uIcc 0 T, Φ t (γ 0) = γ t

theorem w2_flow_cluster_lieDeriv_zero_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    (p : M) (hp : MapClusterPt p atTop (fun t => Φ t x)) :
    X.lieDeriv F p = 0

theorem w2_exists_critical_cluster_of_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ t x ∈ K)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p) :
    ∃ p ∈ K, IsCriticalPt 5 F p ∧ MapClusterPt p atTop (fun t => Φ t x)

theorem w2_tendsto_unique_critical_of_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ t x ∈ K)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (q : M) (hq : ∀ p ∈ K, IsCriticalPt 5 F p → p = q) :
    Tendsto (fun t => Φ t x) atTop (𝓝 q)

theorem w2_nonnegative_smul_flow_spread_5d
    {X Y : SmoothVectorField 5 M} (η : M → ℝ) (hηnn : ∀ z, 0 ≤ η z)
    (hYX : ∀ z, Y.toFun z = η z • X.toFun z)
    (r : M → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b) - r (γ a)| ≤ L)
    (Φ : ℝ → M → M) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦadd : ∀ s t z, Φ s (Φ t z) = Φ (s + t) z)
    (hΦcurve : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    (x : M) (a b : ℝ) (hab : a ≤ b) :
    |r (Φ b x) - r (Φ a x)| ≤ L

theorem w2_morseGrad2_forward_stable_axis_5d
    {k : ℕ} {R : ℝ} {y : ℝ → Euc5}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (morseGrad2 k (y t)) t)
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ R)
    (i : Fin 5) (hi : k ≤ i.1) : y 0 i = 0

theorem w2_convergent_flow_enters_stable_axis_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hlim : Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p) (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y) :
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ t ≥ T, Φ t x ∈ φ.source ∧ φ (Φ t x) ∈ Metric.ball (0 : Euc5) R ∧
        ∀ i : Fin 5, k ≤ i.1 → φ (Φ t x) i = 0)

theorem w2_cluster_height_upper_5d {F : M → ℝ} (hF : Continuous F)
    {γ : ℝ → M} (hmono : Monotone (F ∘ γ))
    {p : M} (hp : MapClusterPt p atTop γ) :
    ∀ t : ℝ, F (γ t) ≤ F p

theorem w2_indexZero_cluster_eq_initial_5d
    {F : M → ℝ} (hF : Continuous F)
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hmono : Monotone (fun t => F (Φ t x)))
    (hpcl : MapClusterPt p atTop (fun t => Φ t x))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p)
    (hquad : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = F p + morseQuad 0 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y) :
    x = p

theorem exists_w2_forward_band_flow_or_critical_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (R a b : ℝ) (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2) :
    ∃ (Y : SmoothVectorField 5 (CappedInterior U)) (W K_cut : Set (CappedInterior U))
      (Φ : ℝ → CappedInterior U → CappedInterior U),
      IsOpen W ∧ IsCompact K_cut ∧
      (∀ x ∈ W, Y.toFun x = S.X_self.toFun x) ∧
      (∀ x ∉ K_cut, Y.toFun x = 0) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      (∀ x, S.r_sm x.1 ≤ R → a ≤ S.F_self x.1 → S.F_self x.1 < b →
        (∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t x ∈ W) ∧ S.F_self (Φ T x).1 = b) ∨
        ∃ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
          S.r_sm p.1 ≤ R + S.R_spread ∧ a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b ∧
          MapClusterPt p atTop (fun t => Φ t x))
```

### BKKPR20_Step1_W2ExtremalJoiningArcs5D.lean

```lean
theorem w2_exists_nearby_endpoint_avoiding_trace
    {V Z : Set M} (hV : IsOpen V) (hZ : IsSmooth2DTrace5D Z)
    (p : M) (hp : p ∈ V) :
    ∃ (q : M) (γ : Path p q), q ∉ Z ∧ ∀ t, γ t ∈ V

theorem w2_other_critical_points_closed_trace
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (p : CappedInterior U) :
    let Z := {w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w ≠ p}
    IsClosed Z ∧ IsSmooth2DTrace5D Z

theorem w2_exists_embedded_bottom_join_avoiding
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    {Z : Set (CappedInterior U)} (hZ : IsClosed Z) (hTrace : IsSmooth2DTrace5D Z)
    (hpZ : p ∉ Z) :
    ∃ γ : ℝ → CappedInterior U,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1/4 : ℝ)) (5/4 : ℝ)) ∧
      γ 0 = p ∧ S.F_self (γ 1).1 < -(1/4 : ℝ) ∧
      Set.InjOn γ (Set.Icc (-(1/32 : ℝ)) (33/32 : ℝ)) ∧
      (∀ t ∈ Set.Icc (-(1/32 : ℝ)) (33/32 : ℝ),
        |S.r_sm (γ t).1 - S.r_sm p.1| < 1/2 ∧ γ t ∉ Z ∧
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) (γ t) → t = 0)) ∧
      (∀ t ∈ Set.Icc (-(1/32 : ℝ)) (33/32 : ℝ),
        ∀ (ch : OpenPartialHomeomorph (CappedInterior U) Euc5),
          ch ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) →
          γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0)
```

### BKKPR20_Step1_W2ExtremalPairTransits5D.lean

```lean
theorem w2_exact_indexZero_backward_ray_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) R) :
    ∀ t : ℝ, t ≤ 0 → Φ t (φ.symm z) = φ.symm (Real.exp (2 * t) • z)

theorem w2_indexZero_same_orbit_same_ray_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y)
    {z w : Euc5} (hz : z ∈ Metric.ball (0 : Euc5) R) (hw : w ∈ Metric.ball (0 : Euc5) R)
    {t : ℝ} (h : Φ t (φ.symm z) = φ.symm w) :
    ∃ c : ℝ, 0 < c ∧ z = c • w

theorem w2_forward_transit_above_critical_trap_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (x : M) {c : ℝ} (hxc : F x < c)
    (htrap : ∀ t ≥ 0, F (Φ t x) ≤ c → Φ t x ∈ K)
    (hheight : ∀ p ∈ K, IsCriticalPt 5 F p → F p < F x) :
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t x ∈ W) ∧ F (Φ T x) = c

theorem w2_forward_transit_avoiding_01_branches_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (p q x : M) (hxnp : x ≠ p) (hxnq : x ≠ q)
    (honly : ∀ a ∈ K, IsCriticalPt 5 F a → a = p ∨ a = q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq : ℝ} (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (s : ℝ) (hs : 0 < s) (hsRq : s < Rq)
    (havoid : ∀ t : ℝ,
      Φ t x ≠ φq.symm (EuclideanSpace.single (0 : Fin 5) s) ∧
      Φ t x ≠ φq.symm (EuclideanSpace.single (0 : Fin 5) (-s)))
    {c : ℝ} (hxc : F x < c)
    (htrap : ∀ t ≥ 0, F (Φ t x) ≤ c → Φ t x ∈ K) :
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t x ∈ W) ∧ F (Φ T x) = c

theorem w2_single_eq_insertCoord_5d (k : Fin 5) (s : ℝ) :
    EuclideanSpace.single k s = insertCoord k (0, s)

theorem w2_forward_transit_nonconnecting_0_ray_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (p q : M) (honly : ∀ a ∈ K, IsCriticalPt 5 F a → a = p ∨ a = q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq : ℝ} (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (sp sq : ℝ) (hsp : 0 < sp) (hspRp : sp < Rp) (hsq : 0 < sq) (hsqRq : sq < Rq)
    (Tc : ℝ)
    (hconn : Φ Tc (φp.symm (insertCoord (0 : Fin 5) (0, sp))) =
      φq.symm (insertCoord (0 : Fin 5) (0, sq)))
    (hother : ∃ t : ℝ, F (Φ t (φq.symm (insertCoord (0 : Fin 5) (0, -sq)))) < F p)
    (hFpq : F p + Rp ^ 2 < F q)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) Rp) (hz0 : z ≠ 0)
    (hnotRay : ¬ (dropCoord (0 : Fin 5) z = 0 ∧ 0 < z (0 : Fin 5)))
    {c : ℝ} (hxc : F (φp.symm z) < c)
    (htrap : ∀ t ≥ 0, F (Φ t (φp.symm z)) ≤ c → Φ t (φp.symm z) ∈ K) :
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm z) ∈ W) ∧ F (Φ T (φp.symm z)) = c
```

### BKKPR20_Step1_W2ExtremalRotatedSphereTransits5D.lean

```lean
theorem w2_01_rotated_pair_sphere_transits_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (p q : M) (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z=p ∨ z=q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq sp sq A a b B Tc : ℝ}
    (hRp : 0 < Rp) (hRq : 0 < Rq) (hsp : 0 < sp) (hspRp : sp < Rp/4)
    (hsq : 0 < sq) (hsqRq : sq < Rq/5)
    (hA : A < a) (hB : b < B)
    (hpa : a < F p - Rp^2) (hpq : F p + Rp^2 < F q - Rq^2) (hqb : F q + Rq^2 < b)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, F (φq.symm y) = F q + morseQuad 1 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (vp : Euc5) (hvp : ‖vp‖=1) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (hconn : Φ Tc (φp.symm (sp • vp)) = φq.symm (insertCoord (0 : Fin 5) (0,σ*sq)))
    (hother : ∃ T > 0, F (Φ (-T) (φq.symm (insertCoord (0 : Fin 5) (0,-(σ*sq))))) = A)
    (htrap : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) :
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      (∀ i : Fin 5, i.1 < 0 → y i = 0) → y ≠ (3*Rp/4) • vp →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm y) ∈ W) ∧ b < F (Φ T (φp.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      (∀ i : Fin 5, i.1 < 1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φq.symm y) ∈ W) ∧ b < F (Φ T (φq.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      (∀ i : Fin 5, 0 < i.1 → y i = 0) →
      y ≠ (3*Rq/4) • EuclideanSpace.single (0 : Fin 5) σ →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φq.symm y) ∈ W) ∧ F (Φ (-T) (φq.symm y)) < a) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      (∀ i : Fin 5, 0 ≤ i.1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φp.symm y) ∈ W) ∧ F (Φ (-T) (φp.symm y)) < a)
```

### BKKPR20_Step1_W2ExtremalSphereTransits5D.lean

```lean
theorem w2_indexZero_poincare_transverse
    (L : Euc4 ≃L[ℝ] Euc4) (w : Euc4) (h : projV4 (0 : Fin 5) (L w) = 0) : w = 0

theorem w2_abs_morseQuad_le_norm_sq (k : ℕ) (y : Euc5) : |morseQuad k 5 y| ≤ ‖y‖ ^ 2

theorem w2_01_pair_sphere_transits_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (p q : M) (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z=p ∨ z=q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq sp sq A a b B Tc : ℝ}
    (hRp : 0 < Rp) (hRq : 0 < Rq) (hsp : 0 < sp) (hspRp : sp < Rp/4)
    (hsq : 0 < sq) (hsqRq : sq < Rq/5)
    (hA : A < a) (hB : b < B)
    (hpa : a < F p - Rp^2) (hpq : F p + Rp^2 < F q - Rq^2) (hqb : F q + Rq^2 < b)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, F (φq.symm y) = F q + morseQuad 1 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (hconn : Φ Tc (φp.symm (insertCoord (0 : Fin 5) (0,sp))) = φq.symm (insertCoord (0 : Fin 5) (0,sq)))
    (hother : ∃ T > 0, F (Φ (-T) (φq.symm (insertCoord (0 : Fin 5) (0,-sq)))) = A)
    (htrap : ∀ z ∈ (φp.symm '' Metric.closedBall (0 : Euc5) Rp) ∪ (φq.symm '' Metric.closedBall (0 : Euc5) Rq),
      ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) :
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      projU4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 →
      ¬ (dropCoord (0 : Fin 5) y = 0 ∧ 0 < y (0 : Fin 5)) →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm y) ∈ W) ∧ b < F (Φ T (φp.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      projU4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 → y (0 : Fin 5) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φq.symm y) ∈ W) ∧ b < F (Φ T (φq.symm y))) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rq/4),
      projV4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 →
      ¬ (dropCoord (0 : Fin 5) y = 0 ∧ 0 < y (0 : Fin 5)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φq.symm y) ∈ W) ∧ F (Φ (-T) (φq.symm y)) < a) ∧
    (∀ y ∈ Metric.sphere (0 : Euc5) (3*Rp/4),
      projV4 (0 : Fin 5) (dropCoord (0 : Fin 5) y) = 0 → y (0 : Fin 5) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φp.symm y) ∈ W) ∧ F (Φ (-T) (φp.symm y)) < a)
```

### BKKPR20_Step1_W2ExtremalStableBranches5D.lean

```lean
theorem w2_exact_morse_stable_ray_flow_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) R)
    (hstable : ∀ i : Fin 5, k ≤ i.1 → z i = 0) :
    ∀ t : ℝ, 0 ≤ t → Φ t (φ.symm z) = φ.symm (Real.exp (-2 * t) • z)

theorem w2_indexOne_limit_meets_incoming_branch_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hne : x ≠ p) (hlim : Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 1 y)
    (s : ℝ) (hs : 0 < s) (hsR : s < R) :
    ∃ t : ℝ, Φ t x = φ.symm (EuclideanSpace.single (0 : Fin 5) s) ∨
      Φ t x = φ.symm (EuclideanSpace.single (0 : Fin 5) (-s))
```

### BKKPR20_Step1_W2FiniteCancellation5D.lean

```lean
theorem w2_exists_finite_boundedSpread_cancellation_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {ι : Type} [Fintype ι]
    (W₀ K_cut₀ : ι → Set (CappedInterior U))
    (hW₀_open : ∀ i, IsOpen (W₀ i)) (hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (hW₀_pw : Pairwise (Disjoint on W₀))
    (hW₀_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W₀ i))
    (X_cut₀ : ι → SmoothVectorField 5 (CappedInterior U))
    (hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = S.X_self.toFun x)
    (hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → CappedInterior U → CappedInterior U)
    (hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → CappedInterior U) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrq : ∀ i, 0 < r_q i)
    (hsp : ∀ i, 0 < s_p i) (hsp_lt : ∀ i, s_p i < r_p i / 4)
    (hsq : ∀ i, 0 < s_q i) (hsq_lt : ∀ i, s_q i < r_q i / 5)
    (hT₀ : ∀ i, 0 < T₀ i)
    (hFa_p : ∀ i, a i < S.F_self (p i).1 - (r_p i) ^ 2)
    (hFpq_lt : ∀ i, S.F_self (p i).1 + (r_p i) ^ 2 < S.F_self (q i).1 - (r_q i) ^ 2)
    (hFq_b : ∀ i, S.F_self (q i).1 + (r_q i) ^ 2 < b i)
    (hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x)
    (φ_p φ_q : ι → OpenPartialHomeomorph (CappedInterior U) Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), S.F_self ((φ_p i).symm y).1 = S.F_self (p i).1 + morseQuad (k i).1 5 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), S.F_self ((φ_q i).symm y).1 = S.F_self (q i).1 + morseQuad ((k i).1 + 1) 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) S.X_self.toFun y = morseGrad2 (k i).1 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) S.X_self.toFun y = morseGrad2 ((k i).1 + 1) y)
    (hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (htrans : ∀ i, ∀ (P_ret : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P_ret 0 = 0 → τ 0 = T₀ i → HasFDerivAt P_ret L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P_ret w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_p i).symm y)).1)
    (hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_q i).symm y)).1)
    (hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_q i).symm y)).1 < a i)
    (hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_p i).symm y)).1 < a i)
    {d : ℝ} (hd : 0 ≤ d)
    (hrW₀ : ∀ i x, x ∈ W₀ i → ∀ y, y ∈ W₀ i →
      |S.r_sm y.1 - S.r_sm x.1| ≤ d) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S')
      (K_supp : ι → Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧
      S'.R_spread = (Fintype.card ι + 1 : ℝ) * S.R_spread + Fintype.card ι * d ∧
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x | a i < S.F_self x.1 ∧ S.F_self x.1 < b i}) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1) ∧
      C'.V₀ ⊆ C_col.V₀ ∧ C'.V₁ ⊆ C_col.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
          ∀ x ∈ V, S'.X_self.toFun x = S.X_self.toFun x ∧ S'.F_self x.1 = S.F_self x.1)
```

### BKKPR20_Step1_W2FivePairCancellation5D.lean

```lean
theorem w2_cancel_prepared_five_pair
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (B : W2PreparedFivePair5D S p) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p

theorem w2_eliminate_one_five_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hground : W2AscendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hi : (S.critIdx p).1 = 5) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p
```

### BKKPR20_Step1_W2FivePairPreparation5D.lean

```lean
theorem w2_reverse_grounded_window_of_primary
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    {p : CappedInterior U} {m : ℕ} (hp : p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ R : ℕ, R ≤ 1 ∧ Odd (m+R) ∧ p.1 ∈ slabWindow S m R ∧
      ∀ x ∈ slabWindow S m R,
        (connectedComponentIn (slabWindow S m R) x ∩ Set.range (cappedTop U)).Nonempty

theorem w2_raise_to_local_highest_incidence
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (m N : ℕ) (hqm : q ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (K : Set (CappedInterior U)),
      IsCompact K ∧ K ⊆ slabO5 S.r_sm S.slabCut m ∧
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x → x ≠ q →
        S'.F_self x.1 = S.F_self x.1) ∧
      (∀ z : CappedCylinder U, S'.F_self q.1 < S'.F_self z → S.F_self q.1 < S.F_self z) ∧
      (∀ x : CappedInterior U, ((S.critIdx q).1 : ℝ)+1/4 ≤ S'.F_self x.1 →
        S'.F_self x.1 = S.F_self x.1) ∧
      ((S'.F_self ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 q] fun x =>
        S.F_self x.1 + (S'.F_self q.1-S.F_self q.1)) ∧
      ∃ a : ℝ, ((S.critIdx q).1 : ℝ) - 1/4 < a ∧ a < S'.F_self q.1 ∧
        ∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x →
          S'.critIdx x = S'.critIdx q → x ≠ q → S'.r_sm x.1 ≤ S'.slabCut N → S'.F_self x.1 < a

theorem w2_exists_prepared_five_pair
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hground : W2AscendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hi : (S.critIdx p).1 = 5) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      Nonempty (W2PreparedFivePair5D T p)
```

### BKKPR20_Step1_W2FlowBoxCutoffs5D.lean

```lean
theorem w2_exists_compact_height_normalization
    (Y : SmoothVectorField 5 M) {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {L : Set M} (hL : IsCompact L) (hreg : ∀ x ∈ L, 0 < Y.lieDeriv F x) :
    ∃ (X : SmoothVectorField 5 M) (K : Set M) (V : Set M),
      IsCompact K ∧ IsOpen V ∧ L ⊆ V ∧ V ⊆ K ∧
      (∀ x ∉ K, X.toFun x = 0) ∧
      (∀ x ∈ V, ∃ c : ℝ, 0 < c ∧ X.toFun x = c • Y.toFun x) ∧
      (∀ x ∈ V, X.lieDeriv F x = 1)

theorem w2_exists_invariant_flowBox_cutoff
    (Y X : SmoothVectorField 5 M) {F : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (Φ : ℝ → M → M)
    (hΦ₀ : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦderiv : ∀ (f : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f →
        ∀ t x, HasDerivAt (fun τ => f (Φ τ x)) (X.lieDeriv f (Φ t x)) t)
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W)
    (hcol : ∀ x ∈ W, ∃ c : ℝ, 0 < c ∧ X.toFun x = c • Y.toFun x)
    (hunit : ∀ x ∈ W, X.lieDeriv F x = 1)
    {v Δ : ℝ} (hΔ : 0 < Δ)
    (htube : ∀ x ∈ K, ∀ t ∈ Set.Icc (-(3 / 2 : ℝ) * Δ) ((3 / 2 : ℝ) * Δ),
      Φ t (Φ (v - F x) x) ∈ W) :
    ∃ χ : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ x ∈ W, Y.lieDeriv χ x = 0) ∧
      tsupport (fun x => χ x * layerSqueezeCutoff Δ (F x - v)) ⊆ W

theorem w2_flowBoxBarrierData_of_normalized_tubes
    {ι : Type*} {N : ℕ} {K W : ι → Set M}
    {F : M → ℝ} (Y : SmoothVectorField 5 M)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (layer : ι → Fin N) (v : Fin N → ℝ) (Δ : ι → ℝ)
    (hΔ : ∀ i, 0 < Δ i)
    (hK : ∀ i, IsCompact (K i)) (hW : ∀ i, IsOpen (W i))
    (hheight : ∀ i x, x ∈ K i → |F x - v (layer i)| < Δ i)
    (X : ι → SmoothVectorField 5 M) (Φ : ι → ℝ → M → M)
    (hΦ₀ : ∀ i x, Φ i 0 x = x)
    (hΦadd : ∀ i s t x, Φ i s (Φ i t x) = Φ i (s+t) x)
    (hΦsm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ i)))
    (hΦderiv : ∀ i (f : M → ℝ), ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f →
      ∀ t x, HasDerivAt (fun τ => f (Φ i τ x)) ((X i).lieDeriv f (Φ i t x)) t)
    (hcol : ∀ i x, x ∈ W i → ∃ c : ℝ, 0 < c ∧ (X i).toFun x = c • Y.toFun x)
    (hunit : ∀ i x, x ∈ W i → (X i).lieDeriv F x = 1)
    (htube : ∀ i x, x ∈ K i → ∀ t ∈ Set.Icc (-(3 / 2 : ℝ) * Δ i) ((3 / 2 : ℝ) * Δ i),
      Φ i t (Φ i (v (layer i) - F x) x) ∈ W i) :
    Nonempty (FlowBoxBarrierData5D K W F Y layer)
```

### BKKPR20_Step1_W2Forest5D.lean

```lean
theorem w2_reachesGround_endpoints_iff (src dst : E → V) (roots : Set V) (e : E) :
    W2ReachesGround src dst roots (src e) ↔ W2ReachesGround src dst roots (dst e)

theorem w2_exists_rooted_cancellation_forest
    (src dst : E → V) (roots : Set V)
    (hground : ∀ v, W2ReachesGround src dst roots v) :
    ∃ (rank : V → ℕ) (edge : {v : V // v ∉ roots} → E)
      (parent : {v : V // v ∉ roots} → V),
      (∀ v, rank v = 0 ↔ v ∈ roots) ∧
      (∀ v, (src (edge v) = v.1 ∧ dst (edge v) = parent v) ∨
            (dst (edge v) = v.1 ∧ src (edge v) = parent v)) ∧
      (∀ v, rank (parent v) < rank v.1) ∧
      Injective edge

theorem w2_forest_has_leaf_in_finite_remaining
    (rank : V → ℕ) (roots : Set V)
    (parent : {v : V // v ∉ roots} → V)
    (hlt : ∀ v, rank (parent v) < rank v.1)
    (remaining : Finset {v : V // v ∉ roots}) (hne : remaining.Nonempty) :
    ∃ v ∈ remaining, ∀ w ∈ remaining, parent w ≠ v.1

theorem w2_reachable_of_clopen_grounded_pieces
    (src dst : E → V) (roots : Set V) (G : Set L)
    (VP : V → Set L) (EP : E → Set L)
    (hVclosed : ∀ v, IsClosed (VP v)) (hEclosed : ∀ e, IsClosed (EP e))
    (hVne : ∀ v, (VP v).Nonempty)
    (hVdisj : Pairwise (Disjoint on VP)) (hEdisj : Pairwise (Disjoint on EP))
    (hinc : ∀ e v x, x ∈ VP v → x ∈ EP e → v = src e ∨ v = dst e)
    (hcover : (⋃ v, VP v) ∪ (⋃ e, EP e) = Set.univ)
    (hGsub : G ⊆ ⋃ v : roots, VP v.1)
    (hclopen : ∀ C : Set L, IsClopen C → Disjoint C G → C = ∅) :
    ∀ v, W2ReachesGround src dst roots v

theorem w2_rooted_forest_of_codim2_retract_pieces
    {K : Type*} [TopologicalSpace K] {M₀ Z L₀ : Set K}
    (hZ_closed : IsClosed Z) (hM₀_L₀ : M₀ ⊆ L₀) (hL₀_disj : Disjoint L₀ Z)
    (hground : ∀ x : K, (connectedComponent x ∩ M₀).Nonempty)
    (hdense : Dense (Zᶜ : Set K))
    (hloc_conn : ∀ z ∈ Z, ∃ W : Set K, IsOpen W ∧ z ∈ W ∧ IsPreconnected (W \ Z))
    (π : (Zᶜ : Set K) → L₀) (hπ_cont : Continuous π)
    (hπ_fix : ∀ x : L₀, π ⟨x.1, Set.disjoint_left.mp hL₀_disj x.2⟩ = x)
    (src dst : E → V) (roots : Set V)
    (VP : V → Set L₀) (EP : E → Set L₀)
    (hVclosed : ∀ v, IsClosed (VP v)) (hEclosed : ∀ e, IsClosed (EP e))
    (hVne : ∀ v, (VP v).Nonempty)
    (hVdisj : Pairwise (Disjoint on VP)) (hEdisj : Pairwise (Disjoint on EP))
    (hinc : ∀ e v x, x ∈ VP v → x ∈ EP e → v = src e ∨ v = dst e)
    (hcover : (⋃ v, VP v) ∪ (⋃ e, EP e) = Set.univ)
    (hGsub : {x : L₀ | x.1 ∈ M₀} ⊆ ⋃ v : roots, VP v.1) :
    ∃ (rank : V → ℕ) (edge : {v : V // v ∉ roots} → E)
      (parent : {v : V // v ∉ roots} → V),
      (∀ v, rank v = 0 ↔ v ∈ roots) ∧
      (∀ v, (src (edge v) = v.1 ∧ dst (edge v) = parent v) ∨
            (dst (edge v) = v.1 ∧ src (edge v) = parent v)) ∧
      (∀ v, rank (parent v) < rank v.1) ∧
      Injective edge
```

### BKKPR20_Step1_W2GroundedChambers5D.lean

```lean
theorem w2_slabCut_half_gap (S : WallTrappedSelfIndexedStructure hU D eU δ) (j : ℕ) :
    S.slabCut j + 1/2 < S.slabCut (j+1)

theorem w2_grounded_single_descending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (n : ℕ) (heven : Even n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 0) :
    (connectedComponentIn (slabWindow S n 0) w ∩ Set.range (cappedBottom U)).Nonempty

theorem w2_bottom_homotopy_radius_small
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm ((singleEndProperHCobordismOfCapped hU D eU).H₀ (w,t)) - S.r_sm w| < 3/8

theorem w2_grounded_expanded_ascending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (n : ℕ) (hn : Odd n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 1) :
    (connectedComponentIn (slabWindow S n 1) w ∩ Set.range (cappedBottom U)).Nonempty

theorem w2_exists_grounded_downward_window
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8) (w : CappedCylinder U) :
    ∃ n R : ℕ, R ≤ 1 ∧ Even (n+R) ∧ w ∈ slabWindow S n R ∧
      ∀ x ∈ slabWindow S n R,
        (connectedComponentIn (slabWindow S n R) x ∩ Set.range (cappedBottom U)).Nonempty

theorem exists_w2_merging_core_for_any_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    (H : W2DescendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (n R : ℕ) (a b : ℝ) (C : Set (w2SlabSublevel S n R a))
      (hp_a : p.1 ∈ w2SlabSublevel S n R a),
      R ≤ 1 ∧ Even (n+R) ∧ IsClopen C ∧
      (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
        (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCore5D S n R a b C
```

### BKKPR20_Step1_W2IncidenceReordering5D.lean

```lean
theorem w2_lower_wallTrapped_critical_preserve_incidence
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m)
    {lo hi : ℝ}
    (hlo : ((S.critIdx p).1 : ℝ) - 1 / 4 ≤ lo)
    (hhi : hi ≤ ((S.critIdx p).1 : ℝ) + 1 / 4)
    (hlt : lo < hi) (hlo_lt : lo < S.F_self p.1) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 ∈ Set.Ioo lo hi ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1) ∧
      (∀ z : CappedCylinder U, S'.F_self z < S'.F_self p.1 → S.F_self z < S.F_self p.1) ∧
      (∀ x : CappedInterior U, S'.F_self x.1 ≤ lo → S'.F_self x.1 = S.F_self x.1) ∧
      ((fun w : CappedInterior U => S'.F_self w.1) =ᶠ[𝓝 p] fun w =>
        S.F_self w.1 + (S'.F_self p.1 - S.F_self p.1))

theorem w2_raise_wallTrapped_critical_preserve_incidence
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m)
    {lo hi : ℝ}
    (hlo : ((S.critIdx p).1 : ℝ) - 1 / 4 ≤ lo)
    (hhi : hi ≤ ((S.critIdx p).1 : ℝ) + 1 / 4)
    (hlt : lo < hi) (hhi_lt : S.F_self p.1 < hi) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 ∈ Set.Ioo lo hi ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1) ∧
      (∀ z : CappedCylinder U, S'.F_self p.1 < S'.F_self z → S.F_self p.1 < S.F_self z) ∧
      (∀ x : CappedInterior U, hi ≤ S'.F_self x.1 → S'.F_self x.1 = S.F_self x.1) ∧
      ((fun w : CappedInterior U => S'.F_self w.1) =ᶠ[𝓝 p] fun w =>
        S.F_self w.1 + (S'.F_self p.1 - S.F_self p.1))
```

### BKKPR20_Step1_W2LocalExtremalPreparation5D.lean

```lean
theorem w2_critical_mem_primary_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {p : CappedInterior U} (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ m : ℕ, p ∈ slabO1 S.r_sm S.slabCut m

theorem w2_exists_extremal_height_gaps
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (p : CappedInterior U)
    (k : Fin 6) (N : ℕ) :
    ∃ l u : ℝ, (k.1 : ℝ) - 1/4 < l ∧ l < u ∧ u < (k.1 : ℝ) + 1/4 ∧
      ∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
        S.critIdx x = k → x ≠ p → S.r_sm x.1 ≤ S.slabCut N →
        l < S.F_self x.1 ∧ S.F_self x.1 < u

theorem w2_raise_to_local_highest
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m N : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (K : Set (CappedInterior U)),
      IsCompact K ∧ K ⊆ slabO5 S.r_sm S.slabCut m ∧
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x → x ≠ p →
        S'.F_self x.1 = S.F_self x.1) ∧
      ∃ a : ℝ, ((S.critIdx p).1 : ℝ) - 1/4 < a ∧ a < S'.F_self p.1 ∧
        ∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x →
          S'.critIdx x = S'.critIdx p → x ≠ p → S'.r_sm x.1 ≤ S'.slabCut N → S'.F_self x.1 < a

theorem w2_lower_to_local_lowest
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (q : CappedInterior U) (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (m N : ℕ) (hqm : q ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (K : Set (CappedInterior U)),
      IsCompact K ∧ K ⊆ slabO5 S.r_sm S.slabCut m ∧
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x → x ≠ q →
        S'.F_self x.1 = S.F_self x.1) ∧
      (∀ z : CappedCylinder U, S'.F_self z < S'.F_self q.1 → S.F_self z < S.F_self q.1) ∧
      (∀ x : CappedInterior U, S'.F_self x.1 ≤ ((S.critIdx q).1 : ℝ)-1/4 →
        S'.F_self x.1 = S.F_self x.1) ∧
      ((S'.F_self ∘ Subtype.val : CappedInterior U → ℝ) =ᶠ[𝓝 q] fun x =>
        S.F_self x.1 + (S'.F_self q.1-S.F_self q.1)) ∧
      ∃ b : ℝ, b < ((S.critIdx q).1 : ℝ) + 1/4 ∧ S'.F_self q.1 < b ∧
        ∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x →
          S'.critIdx x = S'.critIdx q → x ≠ q → S'.r_sm x.1 ≤ S'.slabCut N → b < S'.F_self x.1

theorem isOpen_w2WallFree (S : WallTrappedSelfIndexedStructure hU D eU δ) :
    IsOpen (w2WallFree S)

theorem w2_align_local_wallTrapped_chart
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    {p : CappedInterior U} (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    {φ : OpenPartialHomeomorph (CappedInterior U) Euc5}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U))
    (hps : p ∈ φ.source) (hp0 : φ p = 0)
    (hquad : ∀ y ∈ φ.target, S.F_self (φ.symm y).1 =
      S.F_self p.1 + morseQuad (S.critIdx p).1 5 y)
    {V : Set (CappedInterior U)} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (r : ℝ),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.F_self = S.F_self ∧ S'.critIdx = S.critIdx ∧
      0 < r ∧ Metric.closedBall (0:Euc5) r ⊆ φ.target ∧
      IsCompact (φ.symm '' Metric.closedBall (0:Euc5) r) ∧
      φ.symm '' Metric.closedBall (0:Euc5) r ⊆ V ∩ w2WallFree S ∧
      (∀ x ∉ φ.symm '' Metric.closedBall (0:Euc5) r, S'.X_self.toFun x = S.X_self.toFun x) ∧
      ∀ y ∈ Metric.closedBall (0:Euc5) (r/2),
        chartVec φ S'.X_self.toFun y = morseGrad2 (S.critIdx p).1 y
```

### BKKPR20_Step1_W2LocallyFiniteCancellation5D.lean

```lean
theorem w2_glue_locallyFinite_chamber_cancellations
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    {ι : Type*} (W K : ι → Set (CappedInterior U))
    (T : ι → BoundedSpreadMorseStructure5D hU D eU δ)
    (H : ∀ i, W2CompactCancellation5D S (T i) (K i))
    (hW : ∀ i, IsOpen (W i)) (hdisj : Pairwise (Disjoint on W))
    (hKW : ∀ i, K i ⊆ W i)
    (hlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    {R : ℝ} (hR : 0 < R)
    (hspread : ∀ Y : SmoothVectorField 5 (CappedInterior U),
      (∀ w, (∀ i, w ∉ K i) → Y.toFun w = S.X_self.toFun w) →
      ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U,
        IsPosCollinearCurve Y γ a b →
        |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ R) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.R_spread = R ∧ S'.critIdx = S.critIdx ∧
      (∀ i w, w ∈ W i →
        S'.F_self w.1 = (T i).F_self w.1 ∧ S'.X_self.toFun w = (T i).X_self.toFun w) ∧
      (∀ w, (∀ i, w ∉ K i) →
        S'.F_self w.1 = S.F_self w.1 ∧ S'.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ i w, w ∈ W i →
        (IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
          IsCriticalPt 5 ((T i).F_self ∘ Subtype.val) w)) ∧
      (∀ w, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧
        ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
          ∀ x ∈ V, S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w)
```

### BKKPR20_Step1_W2MarkedReverseStrictCore5D.lean

```lean
theorem w2_directed_extend_color_to_strict_height
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (A : W2DirectedMorseData5D S)
    {n R : ℕ} (hWalls : W2DirectedSlabWallSigns S n R A.X_self)
    {a v : ℝ} (ha : -(1/2:ℝ) < a) (hav : a < v) (hv : v < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ A.F_self p.1 → A.F_self p.1 < v → ¬ IsCriticalPt 5 (A.F_self ∘ Subtype.val) p)
    (C : Set (w2DirectedSlabSublevel S A n R a)) (hC : IsClopen C) :
    let B : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ A.F_self w < v}
    ∃ E : Set B, IsClopen E ∧ W2ColorExtends C E

theorem w2_exists_marked_reverse_strict_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (hodd : Odd (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedTop U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 5) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (q : CappedInterior U) (ε : ℝ) (e : Set.Icc (-1 : ℝ) 1 → CappedInterior U),
      IsCriticalPt 5 (A.F_self ∘ Subtype.val) q ∧ (A.critIdx q).1 = 1 ∧
      q.1 ∈ slabWindow S n R ∧ 0 < ε ∧
      Continuous e ∧ e ⟨0,by norm_num⟩ = q ∧
      (∀ t, (e t).1 ∈ slabWindow S n R ∧ A.F_self (e t).1 =
        A.F_self q.1 - ε * t.1^2) ∧
      let L : Set (CappedInterior U) := {x | x.1 ∈ slabWindow S n R ∧ A.F_self x.1 < A.F_self q.1}
      ∃ (C : Set L) (hpL : p ∈ L)
        (hp1 : e ⟨1,by norm_num⟩ ∈ L) (hn1 : e ⟨-1,by norm_num⟩ ∈ L),
        IsClopen C ∧ (⟨p,hpL⟩ : L) ∈ C ∧
        (∀ x ∈ C, A.F_self p.1 ≤ A.F_self x.1.1) ∧
        (⟨e ⟨1,by norm_num⟩,hp1⟩ : L) ∈ C ∧ (⟨e ⟨-1,by norm_num⟩,hn1⟩ : L) ∉ C
```

### BKKPR20_Step1_W2MarkedStrictCore5D.lean

```lean
theorem w2_exists_marked_strict_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (q : CappedInterior U) (ε : ℝ) (e : Set.Icc (-1 : ℝ) 1 → CappedInterior U),
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧ (S.critIdx q).1 = 1 ∧
      q.1 ∈ slabWindow S n R ∧ 0 < ε ∧
      Continuous e ∧ e ⟨0,by norm_num⟩ = q ∧
      (∀ t, (e t).1 ∈ slabWindow S n R ∧ S.F_self (e t).1 =
        S.F_self q.1 - ε * t.1^2) ∧
      let L : Set (CappedInterior U) := {x | x.1 ∈ slabWindow S n R ∧ S.F_self x.1 < S.F_self q.1}
      ∃ (C : Set L) (hpL : p ∈ L)
        (hp1 : e ⟨1,by norm_num⟩ ∈ L) (hn1 : e ⟨-1,by norm_num⟩ ∈ L),
        IsClopen C ∧ (⟨p,hpL⟩ : L) ∈ C ∧
        (∀ x ∈ C, S.F_self p.1 ≤ S.F_self x.1.1) ∧
        (⟨e ⟨1,by norm_num⟩,hp1⟩ : L) ∈ C ∧ (⟨e ⟨-1,by norm_num⟩,hn1⟩ : L) ∉ C
```

### BKKPR20_Step1_W2MiddleShellPaths5D.lean

```lean
theorem w2_middleShellPaths_of_upper3Layer (hL : 0 ≤ L) (C : ℝ)
    (hC : 0 ≤ C) (hpaths : HasControlledPaths (fun m : {x : X // F x = b} => r m.1) C) :
    HasControlledPaths (fun m : {x : X // F x = a} => r m.1)
      (4 * (2 * L + 1 / 4 + 1 / 8) + C + 2 * (2 * L + 1 / 4) + 2)

theorem w2_controlledPaths_homeo {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {r : B → ℝ} {C : ℝ} (e : A ≃ₜ B) (h : HasControlledPaths r C) :
    HasControlledPaths (fun x : A => r (e x)) C

theorem w2_middleShellPaths_of_verticalCollar_5d
    (S : BoundedSpreadPure23Data5D hU D eU δ) (C_col_v : BoundedSpreadVerticalCollar5D S)
    (hTop : HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2)) :
    Step2MiddleShellPaths5D S
```

### BKKPR20_Step1_W2NonVacuityBirth5D.lean

```lean
theorem w2_exists_nonempty_23_package_of_regular_source
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (hreg : ∀ w : CappedInterior U, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w)
    (hvert : ∀ w : CappedInterior U, tangentSpaceCastModel (𝓘(ℝ,Euc5)) w (S.X_self.toFun w) =
      EuclideanSpace.single (4:Fin 5) (1:ℝ))
    (p₀ : CappedInterior U) (hp₀ : S.F_self p₀.1 = 5/2) :
    ∃ S23 : BoundedSpreadPure23Data5D hU D eU δ,
      Nonempty (BoundedSpreadCobordismPackage5D S23) ∧
      Nonempty (Σ n : ℕ, Fin (S23.slabCount 2 n)) ∧
      Nonempty (Σ n : ℕ, Fin (S23.slabCount 3 n))
```

### BKKPR20_Step1_W2NonVacuityHeight5D.lean

```lean
theorem w2_exists_pair_height_normalization (x y : ℝ)
    (hx : 9/4 < x) (hxy : x < y) (hy : y < 11/4) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ 1 ∨ 4 ≤ t → φ t=t) ∧
      φ x = 2 ∧ φ y = 3 ∧
      φ =ᶠ[𝓝 x] (fun t => t + (2-x)) ∧
      φ =ᶠ[𝓝 y] (fun t => t + (3-y))
```

### BKKPR20_Step1_W2NonVacuitySource5D.lean

```lean
theorem w2_exists_regular_vertical_model_source :
    ∃ (S : BoundedSpreadMorseStructure5D isOpen_univ w2ModelCappedEndData
      (Homeomorph.Set.univ Euc4) w2ModelRadius)
      (C : BoundedSpreadBoundaryCollar5D S),
      (∀ w : Mmod, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) ∧
      (∀ w : Mmod, tangentSpaceCastModel (𝓘(ℝ,Euc5)) w (S.X_self.toFun w) =
        EuclideanSpace.single (4:Fin 5) (1:ℝ)) ∧
      (∀ w : Wmod, S.F_self w = 6*cappedHeight Umod w - 1/2) ∧
      (∀ w : Wmod, S.r_sm w = S.r_sm (cappedBottom Umod w.1.1)) ∧
      C.V₀ = {w : Wmod | cappedHeight Umod w < 1/8} ∧
      C.V₁ = {w : Wmod | 7/8 < cappedHeight Umod w}
```

### BKKPR20_Step1_W2ObligationV2_5D.lean

```lean
theorem exists_w2_preparedInitial_topShellPaths_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
      W2PreparedInitial5D S ∧ W2CollarVertical5D C ∧ HasControlledEndPaths5D S 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2)

theorem step1B_of_v2 (h : BKKPR20Step1BObligation5D_v2) : BKKPR20Step1BObligation5D

theorem bkkpr20Step1BObligation5D_v2_of_w2Plans
    (hElim : W2ZeroFivePlanHyp5D) (hTrade : W2OneFourPlanHyp5D)
    (hLevel : W2SameLevelPlanHyp5D) : BKKPR20Step1BObligation5D_v2
```

### BKKPR20_Step1_W2PairCharts5D.lean

```lean
theorem w2_exists_indexed_morse_chart
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {p : CappedInterior U} (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      p ∈ φ.source ∧ φ p = 0 ∧ φ.symm 0 = p ∧
      ∀ y ∈ φ.target, S.F_self (φ.symm y).1 =
        S.F_self p.1 + morseQuad (S.critIdx p).1 5 y

theorem w2_exists_disjoint_aligned_pair_charts
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    {p q : CappedInterior U}
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    {Vₚ Vq : Set (CappedInterior U)} (hVp : IsOpen Vₚ) (hVq : IsOpen Vq)
    (hpV : p ∈ Vₚ) (hqV : q ∈ Vq) (hdisj : Disjoint Vₚ Vq)
    {a b : ℝ} (ha : a < S.F_self p.1) (hab : S.F_self p.1 < S.F_self q.1)
    (hb : S.F_self q.1 < b) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U))
      (φp φq : OpenPartialHomeomorph (CappedInterior U) Euc5) (rp rq : ℝ),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ T.δ_wall = S.δ_wall ∧
      T.F_self = S.F_self ∧ T.critIdx = S.critIdx ∧
      IsCompact K ∧ K ⊆ Vₚ ∪ Vq ∧ (∀ x ∉ K, T.X_self.toFun x = S.X_self.toFun x) ∧
      0 < rp ∧ 0 < rq ∧
      a < T.F_self p.1-rp^2 ∧ T.F_self p.1+rp^2 < T.F_self q.1-rq^2 ∧
      T.F_self q.1+rq^2 < b ∧
      φp ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      φq ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      φp.symm 0 = p ∧ φq.symm 0 = q ∧
      Metric.closedBall (0:Euc5) rp ⊆ φp.target ∧
      Metric.closedBall (0:Euc5) rq ⊆ φq.target ∧
      φp.symm '' Metric.closedBall (0:Euc5) rp ⊆ Vₚ ∩ w2WallFree T ∧
      φq.symm '' Metric.closedBall (0:Euc5) rq ⊆ Vq ∩ w2WallFree T ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rp, T.F_self (φp.symm y).1 =
        T.F_self p.1 + morseQuad (T.critIdx p).1 5 y) ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rq, T.F_self (φq.symm y).1 =
        T.F_self q.1 + morseQuad (T.critIdx q).1 5 y) ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rp, chartVec φp T.X_self.toFun y = morseGrad2 (T.critIdx p).1 y) ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rq, chartVec φq T.X_self.toFun y = morseGrad2 (T.critIdx q).1 y)
```

### BKKPR20_Step1_W2PrimarySlabConnector5D.lean

```lean
theorem w2_wall_scalar_stay_lt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
    (ha : g a < L) : ∀ t ∈ Set.Icc a b, g t < L

theorem w2_wall_scalar_stay_gt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t)
    (ha : L < g a) : ∀ t ∈ Set.Icc a b, L < g t

theorem w2_wall_scalar_backward_lt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t)
    (hb : g b < L) : ∀ t ∈ Set.Icc a b, g t < L

theorem w2_wall_scalar_backward_gt {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Ioo a b, |g t - L| ≤ η → ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt g d t)
    (hb : L < g b) : ∀ t ∈ Set.Icc a b, L < g t

theorem w2_wall_scalar_left_avoids_band {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hsign : (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t) ∨
      (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t))
    (ha : g a < L-η) (hb : g b < L-η) : ∀ t ∈ Set.Icc a b, g t < L-η

theorem w2_wall_scalar_right_avoids_band {g : ℝ → ℝ} {a b L η : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (hg : ContinuousOn g (Set.Icc a b))
    (hsign : (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t) ∨
      (∀ t ∈ Set.Ioo a b, |g t-L| ≤ η → ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t))
    (ha : L+η < g a) (hb : L+η < g b) : ∀ t ∈ Set.Icc a b, L+η < g t

theorem w2_radius_segment_wall_sign
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {a b : ℝ} {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (j : ℕ) :
    let g : ℝ → ℝ := fun t => S.r_sm (γ t).1
    (Even j → ∀ t ∈ Set.Ioo a b, |g t-S.slabCut j| ≤ S.δ_wall j →
        ∃ d : ℝ, 0 < d ∧ HasDerivAt g d t) ∧
    (Odd j → ∀ t ∈ Set.Ioo a b, |g t-S.slabCut j| ≤ S.δ_wall j →
        ∃ d : ℝ, d < 0 ∧ HasDerivAt g d t)

theorem w2_odd_primary_forward_trap
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Odd n) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (ha : γ a ∈ slabO1 S.r_sm S.slabCut n) :
    ∀ t ∈ Set.Icc a b, γ t ∈ slabO1 S.r_sm S.slabCut n

theorem w2_even_primary_backward_trap
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Even n) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (hb : γ b ∈ slabO1 S.r_sm S.slabCut n) :
    ∀ t ∈ Set.Icc a b, γ t ∈ slabO1 S.r_sm S.slabCut n

theorem w2_odd_primary_of_backward_limit
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Odd n) {p : CappedInterior U} (hp : p ∈ slabO1 S.r_sm S.slabCut n)
    (γ : ℝ → CappedInterior U) (T : ℝ)
    (hγ : ∀ a ≤ T, IsPosCollinearCurve Y γ a T)
    (hlim : Tendsto γ atBot (𝓝 p)) : γ T ∈ slabO1 S.r_sm S.slabCut n

theorem w2_even_primary_of_forward_limit
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {n : ℕ} (hn : Even n) {q : CappedInterior U} (hq : q ∈ slabO1 S.r_sm S.slabCut n)
    (γ : ℝ → CappedInterior U) (T : ℝ)
    (hγ : ∀ b ≥ T, IsPosCollinearCurve Y γ T b)
    (hlim : Tendsto γ atTop (𝓝 q)) : γ T ∈ slabO1 S.r_sm S.slabCut n

theorem w2_primary_same_side
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {m : ℕ} {p q : CappedInterior U}
    (hp : p ∈ slabO1 S.r_sm S.slabCut m) (hq : q ∈ slabO1 S.r_sm S.slabCut m)
    (j : ℕ) : (S.r_sm p.1 < S.slabCut j ∧ S.r_sm q.1 < S.slabCut j) ∨
      (S.slabCut j < S.r_sm p.1 ∧ S.slabCut j < S.r_sm q.1)

theorem w2_same_primary_segment_avoids_walls
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (ha : γ a ∈ slabO1 S.r_sm S.slabCut m) (hb : γ b ∈ slabO1 S.r_sm S.slabCut m)
    (haW : ∀ j, S.δ_wall j < |S.r_sm (γ a).1-S.slabCut j|)
    (hbW : ∀ j, S.δ_wall j < |S.r_sm (γ b).1-S.slabCut j|) :
    ∀ t ∈ Set.Icc a b, ∀ j, S.δ_wall j < |S.r_sm (γ t).1-S.slabCut j|

theorem w2_same_primary_segment_exists_wall_free_open
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Y : SmoothVectorField 5 (CappedInterior U))
    (hY : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y)
    {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → CappedInterior U} (hγ : IsPosCollinearCurve Y γ a b)
    (ha : γ a ∈ slabO1 S.r_sm S.slabCut m) (hb : γ b ∈ slabO1 S.r_sm S.slabCut m)
    (haW : ∀ j, S.δ_wall j < |S.r_sm (γ a).1-S.slabCut j|)
    (hbW : ∀ j, S.δ_wall j < |S.r_sm (γ b).1-S.slabCut j|) :
    ∃ V : Set (CappedInterior U), IsOpen V ∧ V ⊆ slabO1 S.r_sm S.slabCut m ∧
      (∀ t ∈ Set.Icc a b, γ t ∈ V) ∧
      ∀ x ∈ V, ∀ j, S.δ_wall j < |S.r_sm x.1-S.slabCut j|
```

### BKKPR20_Step1_W2RadialLocality5D.lean

```lean
theorem w2_radial_lower_bound (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (x : CappedCylinder U) : -(1/8:ℝ) < S.r_sm x

theorem w2_grounded_window_radius_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (hR : R ≤ 1) {x y : CappedCylinder U}
    (hx : x ∈ slabWindow S n R) (hy : y ∈ slabWindow S n R) :
    |S.r_sm x-S.r_sm y| < 4

theorem w2_slabO5_radius_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (m : ℕ) {p x : CappedInterior U}
    (hp : p ∈ slabO1 S.r_sm S.slabCut m)
    (hx : x ∈ slabO5 S.r_sm S.slabCut m) :
    |S.r_sm x.1-S.r_sm p.1| ≤ 6

theorem w2_radial_twelve_le_cut
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {m : ℕ} {p : CappedInterior U} (hp : p ∈ slabO1 S.r_sm S.slabCut m)
    {x : CappedInterior U} (hx : |S.r_sm x.1-S.r_sm p.1| ≤ 12) :
    S.r_sm x.1 ≤ S.slabCut (m+16)

theorem w2_grounded_window_of_primary
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2DescendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    {p : CappedInterior U} {m : ℕ} (hp : p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ R : ℕ, R ≤ 1 ∧ Even (m+R) ∧ p.1 ∈ slabWindow S m R ∧
      ∀ x ∈ slabWindow S m R,
        (connectedComponentIn (slabWindow S m R) x ∩ Set.range (cappedBottom U)).Nonempty
```

### BKKPR20_Step1_W2ReverseWallSafeCancelAssembly5D.lean

```lean
theorem w2_wallTrapped_of_reverse_wallSafe_cancellation_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (W K K_field : Set (CappedInterior U)) (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hKfield : IsCompact K_field)
    (hKfieldK : K_field ⊆ K)
    (hKfield_wall : ∀ w ∈ K_field, ∀ k : ℕ,
      S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_out : ∀ x ∉ K, g x = 5 - S.F_self x.1)
    (hY_out : ∀ x ∉ K_field, Y.toFun x = S.X_self.neg.toFun x)
    (hW_nc : ∀ x ∈ W, ¬ IsCriticalPt 5 g x)
    (hg_morse : IsMorse 5 g)
    (hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (T.F_self ∘ Subtype.val) = (fun x => 5 - g x) ∧ T.X_self = Y.neg ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x ∉ K_field, T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ x ∉ W) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
        T.F_self x.1 = S.F_self x.1 ∧
        ∃ V : Set (CappedInterior U), IsOpen V ∧ x ∈ V ∧
          ∀ z ∈ V, T.F_self z.1 = S.F_self z.1 ∧ T.X_self.toFun z = S.X_self.toFun z)
```

### BKKPR20_Step1_W2SlabColor5D.lean

```lean
theorem w2_extend_clopen_across_compact_pieces
    {A : Set X} (hA : IsCompact A)
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Disjoint on K))
    (C : Set A) (hC : IsClopen C) (I : Set ι)
    (hcompat : ∀ i (x : A), x.1 ∈ K i → (x ∈ C ↔ i ∈ I)) :
    let B := A ∪ ⋃ i, K i
    ∃ D : Set B, IsClopen D ∧
      (∀ (x : B) (hx : x.1 ∈ A), x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C) ∧
      ∀ i (x : B), x.1 ∈ K i → (x ∈ D ↔ i ∈ I)

theorem w2_extend_clopen_of_retraction
    {A B : Set X} (π : B → A) (hπ : Continuous π)
    (hfix : ∀ x : B, x.1 ∈ A → (π x).1 = x.1)
    (C : Set A) (hC : IsClopen C) :
    ∃ D : Set B, IsClopen D ∧
      ∀ (x : B) (hx : x.1 ∈ A), x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C

theorem w2_attaching_colors_constant_of_index_ge_two
    {A : Set X} (e : unitDisk k → X) (he : Continuous e)
    (hattach : ∀ u : unitDisk k, e u ∈ A ↔ ‖u.1‖ = 1)
    (hk : 2 ≤ k) (C : Set A) (hC : IsClopen C)
    (u v : unitDisk k) (hu : e u ∈ A) (hv : e v ∈ A) :
    ((⟨e u,hu⟩ : A) ∈ C ↔ (⟨e v,hv⟩ : A) ∈ C)

theorem w2_extend_clopen_of_compatible_core_colors
    {A : Set X} (hA : IsCompact A)
    (e : ι → unitDisk k → X) (he : ∀ i, Continuous (e i))
    (hdisj : Pairwise (Disjoint on fun i => Set.range (e i)))
    (C : Set A) (hC : IsClopen C)
    (hsame : ∀ i (u v : unitDisk k) (hu : e i u ∈ A) (hv : e i v ∈ A),
      ((⟨e i u,hu⟩ : A) ∈ C ↔ (⟨e i v,hv⟩ : A) ∈ C)) :
    let B := A ∪ ⋃ i, Set.range (e i)
    ∃ D : Set B, IsClopen D ∧ ∀ (x : B) (hx : x.1 ∈ A),
      x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C

theorem w2_extend_clopen_or_merging_one_core
    {A : Set X} (hA : IsCompact A)
    (e : ι → unitDisk k → X) (he : ∀ i, Continuous (e i))
    (hdisj : Pairwise (Disjoint on fun i => Set.range (e i)))
    (hattach : ∀ i (u : unitDisk k), e i u ∈ A ↔ ‖u.1‖ = 1)
    (C : Set A) (hC : IsClopen C) :
    (let B := A ∪ ⋃ i, Set.range (e i)
     ∃ D : Set B, IsClopen D ∧ ∀ (x : B) (hx : x.1 ∈ A),
       x ∈ D ↔ (⟨x.1,hx⟩ : A) ∈ C) ∨
    (k = 1 ∧ ∃ (i : ι) (u v : unitDisk k) (hu : e i u ∈ A) (hv : e i v ∈ A),
       (⟨e i u,hu⟩ : A) ∈ C ∧ (⟨e i v,hv⟩ : A) ∉ C ∧ ‖u.1‖ = 1 ∧ ‖v.1‖ = 1)
```

### BKKPR20_Step1_W2SlabColorEnds5D.lean

```lean
theorem exists_w2_top_clamp_for_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (n R : ℕ) (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R) :
    ∃ (b : ℝ), (43/8:ℝ) < b ∧ b < 11/2 ∧ p.1 ∈ w2SlabSublevel S n R b ∧
      ∃ π : slabWindow S n R → w2SlabSublevel S n R b,
        Continuous π ∧ (π ⟨p.1,hp⟩).1 = p.1 ∧
        (∀ x : P, ∀ hx : cappedBottom U x ∈ slabWindow S n R,
          (π ⟨cappedBottom U x,hx⟩).1 = cappedBottom U x)

theorem w2_no_ungrounded_clopen_at_top_clamp
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ}
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    {b : ℝ} (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hp_b : p.1 ∈ w2SlabSublevel S n R b)
    (π : slabWindow S n R → w2SlabSublevel S n R b)
    (hπ : Continuous π) (hp_fix : (π ⟨p.1,hp⟩).1 = p.1)
    (hbot_fix : ∀ x : P, ∀ hx : cappedBottom U x ∈ slabWindow S n R,
      (π ⟨cappedBottom U x,hx⟩).1 = cappedBottom U x)
    (E : Set (w2SlabSublevel S n R b)) (hE : IsClopen E)
    (hbot : ∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R b,
      (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R b) ∉ E) :
    (⟨p.1,hp_b⟩ : w2SlabSublevel S n R b) ∉ E

theorem exists_w2_marked_minimum_color
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a : ℝ), -(1/2:ℝ) < a ∧ S.F_self p.1 < a ∧ a < 3/4 ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q.1 ∈ slabWindow S n R → S.F_self q.1 ≠ a) ∧
      ∃ (C : Set (w2SlabSublevel S n R a))
        (hp_a : p.1 ∈ w2SlabSublevel S n R a),
        IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
        (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C)

theorem exists_w2_merging_core_of_min_in_grounded_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
       (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a b : ℝ) (C : Set (w2SlabSublevel S n R a))
      (hp_a : p.1 ∈ w2SlabSublevel S n R a),
      IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCore5D S n R a b C
```

### BKKPR20_Step1_W2SlabColorExclusive5D.lean

```lean
theorem W2OnlyMinInColor.of_no_new
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b : ℝ}
    {p : CappedInterior U} {C : Set (w2SlabSublevel S n R a)}
    {E : Set (w2SlabSublevel S n R b)}
    (H : W2OnlyMinInColor S n R a p C) (hCE : W2ColorExtends C E)
    (hno : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
      (S.critIdx q).1 = 0 → q.1 ∈ w2SlabSublevel S n R b → S.F_self q.1 ≤ a) :
    W2OnlyMinInColor S n R b p E

theorem W2MergingCoreExclusive5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a a' b : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)} {C' : Set (w2SlabSublevel S n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2MergingCoreExclusive5D S n R a' b minPt C') :
    W2MergingCoreExclusive5D S n R a b minPt C

theorem W2MergingCoreExclusive5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b b' : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)}
    (hbb' : b ≤ b') (H : W2MergingCoreExclusive5D S n R a b minPt C) :
    W2MergingCoreExclusive5D S n R a b' minPt C

theorem w2_extend_regular_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ q : CappedInterior U, q.1 ∈ slabWindow S n R →
      a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    ∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b p E

theorem w2_extend_zeroLevel_color_only_min
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo (-(1/4:ℝ)) (1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) q → q.1 ∈ slabWindow S n R →
      a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → S.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ S.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    ∃ F : Set (w2SlabSublevel S n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2OnlyMinInColor S n R b p F

theorem w2_extend_color_only_min_or_merging_singleLevel
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
      q.1 ∈ slabWindow S n R → a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → S.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ S.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    (∃ F : Set (w2SlabSublevel S n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2OnlyMinInColor S n R b p F) ∨ W2MergingCoreExclusive5D S n R a b p C

theorem w2_sweep_only_min_or_merging_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ b)
    (minPt : CappedInterior U) (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C)
    (hOnly : W2OnlyMinInColor S n R a minPt C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b minPt E) ∨
      W2MergingCoreExclusive5D S n R a b minPt C

theorem exists_w2_marked_minimum_exclusive_color
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a : ℝ), -(1/2:ℝ) < a ∧ S.F_self p.1 < a ∧ a < 3/4 ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q.1 ∈ slabWindow S n R → S.F_self q.1 ≠ a) ∧
      ∃ (C : Set (w2SlabSublevel S n R a))
        (hp_a : p.1 ∈ w2SlabSublevel S n R a),
        IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
        W2OnlyMinInColor S n R a p C ∧
        (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C)

theorem exists_w2_exclusive_merging_core_of_min_in_grounded_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
       (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a b : ℝ) (C : Set (w2SlabSublevel S n R a))
      (hp_a : p.1 ∈ w2SlabSublevel S n R a),
      IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
      W2OnlyMinInColor S n R a p C ∧
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCoreExclusive5D S n R a b p C
```

### BKKPR20_Step1_W2SlabColorGap5D.lean

```lean
theorem w2_color_lower_bound_of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b c : ℝ}
    {C : Set (w2SlabSublevel S n R a)} {E : Set (w2SlabSublevel S n R b)}
    (hca : c ≤ a) (hCE : W2ColorExtends C E)
    (hC : ∀ x : w2SlabSublevel S n R a, x ∈ C → c ≤ S.F_self x.1) :
    ∀ x : w2SlabSublevel S n R b, x ∈ E → c ≤ S.F_self x.1

theorem W2MergingCoreExclusiveGap5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a a' b : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)} {C' : Set (w2SlabSublevel S n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2MergingCoreExclusiveGap5D S n R a' b minPt C') :
    W2MergingCoreExclusiveGap5D S n R a b minPt C

theorem W2MergingCoreExclusiveGap5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b b' : ℝ}
    {minPt : CappedInterior U}
    {C : Set (w2SlabSublevel S n R a)}
    (hbb' : b ≤ b') (H : W2MergingCoreExclusiveGap5D S n R a b minPt C) :
    W2MergingCoreExclusiveGap5D S n R a b' minPt C

theorem w2_extend_color_only_min_or_merging_singleLevel_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
      q.1 ∈ slabWindow S n R → a ≤ S.F_self q.1 → S.F_self q.1 ≤ b → S.F_self q.1 = v)
    (hne : ∃ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧
      q.1 ∈ slabWindow S n R ∧ S.F_self q.1 = v)
    (p : CappedInterior U) (C : Set (w2SlabSublevel S n R a))
    (hC : IsClopen C) (hOnly : W2OnlyMinInColor S n R a p C) :
    (∃ F : Set (w2SlabSublevel S n R b), IsClopen F ∧ W2ColorExtends C F ∧
      W2OnlyMinInColor S n R b p F) ∨ W2MergingCoreExclusiveGap5D S n R a b p C

theorem w2_sweep_only_min_or_merging_core_gap
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ b)
    (minPt : CappedInterior U) (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C)
    (hOnly : W2OnlyMinInColor S n R a minPt C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E ∧
      W2OnlyMinInColor S n R b minPt E) ∨
      W2MergingCoreExclusiveGap5D S n R a b minPt C

theorem exists_w2_marked_minimum_exclusive_color_bound
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a : ℝ), -(1/2:ℝ) < a ∧ S.F_self p.1 < a ∧ a < 3/4 ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q.1 ∈ slabWindow S n R → S.F_self q.1 ≠ a) ∧
      ∃ (C : Set (w2SlabSublevel S n R a))
        (hp_a : p.1 ∈ w2SlabSublevel S n R a),
        IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
        W2OnlyMinInColor S n R a p C ∧
        (∀ x : w2SlabSublevel S n R a, x ∈ C → S.F_self p.1 ≤ S.F_self x.1) ∧
        (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C)

theorem exists_w2_exclusive_merging_core_gap_of_min_in_grounded_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
       (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedBottom U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 0) :
    ∃ (a b : ℝ) (C : Set (w2SlabSublevel S n R a))
      (hp_a : p.1 ∈ w2SlabSublevel S n R a),
      IsClopen C ∧ (⟨p.1,hp_a⟩ : w2SlabSublevel S n R a) ∈ C ∧
      W2OnlyMinInColor S n R a p C ∧
      (∀ x : w2SlabSublevel S n R a, x ∈ C → S.F_self p.1 ≤ S.F_self x.1) ∧
      (∀ x : P, ∀ hx : cappedBottom U x ∈ w2SlabSublevel S n R a,
          (⟨cappedBottom U x,hx⟩ : w2SlabSublevel S n R a) ∉ C) ∧
      W2MergingCoreExclusiveGap5D S n R a b p C
```

### BKKPR20_Step1_W2SlabColorSweep5D.lean

```lean
theorem W2ColorExtends.trans {C : Set A} {E : Set B} {F : Set D}
    (hAB : A ⊆ B) (hCE : W2ColorExtends C E) (hEF : W2ColorExtends E F) :
    W2ColorExtends C F

theorem w2SlabSublevel_mono (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) {a b : ℝ} (hab : a ≤ b) :
    w2SlabSublevel S n R a ⊆ w2SlabSublevel S n R b

theorem isCompact_w2SlabSublevel (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (n R : ℕ) (a : ℝ) : IsCompact (w2SlabSublevel S n R a)

theorem W2MergingCore5D.of_extension
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a a' b : ℝ}
    {C : Set (w2SlabSublevel S n R a)} {C' : Set (w2SlabSublevel S n R a')}
    (haa' : a ≤ a') (hCC' : W2ColorExtends C C')
    (H : W2MergingCore5D S n R a' b C') :
    W2MergingCore5D S n R a b C

theorem W2MergingCore5D.mono_upper
    {S : WallTrappedSelfIndexedStructure hU D eU δ} {n R : ℕ} {a b b' : ℝ}
    {C : Set (w2SlabSublevel S n R a)}
    (hbb' : b ≤ b') (H : W2MergingCore5D S n R a b C) :
    W2MergingCore5D S n R a b' C

theorem w2_extend_slab_color_of_regular_band
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg : ∀ p : CappedInterior U, p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    ∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E

theorem w2_extend_slab_color_or_merging_singleLevel
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    (k : Fin 6) {a v b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1:ℝ)-1/4) ((k.1:ℝ)+1/4))
    (ha : -(1/2:ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11/2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v)
    (hne : ∃ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
      p.1 ∈ slabWindow S n R ∧ S.F_self p.1 = v)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2MergingCore5D S n R a b C

theorem mem_w2SlabCriticalValues_iff
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (n R : ℕ) (a b v : ℝ) :
    v ∈ w2SlabCriticalValues S n R a b ↔
      ∃ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        p.1 ∈ slabWindow S n R ∧ a < S.F_self p.1 ∧ S.F_self p.1 < b ∧ S.F_self p.1 = v

theorem w2_sweep_slab_colors_or_merging_core
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ} (heven : Even (n+R))
    {a b : ℝ} (ha : -(1/2:ℝ) < a) (hab : a ≤ b) (hb : b < 11/2)
    (hreg_a : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ a)
    (hreg_b : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      p.1 ∈ slabWindow S n R → S.F_self p.1 ≠ b)
    (C : Set (w2SlabSublevel S n R a)) (hC : IsClopen C) :
    (∃ E : Set (w2SlabSublevel S n R b), IsClopen E ∧ W2ColorExtends C E) ∨
      W2MergingCore5D S n R a b C
```

### BKKPR20_Step1_W2SlabCoreAttachment5D.lean

```lean
theorem exists_w2_singleLevel_core_attachment
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n + R))
    (k : Fin 6) {v a b : ℝ}
    (hv_band : v ∈ Set.Ioo ((k.1 : ℝ) - 1 / 4) ((k.1 : ℝ) + 1 / 4))
    (ha : -(1 / 2 : ℝ) < a) (hav : a < v) (hvb : v < b) (hb : b < 11 / 2)
    (hsingle : ∀ p : CappedInterior U,
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → p.1 ∈ slabWindow S n R →
      a ≤ S.F_self p.1 → S.F_self p.1 ≤ b → S.F_self p.1 = v) :
    let Crit : Set (CappedInterior U) :=
      {p | IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p.1 ∈ slabWindow S n R ∧
        a ≤ S.F_self p.1 ∧ S.F_self p.1 ≤ b}
    let X_hi : Set (CappedCylinder U) := {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ b}
    Crit.Nonempty →
    ∃ (N : ℕ) (ε : ℝ) (e : Fin N → DiffTop.unitDisk k.1 × DiffTop.unitDisk (5 - k.1) → CappedInterior U),
      0 < ε ∧ a < v - ε ∧ v + ε < b ∧
      (∀ i, Topology.IsEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ i p, (e i p).1 ∈ slabWindow S n R) ∧
      (Set.range (fun i => e i (⟨0, Metric.mem_closedBall_self zero_le_one⟩,
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)) = Crit) ∧
      (∀ i (u : DiffTop.unitDisk k.1),
        S.F_self (e i (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).1 = v - ε * ‖u.1‖ ^ 2) ∧
      let B : Set (CappedCylinder U) :=
        {w | w ∈ slabWindow S n R ∧ S.F_self w ≤ v - ε} ∪
          ⋃ i, Set.range (fun u : DiffTop.unitDisk k.1 =>
            (e i (u, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).1)
      B ⊆ X_hi ∧ ∃ π : X_hi → B, Continuous π ∧
        ∀ x : X_hi, x.1 ∈ B → (π x).1 = x.1
```

### BKKPR20_Step1_W2SmoothJoiningCurves5D.lean

```lean
theorem w2_exists_smooth_curve_of_path_5d
    {M : Type} [MetricSpace M] [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M}
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc 5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), γ t ∈ U

theorem w2_not_critical_below_zero
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (q : CappedInterior U) (hq : S.F_self q.1 < -(1 / 4 : ℝ)) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q

theorem w2_not_critical_above_five
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (q : CappedInterior U) (hq : 21 / 4 < S.F_self q.1) :
    ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q

theorem exists_w2_smooth_bottom_joining_family
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    let I := {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
    ∃ α : I → ℝ → CappedInterior U,
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (α i) (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ))) ∧
      (∀ i, α i 0 = i.1) ∧
      (∀ i, S.F_self (α i 1).1 < -(1 / 4 : ℝ) ∧
        ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (α i 1)) ∧
      (∀ i t, t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ) →
        |S.r_sm (α i t).1 - S.r_sm i.1.1| < 1 / 2) ∧
      LocallyFinite (fun i => (fun t => (α i t).1) '' Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ))

theorem exists_w2_smooth_top_joining_family
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (hδ : ∀ x : HalfLine, δ x ≤ 1 / 8) :
    let I := {w : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
    ∃ α : I → ℝ → CappedInterior U,
      (∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (α i) (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ))) ∧
      (∀ i, α i 0 = i.1) ∧
      (∀ i, 21 / 4 < S.F_self (α i 1).1 ∧
        ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) (α i 1)) ∧
      (∀ i t, t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ) →
        |S.r_sm (α i t).1 - S.r_sm i.1.1| < 1 / 2) ∧
      LocallyFinite (fun i => (fun t => (α i t).1) '' Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ))
```

### BKKPR20_Step1_W2UpperGrounded5D.lean

```lean
theorem exists_w2_bottom_clamp_for_reverse_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (n R : ℕ) (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (b : ℝ), (43/8:ℝ) < b ∧ b < 11/2 ∧ p.1 ∈ w2DirectedSlabSublevel S A n R b ∧
      ∃ π : slabWindow S n R → w2DirectedSlabSublevel S A n R b,
        Continuous π ∧ (π ⟨p.1,hp⟩).1 = p.1 ∧
        (∀ u : U, ∀ hu : cappedTop U u ∈ slabWindow S n R,
          (π ⟨cappedTop U u,hu⟩).1 = cappedTop U u)

theorem w2_no_ungrounded_clopen_at_reverse_clamp
    (S : WallTrappedSelfIndexedStructure hU D eU δ) {n R : ℕ}
    (hground : ∀ w ∈ slabWindow S n R,
      (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedTop U)).Nonempty)
    {b : ℝ} (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hp_b : p.1 ∈ w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b)
    (π : slabWindow S n R → w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b)
    (hπ : Continuous π) (hp_fix : (π ⟨p.1,hp⟩).1 = p.1)
    (htop_fix : ∀ u : U, ∀ hu : cappedTop U u ∈ slabWindow S n R,
      (π ⟨cappedTop U u,hu⟩).1 = cappedTop U u)
    (E : Set (w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b)) (hE : IsClopen E)
    (htop : ∀ u : U, ∀ hu : cappedTop U u ∈ w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b,
      (⟨cappedTop U u,hu⟩ : w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b) ∉ E) :
    (⟨p.1,hp_b⟩ : w2DirectedSlabSublevel S (W2DirectedMorseData5D.reverse S) n R b) ∉ E

theorem w2_grounded_single_ascending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (n : ℕ) (hodd : Odd n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 0) :
    (connectedComponentIn (slabWindow S n 0) w ∩ Set.range (cappedTop U)).Nonempty

theorem w2_top_homotopy_radius_small
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (w : CappedCylinder U) (t : unitInterval) :
    |S.r_sm ((singleEndProperHCobordismOfCapped hU D eU).H₁ (w,t)) - S.r_sm w| < 3/8

theorem w2_grounded_expanded_descending
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (n : ℕ) (hn : Even n) (w : CappedCylinder U) (hw : w ∈ slabWindow S n 1) :
    (connectedComponentIn (slabWindow S n 1) w ∩ Set.range (cappedTop U)).Nonempty

theorem w2_exists_grounded_reverse_window
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (H : W2AscendingGround5D S)
    (hδ : ∀ t : HalfLine, δ t ≤ 1/8) (w : CappedCylinder U) :
    ∃ n R : ℕ, R ≤ 1 ∧ Odd (n+R) ∧ w ∈ slabWindow S n R ∧
      ∀ x ∈ slabWindow S n R,
        (connectedComponentIn (slabWindow S n R) x ∩ Set.range (cappedTop U)).Nonempty

theorem exists_w2_exclusive_merging_core_gap_of_max_in_grounded_slab
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    {n R : ℕ} (hodd : Odd (n+R))
    (hground : ∀ w ∈ slabWindow S n R,
       (connectedComponentIn (slabWindow S n R) w ∩ Set.range (cappedTop U)).Nonempty)
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 5) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (a b : ℝ) (C : Set (w2DirectedSlabSublevel S A n R a))
      (hp_a : p.1 ∈ w2DirectedSlabSublevel S A n R a),
      IsClopen C ∧ (⟨p.1,hp_a⟩ : w2DirectedSlabSublevel S A n R a) ∈ C ∧
      W2DirectedOnlyMinInColor S A n R a p C ∧
      (∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → A.F_self p.1 ≤ A.F_self x.1) ∧
      (∀ x : CappedCylinder U, ∀ hx : x ∈ w2DirectedSlabSublevel S A n R a,
        x ∉ CappedInterior U → (⟨x,hx⟩ : w2DirectedSlabSublevel S A n R a) ∉ C) ∧
      W2DirectedMergingCoreExclusiveGap5D S A n R a b p C

theorem exists_w2_exclusive_merging_core_gap_for_any_max
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C_col : CappedBoundaryCollarData5D S)
    (H : W2AscendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hcrit : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hidx : (S.critIdx p).1 = 5) :
    let A := W2DirectedMorseData5D.reverse S
    ∃ (n R : ℕ) (a b : ℝ) (C : Set (w2DirectedSlabSublevel S A n R a))
      (hp_a : p.1 ∈ w2DirectedSlabSublevel S A n R a),
      R ≤ 1 ∧ Odd (n+R) ∧ IsClopen C ∧ (⟨p.1,hp_a⟩ : w2DirectedSlabSublevel S A n R a) ∈ C ∧
      W2DirectedOnlyMinInColor S A n R a p C ∧
      (∀ x : w2DirectedSlabSublevel S A n R a, x ∈ C → A.F_self p.1 ≤ A.F_self x.1) ∧
      (∀ x : CappedCylinder U, ∀ hx : x ∈ w2DirectedSlabSublevel S A n R a,
        x ∉ CappedInterior U → (⟨x,hx⟩ : w2DirectedSlabSublevel S A n R a) ∉ C) ∧
      W2DirectedMergingCoreExclusiveGap5D S A n R a b p C
```

### BKKPR20_Step1_W2V2AfterExtremalClosure5D.lean

```lean
theorem bkkpr20Step1BObligation5D_v2_of_w2TradesAndLevels
    (hTrade : W2OneFourPlanHyp5D)
    (hLevel : W2SameLevelPlanHyp5D) : BKKPR20Step1BObligation5D_v2
```

### BKKPR20_Step1_W2WallSafeCancelAssembly5D.lean

```lean
theorem w2_wallTrapped_of_wallSafe_cancellation_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (W K K_field : Set (CappedInterior U)) (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hKfield : IsCompact K_field)
    (hKfieldK : K_field ⊆ K)
    (hKfield_wall : ∀ w ∈ K_field, ∀ k : ℕ,
      S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_out : ∀ x ∉ K, g x = S.F_self x.1)
    (hY_out : ∀ x ∉ K_field, Y.toFun x = S.X_self.toFun x)
    (hW_nc : ∀ x ∈ W, ¬ IsCriticalPt 5 g x)
    (hg_morse : IsMorse 5 g)
    (hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (T.F_self ∘ Subtype.val) = g ∧ T.X_self = Y ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x ∉ K_field, T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ x ∉ W) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
        T.F_self x.1 = S.F_self x.1 ∧
        ∃ V : Set (CappedInterior U), IsOpen V ∧ x ∈ V ∧
          ∀ z ∈ V, T.F_self z.1 = S.F_self z.1 ∧ T.X_self.toFun z = S.X_self.toFun z)
```

### BKKPR20_Step1_W2WallSafeCancelChart5D.lean

```lean
theorem w2_exists_mobius_cancel_chart_of_fourBand_safe_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ : Set M} (hW₀_open : IsOpen W₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (V : Set M) (hV : IsOpen V)
    (hφp_V : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ V)
    (hφq_V : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ V)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (D : FourBandStraightenData F X X_cut₀ W₀ Φ₀ k q r_p r_q s_p s_q T₀ φ_p φ_q) :
    ∃ (ψ_ch : OpenPartialHomeomorph M Euc5) (R_ch δ_x : ℝ),
      0 < R_ch ∧ 0 < δ_x ∧ δ_x < 1 / 4 ∧
      ψ_ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      ψ_ch.target = {y : Euc5 | ‖dropCoord k y‖ < R_ch ∧ |y k| < 1 + δ_x} ∧
      ψ_ch.source ⊆ W₀ ∩ V ∧
      ψ_ch.symm (EuclideanSpace.single k (-1 : ℝ)) = p ∧
      ψ_ch.symm (EuclideanSpace.single k (1 : ℝ)) = q ∧
      (∀ y ∈ ψ_ch.target, y k < -Real.tanh ((D.T_base + D.t_in) / 2) →
        ψ_ch.symm y = φ_p.symm (insertCoord k (expScale4 k ((D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSP s_p (D.T_base + D.t_in) (y k)))) ∧
      (∀ y ∈ ψ_ch.target, Real.tanh ((D.T_base + D.t_in) / 2) < y k →
        ψ_ch.symm y = D.φ_q'.symm (insertCoord k (expScale4 k (-(D.T_base + D.t_in) / 2) (dropCoord k y), mobiusSQ (s_q / 5) (D.T_base + D.t_in) (y k)))) ∧
      (∀ y ∈ ψ_ch.target, chartVec ψ_ch D.X_str.toFun y = modelMorseVF k y)
```

### BKKPR20_Step1_W2WallSafeCancelRotated5D.lean

```lean
theorem w2_exists_local_milnor_cancellation_rotated_preserving_field_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ K_cut₀ : Set M} (hW₀_open : IsOpen W₀) (hKcut₀_cpt : IsCompact K_cut₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    (hFa_p : a < F p - r_p ^ 2)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hFq_b : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    {v_p v_q : Euc5} (hvp_norm : ‖v_p‖ = 1) (hvq_norm : ‖v_q‖ = 1)
    (hvp_block : ∀ i : Fin 5, i.1 < k.1 → v_p i = 0)
    (hvq_block : ∀ i : Fin 5, k.1 < i.1 → v_q i = 0)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (s_p • v_p)) = φ_q.symm (s_q • v_q))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (s_p • v_p))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm ((orthoAlignRay5 k v_p).symm (insertCoord k (w, s_p)))) =
          φ_q.symm ((orthoAlignRay5 k v_q).symm (insertCoord k (P w, s_q)))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, i.1 < k.1 → y i = 0) → y ≠ (3 * r_p / 4) • v_p →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, i.1 < k.1 + 1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      (∀ i : Fin 5, k.1 < i.1 → y i = 0) → y ≠ (3 * r_q / 4) • v_q →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a)
    (V : Set M) (hV : IsOpen V)
    (hφp_V : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ V)
    (hφq_V : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (s_p • v_p)) ∈ V) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a < F x ∧ F x < b} ∧
      (∀ x ∉ K_supp, F_new x = F x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F x) ∧
      (∀ x : M, 0 ≤ X.lieDeriv F x → 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, (∀ z : M, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z) →
        (0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) ∧
      (∃ K_field : Set M, IsCompact K_field ∧ K_field ⊆ V ∧ K_field ⊆ K_supp ∧
        (∀ x ∉ K_field, X_new.toFun x = X.toFun x))
```

### BKKPR20_Step1_W2WallSafeCancelSetup5D.lean

```lean
lemma w2_build_cancelLocalSetup_safe_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (I : CancelLocalInput5D M) (V : Set M) (hV : IsOpen V)
    (hφp_V : I.φ_p.symm '' Metric.closedBall (0 : Euc5) I.r_p ⊆ V)
    (hφq_V : I.φ_q.symm '' Metric.closedBall (0 : Euc5) I.r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) I.T₀, I.Φ₀ t (I.φ_p.symm (insertCoord I.k (0, I.s_p))) ∈ V) :
    ∃ S : CancelLocalSetup5D I, S.ψ_ch.source ⊆ V
```

### BKKPR20_Step1_W2WallSafeCancellation5D.lean

```lean
theorem w2_exists_local_milnor_cancellation_preserving_field_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X X_cut₀ : SmoothVectorField 5 M}
    {W₀ K_cut₀ : Set M} (hW₀_open : IsOpen W₀) (hKcut₀_cpt : IsCompact K_cut₀)
    (hXcut₀_eq : ∀ x ∈ W₀, X_cut₀.toFun x = X.toFun x)
    (hXcut₀_van : ∀ x ∉ K_cut₀, X_cut₀.toFun x = 0)
    {Φ₀ : ℝ → M → M}
    (hΦ₀0 : ∀ x, Φ₀ 0 x = x)
    (hΦ₀_add : ∀ s t x, Φ₀ s (Φ₀ t x) = Φ₀ (s + t) x)
    (hΦ₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ₀))
    (hΦ₀_curve : ∀ x, X_cut₀.IsIntegralCurve (fun t => Φ₀ t x) Set.univ)
    {k : Fin 5} {p q : M} {a b r_p r_q s_p s_q T₀ : ℝ}
    (hrp : 0 < r_p) (hrq : 0 < r_q)
    (hsp : 0 < s_p) (hsp_lt : s_p < r_p / 4)
    (hsq : 0 < s_q) (hsq_lt : s_q < r_q / 5)
    (hT₀ : 0 < T₀)
    (hFa_p : a < F p - r_p ^ 2)
    (hFpq_lt : F p + r_p ^ 2 < F q - r_q ^ 2)
    (hFq_b : F q + r_q ^ 2 < b)
    (hX_nn : ∀ x ∈ W₀, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x ∈ W₀, x ≠ p → x ≠ q → 0 < X.lieDeriv F x)
    {φ_p φ_q : OpenPartialHomeomorph M Euc5}
    (hφp_ma : φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφq_ma : φ_q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hcb_p : Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target)
    (hcb_q : Metric.closedBall (0 : Euc5) r_q ⊆ φ_q.target)
    (hp_zero : φ_p.symm 0 = p) (hq_zero : φ_q.symm 0 = q)
    (hφp_W₀ : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ W₀)
    (hφq_W₀ : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ W₀)
    (hφpq_disj : Disjoint (φ_p.symm '' Metric.closedBall (0 : Euc5) r_p)
      (φ_q.symm '' Metric.closedBall (0 : Euc5) r_q))
    (hφp_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = F p + morseQuad k.1 5 y)
    (hφq_F : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, F (φ_q.symm y) = F q + morseQuad (k.1 + 1) 5 y)
    (hφp_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 k.1 y)
    (hφq_X : ∀ y ∈ Metric.closedBall (0 : Euc5) r_q, chartVec φ_q X.toFun y = morseGrad2 (k.1 + 1) y)
    (hγ₀_W₀ : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ W₀)
    (hγ₀_end : Φ₀ T₀ (φ_p.symm (insertCoord k (0, s_p))) = φ_q.symm (insertCoord k (0, s_q)))
    (hγ₀_pos : ∀ t ∈ Set.Icc (0 : ℝ) T₀, 0 < X.lieDeriv F (Φ₀ t (φ_p.symm (insertCoord k (0, s_p)))))
    (htrans : ∀ (P : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P 0 = 0 → τ 0 = T₀ → HasFDerivAt P L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ (τ w) (φ_p.symm (insertCoord k (w, s_p))) = φ_q.symm (insertCoord k (P w, s_q))) →
      ∀ w : Euc4, projU4 k w = 0 → projV4 k (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projU4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_p.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_p.symm y)))
    (hSu_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projU4 k (dropCoord k y) = 0 → y k = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ t (φ_q.symm y) ∈ W₀) ∧ b < F (Φ₀ T (φ_q.symm y)))
    (hSs_q_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q / 4),
      projV4 k (dropCoord k y) = 0 → ¬ (dropCoord k y = 0 ∧ 0 < y k) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_q.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_q.symm y)) < a)
    (hSs_p_transit : ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p / 4),
      projV4 k (dropCoord k y) = 0 → y k = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ t (φ_p.symm y) ∈ W₀) ∧ F (Φ₀ (-T) (φ_p.symm y)) < a)
    (V : Set M) (hV : IsOpen V)
    (hφp_V : φ_p.symm '' Metric.closedBall (0 : Euc5) r_p ⊆ V)
    (hφq_V : φ_q.symm '' Metric.closedBall (0 : Euc5) r_q ⊆ V)
    (hγ₀_V : ∀ t ∈ Set.Icc (0 : ℝ) T₀, Φ₀ t (φ_p.symm (insertCoord k (0, s_p))) ∈ V) :
    ∃ (F_new : M → ℝ) (X_new : SmoothVectorField 5 M) (K_supp : Set M),
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_new ∧
      IsCompact K_supp ∧
      K_supp ⊆ W₀ ∧
      K_supp ⊆ {x : M | a < F x ∧ F x < b} ∧
      (∀ x ∉ K_supp, F_new x = F x) ∧
      (∀ x ∉ K_supp, X_new.toFun x = X.toFun x) ∧
      (∀ x ∈ W₀, 0 < X_new.lieDeriv F_new x) ∧
      (∀ x ∈ W₀, ¬ IsCriticalPt 5 F_new x) ∧
      (∀ x ∉ K_supp, X_new.lieDeriv F_new x = X.lieDeriv F x) ∧
      (∀ x : M, 0 ≤ X.lieDeriv F x → 0 ≤ X_new.lieDeriv F_new x) ∧
      (∀ x : M, (∀ z : M, 0 < X.lieDeriv F z ↔ ¬ IsCriticalPt 5 F z) →
        (0 < X_new.lieDeriv F_new x ↔ ¬ IsCriticalPt 5 F_new x)) ∧
      (IsMorse 5 F → IsMorse 5 F_new) ∧
      (∃ K_field : Set M, IsCompact K_field ∧ K_field ⊆ V ∧ K_field ⊆ K_supp ∧
        (∀ x ∉ K_field, X_new.toFun x = X.toFun x))
```

### BKKPR20_Step1_W2WallTrappedIteration5D.lean

```lean
theorem w2_eliminate_wallTrapped_from_local_moves
    (S₀ : WallTrappedSelfIndexedStructure hU D eU δ)
    (C₀ : CappedBoundaryCollarData5D S₀)
    (hd₀ : W2LocalDistinctCriticalHeights5D S₀)
    (hcap₀ : W2CapFreeSlabs5D S₀)
    (J : Set (Fin 6)) (d : ℝ)
    (hlocal : ∀ (S : WallTrappedSelfIndexedStructure hU D eU δ)
      (C : CappedBoundaryCollarData5D S), W2LocalDistinctCriticalHeights5D S →
      W2CapFreeSlabs5D S →
      ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        S.critIdx p ∈ J →
      ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
        (K : Set (CappedInterior U)),
        IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
        T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
        T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
        (∀ x, x ∉ K → T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
        (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
        ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ T.critIdx = S₀.critIdx ∧
      W2LocalDistinctCriticalHeights5D T ∧
      ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → T.critIdx x ∉ J
```

### BKKPR20_Step1_W2WallTrappedLimit5D.lean

```lean
theorem exists_w2_wallTrapped_decreasing_critical_limit
    (S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D (S 0))
    (K : ℕ → Set (CappedInterior U))
    (hK : ∀ n, IsCompact (K n))
    (hlf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n))
    (hW : ∀ n, (S n).Wctrl = (S 0).Wctrl)
    (hr : ∀ n, (S n).r_sm = (S 0).r_sm)
    (hcut : ∀ n, (S n).slabCut = (S 0).slabCut)
    (hwall : ∀ n, (S n).δ_wall = (S 0).δ_wall)
    (hidx : ∀ n, (S n).critIdx = (S 0).critIdx)
    (hDistinct : ∀ n, W2LocalDistinctCriticalHeights5D (S n))
    (hF : ∀ n x, x ∉ K n → (S (n+1)).F_self x.1 = (S n).F_self x.1)
    (hX : ∀ n x, x ∉ K n → (S (n+1)).X_self.toFun x = (S n).X_self.toFun x)
    (hdecr : ∀ (n : ℕ) (x : CappedInterior U), IsCriticalPt 5 ((S (n+1)).F_self ∘ Subtype.val) x →
      IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = (S 0).Wctrl ∧ T.r_sm = (S 0).r_sm ∧ T.slabCut = (S 0).slabCut ∧
      T.δ_wall = (S 0).δ_wall ∧ T.critIdx = (S 0).critIdx ∧
      W2LocalDistinctCriticalHeights5D T ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        ∀ n, IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) ∧
      (∀ x, (∀ n, x ∉ K n) → T.F_self x.1 = (S 0).F_self x.1 ∧
        T.X_self.toFun x = (S 0).X_self.toFun x)
```

### BKKPR20_Step1_W2ZeroElimination5D.lean

```lean
theorem w2_cancel_one_zero_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hi : (S.critIdx p).1=0) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p

theorem w2_eliminate_all_zero_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p → (T.critIdx p).1 ≠ 0)
```

### BKKPR20_Step1_W2ZeroFiveClosure5D.lean

```lean
theorem w2_eliminate_all_zero_five_wallTrapped
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hcap : W2CapFreeSlabs5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ p : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) p →
        (T.critIdx p).1 ≠ 0 ∧ (T.critIdx p).1 ≠ 5)

theorem exists_w2_no05_capFree_wallTrapped_topShellPaths_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      W2No05 T.toBoundedSpread ∧ W2CapFreeSlabs5D T ∧ W2LocalDistinctCriticalHeights5D T ∧
      HasControlledEndPaths5D T.toBoundedSpread 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (T.Wctrl.r (cappedBottom U (L₀ (t, x)))) (T.Wctrl.r (cappedBottom U x)) <
          δ (T.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (T.Wctrl.r (cappedTop U u)).1) (1 / 2)

theorem exists_w2_no05_initial_topShellPaths_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1/8) :
    ∃ (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
      W2No05 S ∧ W2CollarVertical5D C ∧ HasControlledEndPaths5D S 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2)
```

### BKKPR20_Step1_W2ZeroPairCancellation5D.lean

```lean
theorem w2_cancel_prepared_zero_pair
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (B : W2PreparedZeroPair5D S p) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p
```

### BKKPR20_Step1_W2ZeroPairPreparation5D.lean

```lean
theorem w2_critical_in_open_slabWindow
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} {p : CappedInterior U}
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) (hK : p.1 ∈ slabWindow S n R) :
    p ∈ openWallWindow S.r_sm S.slabCut (slabWindowLo n R) (n+R)

theorem w2_exists_prepared_zero_pair
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hd : W2LocalDistinctCriticalHeights5D S)
    (hground : W2DescendingGround5D S) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hi : (S.critIdx p).1 = 0) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ 12) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      Nonempty (W2PreparedZeroPair5D T p)
```

## Continuation 2 full theorem headers (all compiled)

Public theorem headers of the new trade modules, reproduced without proof bodies, in their source namespace and section variable contexts. The exact active residual definition is above. Historic fixed-wall statements below are NOT on the current acceptance path.

### BKKPR20_Step1_W2TradeBirthAssembly5D.lean

```lean
theorem w2_raw_trade_height_bounds
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (K : Set (CappedInterior U)) (hK : IsCompact K)
    (g : CappedInterior U → ℝ) (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hout : ∀ x ∉ K, g x = S.F_self x.1)
    (hcrit : ∀ x, IsCriticalPt 5 g x → -(1/2:ℝ) < g x ∧ g x < 11/2) :
    ∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2

theorem w2_finish_raw_one_to_three_trade_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (p q : CappedInterior U)
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hip : S.critIdx p = 1)
    (hqold : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (K : Set (CappedInterior U)) (hK : IsCompact K) (hqK : q ∈ K)
    (d : ℝ) (hKrad : ∀ w ∈ K, |S.r_sm w.1-S.r_sm p.1| ≤ d)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_morse : IsMorse 5 g)
    (hout : ∀ w ∉ K, g w = S.F_self w.1 ∧ Y.toFun w = S.X_self.toFun w)
    (hcrit : ∀ w, IsCriticalPt 5 g w ↔ w=q ∨
      (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p))
    (hold : ∀ w, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → w≠p →
      g =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val))
    (hqchart : ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      q ∈ φ.source ∧ φ q = 0 ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g q + morseQuad 3 5 y)
    (hqheight : -(1/2:ℝ) < g q ∧ g q < 13/4)
    (hqwall : ∀ k, S.δ_wall k < |S.r_sm q.1-S.slabCut k|)
    (hDistinct : ∀ m, Set.InjOn g ({w | IsCriticalPt 5 g w} ∩
      slabB5 S.r_sm S.slabCut m))
    (hY_nn : ∀ w, 0 ≤ Y.lieDeriv g w)
    (hY_pos : ∀ w, 0 < Y.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hYwalls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K' : Set (CappedInterior U)),
      IsCompact K' ∧ (∀ w ∈ K', |S.r_sm w.1-S.r_sm p.1| ≤ d+6) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ w, w ∉ K' → T.F_self w.1 = S.F_self w.1 ∧ T.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w ↔ w=q ∨
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p)) ∧
      T.critIdx q = 3 ∧ (∀ w, w ≠ q → T.critIdx w = S.critIdx w)
```

### BKKPR20_Step1_W2TradeBirthBoundedAssembly5D.lean

```lean
theorem w2_raw_bounded_trade_height_bounds
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (K : Set (CappedInterior U)) (hK : IsCompact K)
    (g : CappedInterior U → ℝ) (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hout : ∀ x ∉ K, g x = S.F_self x.1)
    (hcrit : ∀ x, IsCriticalPt 5 g x → -(1/2:ℝ) < g x ∧ g x < 11/2) :
    ∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2

theorem w2_finish_raw_bounded_one_to_three_trade_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (p q : CappedInterior U)
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hip : S.critIdx p = 1)
    (hqold : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (K : Set (CappedInterior U)) (hK : IsCompact K) (hqK : q ∈ K)
    {d : ℝ} (hd : 0 ≤ d)
    (hKrad : ∀ w ∈ K, |S.r_sm w.1-S.r_sm p.1| ≤ d)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_morse : IsMorse 5 g)
    (hout : ∀ w ∉ K, g w = S.F_self w.1 ∧ Y.toFun w = S.X_self.toFun w)
    (hcrit : ∀ w, IsCriticalPt 5 g w ↔ w=q ∨
      (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p))
    (hold : ∀ w, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → w≠p →
      g =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val))
    (hqchart : ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      q ∈ φ.source ∧ φ q = 0 ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g q + morseQuad 3 5 y)
    (hqheight : 11/4 < g q ∧ g q < 13/4)
    (hbnd : ∀ w, 0 ≤ Y.lieDeriv g w)
    (hpos : ∀ w, 0 < Y.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.R_spread = 2*S.R_spread + 2*d ∧
      (∀ w, w ∉ K → T.F_self w.1 = S.F_self w.1 ∧ T.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w ↔ w=q ∨
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p)) ∧
      T.critIdx q = 3 ∧ (∀ w, w ≠ q → T.critIdx w = S.critIdx w) ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → T.X_self.toFun w = S.X_self.toFun w)
```

### BKKPR20_Step1_W2TradeBirthBoundedRaw5D.lean

```lean
theorem w2_exists_bounded_raw_birth23
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hW_reg : ∀ x ∈ W, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    {p₀ : CappedInterior U} (hp₀W : p₀∈W)
    {η : ℝ} (hη : 0<η)
    (hηlo : -(1/2:ℝ) ≤ S.F_self p₀.1-η)
    (hηhi : S.F_self p₀.1+η ≤ 11/2) :
    ∃ (e : OpenPartialHomeomorph (CappedInterior U) Euc5) (R ρ d rbot : ℝ)
      (K : Set (CappedInterior U)) (g : CappedInterior U → ℝ)
      (Y : SmoothVectorField 5 (CappedInterior U))
      (p₂ p₃ : CappedInterior U),
      0<R ∧ 0<ρ ∧ 0<d ∧ 0<rbot ∧ rbot<ρ ∧ ρ+ρ^2+12*d<R/2 ∧
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      Metric.closedBall (0:Euc5) R ⊆ e.target ∧
      e.symm '' Metric.closedBall (0:Euc5) R ⊆ W ∧
      K=e.symm '' Metric.closedBall (0:Euc5) (3*R/4) ∧ IsCompact K ∧ K⊆W ∧
      p₂=e.symm (localBirth23_p2 d) ∧ p₃=e.symm (localBirth23_p3 d) ∧
      p₂∈K ∧ p₃∈K ∧ p₂≠p₃ ∧
      ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ x, -(1/2:ℝ)<g x ∧ g x<11/2) ∧
      (∀ x∉K, g x=S.F_self x.1 ∧ Y.toFun x=S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 g x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∨ x=p₂ ∨ x=p₃) ∧
      (∀ x, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
        g =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val)) ∧
      (∀ y∈Metric.closedBall (0:Euc5) R, g (e.symm y)=S.F_self p₀.1+localBirth23Fun ρ d y) ∧
      (∀ y∈Metric.closedBall (0:Euc5) (R/2), chartVec e Y.toFun y=birthGradVF ρ d y) ∧
      (S.F_self p₀.1-η<g p₂ ∧ g p₂<g p₃ ∧ g p₃<S.F_self p₀.1+η) ∧
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        p₂∈φ.source ∧ φ p₂=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y∈φ.target, g (φ.symm y)=g p₂+morseQuad 2 5 y) ∧
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        p₃∈φ.source ∧ φ p₃=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y∈φ.target, g (φ.symm y)=g p₃+morseQuad 3 5 y) ∧
      (∀ x, 0≤Y.lieDeriv g x) ∧
      (∀ x, 0<Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) ∧
      (∀ θ : ℝ, ∃ γ : ℝ → CappedInterior U,
        γ 0=e.symm (mkEuc5 (rbot*Real.cos θ) (rbot*Real.sin θ) (-(ρ^2+7*d)) 0 0) ∧
        Y.IsIntegralCurve γ (Set.Ioi 0) ∧ ContinuousOn γ (Set.Ici 0) ∧
        (∀ t, 0≤t → γ t∈e.symm '' Metric.closedBall (0:Euc5) (R/2)) ∧
        Tendsto γ atTop (𝓝 p₂))
```

### BKKPR20_Step1_W2TradeBirthHeightShift5D.lean

```lean
theorem w2_raw_trade_shift_height_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ f)
    (hMorse : IsMorse 5 f)
    (X : SmoothVectorField 5 M)
    (hXnn : ∀ w, 0≤X.lieDeriv f w)
    (hXpos : ∀ w, 0<X.lieDeriv f w ↔ ¬ IsCriticalPt 5 f w)
    (p : M) (hp : IsCriticalPt 5 f p)
    {a b c : ℝ} (hfp : f p ∈ Set.Ioo a b) (hc : c ∈ Set.Ioo a b)
    {T : Set M} (hT : IsCompact T) (hpT : p∈T)
    (hcritT : ∀ w∈T, IsCriticalPt 5 f w → w=p)
    (ρ : M → ℝ) (hρ : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ ρ)
    (hρmem : ∀ w, ρ w∈ Set.Icc 0 1)
    (hρvan : ∀ w∉T, ρ w=0)
    (hρone : ρ =ᶠ[𝓝 p] fun _ => 1)
    (hρinv : ∀ w∈T, f w ∈ Set.Ioo a b → X.lieDeriv ρ w=0) :
    ∃ g : M → ℝ,
      ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w∉T, g w=f w) ∧
      g p=c ∧
      (g =ᶠ[𝓝 p] fun w => f w+(c-f p)) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w) ∧
      (∀ w, IsCriticalPt 5 f w → w≠p → g=ᶠ[𝓝 w] f) ∧
      (∀ w, 0≤X.lieDeriv g w) ∧
      (∀ w, 0<X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      (∀ w, f w∉Set.Ioo a b → g w=f w)
```

### BKKPR20_Step1_W2TradeBirthMorseSphereTransits5D.lean

```lean
theorem w2_exact_morse_unstable_ray_flow_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) R)
    (hunstable : ∀ i : Fin 5, i.1 < k → z i = 0) :
    ∀ t : ℝ, t ≤ 0 → Φ t (φ.symm z) = φ.symm (Real.exp (2 * t) • z)

theorem w2_exact_morse_stable_ray_limit_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0:Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0:Euc5) R)
    (hstable : ∀ i : Fin 5, k ≤ i.1 → z i = 0) :
    Tendsto (fun t => Φ t (φ.symm z)) atTop (𝓝 (φ.symm 0))

theorem w2_exact_morse_unstable_ray_limit_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0:Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0:Euc5) R)
    (hunstable : ∀ i : Fin 5, i.1 < k → z i = 0) :
    Tendsto (fun t => Φ (-t) (φ.symm z)) atTop (𝓝 (φ.symm 0))

theorem w2_morseQuad_eq_norm_sq_on_unstable (k : ℕ) (y : Euc5)
    (hy : ∀ i : Fin 5, i.1 < k → y i = 0) :
    morseQuad k 5 y = ‖y‖^2

theorem w2_morseQuad_eq_neg_norm_sq_on_stable (k : ℕ) (y : Euc5)
    (hy : ∀ i : Fin 5, k ≤ i.1 → y i = 0) :
    morseQuad k 5 y = -(‖y‖^2)

theorem w2_raw_adjacent_pair_sphere_transits_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (k : Fin 5) (p q : M) (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z = p ∨ z = q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq sp sq A a b B Tc : ℝ}
    (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hsp : 0 < sp) (hspRp : sp < Rp/4)
    (hsq : 0 < sq) (hsqRq : sq < Rq/5)
    (hA : A < a) (hB : b < B)
    (hpa : a < F p-Rp^2) (hpq : F p+Rp^2 < F q-Rq^2) (hqb : F q+Rq^2 < b)
    (hpcb : Metric.closedBall (0:Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0:Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0:Euc5) Rp, F (φp.symm y) = F p+morseQuad k.1 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0:Euc5) Rq, F (φq.symm y) = F q+morseQuad (k.1+1) 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0:Euc5) Rp, chartVec φp X.toFun y = morseGrad2 k.1 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0:Euc5) Rq, chartVec φq X.toFun y = morseGrad2 (k.1+1) y)
    (vp vq : Euc5) (hvp : ‖vp‖ = 1) (hvq : ‖vq‖ = 1)
    (hvpblock : ∀ i : Fin 5, i.1 < k.1 → vp i = 0)
    (hvqblock : ∀ i : Fin 5, k.1 < i.1 → vq i = 0)
    (hconn : Φ Tc (φp.symm (sp • vp)) = φq.symm (sq • vq))
    (hunique : ∀ x, Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) →
      Tendsto (fun t => Φ t x) atTop (𝓝 q) → ∃ t, x = Φ t (φp.symm (sp • vp)))
    (htrap : ∀ z ∈ (φp.symm '' Metric.closedBall (0:Euc5) Rp) ∪
        (φq.symm '' Metric.closedBall (0:Euc5) Rq),
      ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) :
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rp/4),
      (∀ i : Fin 5, i.1 < k.1 → y i = 0) → y ≠ (3*Rp/4) • vp →
      ∃ T>0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm y) ∈ W) ∧ b < F (Φ T (φp.symm y))) ∧
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rq/4),
      (∀ i : Fin 5, i.1 < k.1+1 → y i = 0) →
      ∃ T>0, (∀ t ∈ Set.Icc 0 T, Φ t (φq.symm y) ∈ W) ∧ b < F (Φ T (φq.symm y))) ∧
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rq/4),
      (∀ i : Fin 5, k.1 < i.1 → y i = 0) → y ≠ (3*Rq/4) • vq →
      ∃ T>0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φq.symm y) ∈ W) ∧ F (Φ (-T) (φq.symm y)) < a) ∧
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rp/4),
      (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) →
      ∃ T>0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φp.symm y) ∈ W) ∧ F (Φ (-T) (φp.symm y)) < a)
```

### BKKPR20_Step1_W2TradeBirthPairTransits5D.lean

```lean
theorem w2_flow_initial_height_unique_of_pos_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ x, 0≤X.lieDeriv F x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (hx : 0<X.lieDeriv F x) (t : ℝ)
    (he : F (Φ t x)=F x) : t=0

theorem w2_forward_transit_of_no_critical_limit_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ x, 0≤X.lieDeriv F x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦadd : ∀ s t x, Φ s (Φ t x)=Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K⊆W)
    (hpos : ∀ z∈K, ¬ IsCriticalPt 5 F z → 0<X.lieDeriv F z)
    (hfin : {z∈K | IsCriticalPt 5 F z}.Finite)
    (x : M) {B : ℝ} (hx : F x<B)
    (htrap : ∀ t≥0, F (Φ t x)≤B → Φ t x∈K)
    (havoid : ∀ z∈K, IsCriticalPt 5 F z → ¬ Tendsto (fun t => Φ t x) atTop (𝓝 z)) :
    ∃ T>0, (∀ t∈Set.Icc 0 T, Φ t x∈W) ∧ F (Φ T x)=B

theorem w2_backward_transit_of_no_critical_limit_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ x, 0≤X.lieDeriv F x)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦadd : ∀ s t x, Φ s (Φ t x)=Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K⊆W)
    (hpos : ∀ z∈K, ¬ IsCriticalPt 5 F z → 0<X.lieDeriv F z)
    (hfin : {z∈K | IsCriticalPt 5 F z}.Finite)
    (x : M) {A : ℝ} (hx : A<F x)
    (htrap : ∀ t≥0, A≤F (Φ (-t) x) → Φ (-t) x∈K)
    (havoid : ∀ z∈K, IsCriticalPt 5 F z → ¬ Tendsto (fun t => Φ (-t) x) atTop (𝓝 z)) :
    ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W) ∧ F (Φ (-T) x)=A

theorem w2_pair_four_transits_of_unique_connection_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hXnn : ∀ z, 0≤X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x=x)
    (hΦadd : ∀ s t x, Φ s (Φ t x)=Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K⊆W)
    (hpos : ∀ z∈K, ¬ IsCriticalPt 5 F z → 0<X.lieDeriv F z)
    (p q : M) (honly : ∀ z∈K, IsCriticalPt 5 F z → z=p ∨ z=q)
    {A a b B : ℝ} (hA : A<a) (hB : b<B)
    (Pout Pin Qout Qin : Set M) (u v : M)
    (hu : u∈Pout) (hv : v∈Qin)
    (htrap : ∀ x∈Pout ∪ Pin ∪ Qout ∪ Qin,
      ∀ t, A≤F (Φ t x) → F (Φ t x)≤B → Φ t x∈K)
    (hPin : ∀ x∈Pin, A<F x ∧ F x<F p ∧ F x<F q ∧ F x<B)
    (hPout : ∀ x∈Pout, A<F x ∧ F p<F x ∧ F x<B ∧ F x=F u)
    (hQin : ∀ x∈Qin, A<F x ∧ F x<F q ∧ F x<B ∧ F x=F v)
    (hQout : ∀ x∈Qout, A<F x ∧ F p<F x ∧ F q<F x ∧ F x<B)
    (hupos : 0<X.lieDeriv F u) (hvpos : 0<X.lieDeriv F v)
    (hPoutlim : ∀ x∈Pout, Tendsto (fun t => Φ (-t) x) atTop (𝓝 p))
    (hQinlim : ∀ x∈Qin, Tendsto (fun t => Φ t x) atTop (𝓝 q))
    (hconn : ∃ t, v=Φ t u)
    (hunique : ∀ x, Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) →
        Tendsto (fun t => Φ t x) atTop (𝓝 q) → ∃ t, x=Φ t u) :
    (∀ x∈Pout, x≠u → ∃ T>0, (∀ t∈Set.Icc 0 T, Φ t x ∈W) ∧ b<F (Φ T x)) ∧
    (∀ x∈Qout, ∃ T>0, (∀ t∈Set.Icc 0 T, Φ t x∈W) ∧ b<F (Φ T x)) ∧
    (∀ x∈Qin, x≠v → ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W) ∧ F (Φ (-T) x)<a) ∧
    (∀ x∈Pin, ∃ T>0, (∀ t∈Set.Icc (-T) 0, Φ t x∈W) ∧ F (Φ (-T) x)<a)
```

### BKKPR20_Step1_W2TradeBirthRaw5D.lean

```lean
theorem w2_exists_wallSafe_raw_birth23
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {W : Set (CappedInterior U)} (hW_open : IsOpen W)
    (hW_reg : ∀ x ∈ W, ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (hW_wall : ∀ x ∈ W, ∀ k, S.δ_wall k < |S.r_sm x.1-S.slabCut k|)
    {p₀ : CappedInterior U} (hp₀W : p₀∈W)
    {η : ℝ} (hη : 0<η)
    (hηlo : -(1/2:ℝ) ≤ S.F_self p₀.1-η)
    (hηhi : S.F_self p₀.1+η ≤ 11/2) :
    ∃ (e : OpenPartialHomeomorph (CappedInterior U) Euc5) (R ρ d rbot : ℝ)
      (K : Set (CappedInterior U)) (g : CappedInterior U → ℝ)
      (Y : SmoothVectorField 5 (CappedInterior U))
      (p₂ p₃ : CappedInterior U),
      0<R ∧ 0<ρ ∧ 0<d ∧ 0<rbot ∧ rbot<ρ ∧ ρ+ρ^2+12*d<R/2 ∧
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      Metric.closedBall (0:Euc5) R ⊆ e.target ∧
      e.symm '' Metric.closedBall (0:Euc5) R ⊆ W ∧
      K=e.symm '' Metric.closedBall (0:Euc5) (3*R/4) ∧ IsCompact K ∧ K⊆W ∧
      p₂=e.symm (localBirth23_p2 d) ∧ p₃=e.symm (localBirth23_p3 d) ∧
      p₂∈K ∧ p₃∈K ∧ p₂≠p₃ ∧
      ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ x, -(1/2:ℝ)<g x ∧ g x<11/2) ∧
      (∀ x∉K, g x=S.F_self x.1 ∧ Y.toFun x=S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 g x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∨ x=p₂ ∨ x=p₃) ∧
      (∀ x, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
        g =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val)) ∧
      (∀ y∈Metric.closedBall (0:Euc5) R, g (e.symm y)=S.F_self p₀.1+localBirth23Fun ρ d y) ∧
      (∀ y∈Metric.closedBall (0:Euc5) (R/2), chartVec e Y.toFun y=birthGradVF ρ d y) ∧
      (S.F_self p₀.1-η<g p₂ ∧ g p₂<g p₃ ∧ g p₃<S.F_self p₀.1+η) ∧
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        p₂∈φ.source ∧ φ p₂=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y∈φ.target, g (φ.symm y)=g p₂+morseQuad 2 5 y) ∧
      (∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        p₃∈φ.source ∧ φ p₃=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y∈φ.target, g (φ.symm y)=g p₃+morseQuad 3 5 y) ∧
      (∀ x, 0≤Y.lieDeriv g x) ∧
      (∀ x, 0<Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) ∧
      HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y ∧
      (∀ θ : ℝ, ∃ γ : ℝ → CappedInterior U,
        γ 0=e.symm (mkEuc5 (rbot*Real.cos θ) (rbot*Real.sin θ) (-(ρ^2+7*d)) 0 0) ∧
        Y.IsIntegralCurve γ (Set.Ioi 0) ∧ ContinuousOn γ (Set.Ici 0) ∧
        (∀ t, 0≤t → γ t∈e.symm '' Metric.closedBall (0:Euc5) (R/2)) ∧
        Tendsto γ atTop (𝓝 p₂))
```

### BKKPR20_Step1_W2TradeConsumer5D.lean

```lean
theorem bkkpr20Step1BObligation5D_v2_of_wallTrappedTradesAndLevels
    (hTrade : W2WallTrappedOneFourTrade5D)
    (hLevel : W2WallTrappedSameLevel5D_A1) : BKKPR20Step1BObligation5D_v2
```

### BKKPR20_Step1_W2TradeCounterCriterion5D.lean

```lean
theorem w2_tradeCounter_euc4_controlledEndPaths
    (S : BoundedSpreadMorseStructure5D (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta) (hW : S.Wctrl = a2Euc4Wctrl) :
    HasControlledEndPaths5D S 1

theorem w2_not_wallTrappedOneFourTrade_of_euc4_model
    (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
      a2Euc4EndData a2Euc4Equiv a2Euc4Delta) (C : CappedBoundaryCollarData5D S)
    (hW : S.Wctrl = a2Euc4Wctrl)
    (hNo05 : W2No05 S.toBoundedSpread) (hcap : W2CapFreeSlabs5D S)
    (hd : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior (Set.univ : Set Euc4)) (hp : p.1 ∈ slabWindow S 0 0)
    (Q : Set {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0})
    (hQ : IsClopen Q)
    (x y : {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0})
    (hx : x ∈ Q) (hy : y ∉ Q)
    (hjoin : (⟨cappedBottom (Set.univ : Set Euc4) y.1,y.2⟩ : slabWindow S 0 0) ∈
      connectedComponent (⟨cappedBottom (Set.univ : Set Euc4) x.1,x.2⟩ : slabWindow S 0 0)) :
    ¬ W2WallTrappedOneFourTrade5D
```

### BKKPR20_Step1_W2TradeCounterSource5D.lean

```lean
theorem exists_w2_trade_distinct_wallTrapped_of_radial_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (f : CappedCylinder U → ℝ) (V₀' V₁' : Set (CappedCylinder U)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) →
    (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) →
    Tendsto r_sm (cocompact (CappedCylinder U)) atTop →
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) →
    IsOpen V₀' → IsOpen V₁' → Disjoint V₀' V₁' →
    Set.range (cappedBottom U) ⊆ V₀' → Set.range (cappedTop U) ⊆ V₁' →
    V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} →
    (∀ x : P, f (cappedBottom U x) = 0) →
    (∀ u : U, f (cappedTop U u) = 1) →
    (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) →
    (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) →
    (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) →
    (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) →
    StrictMono slabCut →
    (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) →
    (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) →
    (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) →
    (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) →
    (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) →
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl ∧ S.r_sm = r_sm ∧ S.slabCut = slabCut ∧
      W2LocalDistinctCriticalHeights5D S

theorem exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (f : CappedCylinder U → ℝ) (V₀' V₁' : Set (CappedCylinder U)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) →
    (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) →
    Tendsto r_sm (cocompact (CappedCylinder U)) atTop →
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) →
    IsOpen V₀' → IsOpen V₁' → Disjoint V₀' V₁' →
    Set.range (cappedBottom U) ⊆ V₀' → Set.range (cappedTop U) ⊆ V₁' →
    V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} →
    (∀ x : P, f (cappedBottom U x) = 0) →
    (∀ u : U, f (cappedTop U u) = 1) →
    (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) →
    (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) →
    (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) →
    (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) →
    StrictMono slabCut →
    (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) →
    (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) →
    (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) →
    (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) →
    (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) →
    ((∀ w : CappedCylinder U, r_sm w ≤ slabCut 0 →
      (connectedComponentIn {z : CappedCylinder U | r_sm z ≤ slabCut 0} w ∩
        Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k + 1) ≤ r_sm w →
        r_sm w ≤ slabCut (2 * k + 2) →
        (connectedComponentIn {z : CappedCylinder U |
          slabCut (2 * k + 1) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 2)} w ∩
          Set.range (cappedBottom U)).Nonempty) ∧
      (∀ (k : ℕ) (w : CappedCylinder U), slabCut (2 * k) ≤ r_sm w →
        r_sm w ≤ slabCut (2 * k + 1) →
        (connectedComponentIn {z : CappedCylinder U |
          slabCut (2 * k) ≤ r_sm z ∧ r_sm z ≤ slabCut (2 * k + 1)} w ∩
          Set.range (cappedTop U)).Nonempty)) →
    ∃ (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = Wctrl ∧ S.r_sm = r_sm ∧ S.slabCut = slabCut ∧
      W2No05 S.toBoundedSpread ∧ W2CapFreeSlabs5D S ∧ W2LocalDistinctCriticalHeights5D S
```

### BKKPR20_Step1_W2TradeCounterSourceGradient5D.lean

```lean
theorem exists_w2_trade_wallTrapped_gradient_of_radial_5d [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    (r_sm : CappedCylinder U → ℝ) (slabCut : ℕ → ℝ)
    (f : CappedCylinder U → ℝ) (V₀' V₁' : Set (CappedCylinder U)) :
    let _ := cappedChartedSpace hU
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ r_sm →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) →
    (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) →
    Tendsto r_sm (cocompact (CappedCylinder U)) atTop →
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (f ∘ Subtype.val : CappedInterior U → ℝ) →
    IsOpen V₀' → IsOpen V₁' → Disjoint V₀' V₁' →
    Set.range (cappedBottom U) ⊆ V₀' → Set.range (cappedTop U) ⊆ V₁' →
    V₁' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} →
    (∀ x : P, f (cappedBottom U x) = 0) →
    (∀ u : U, f (cappedTop U u) = 1) →
    (∀ w ∈ V₀' ∪ V₁', f w = (w.1.2 : ℝ)) →
    (∀ w : CappedInterior U, 0 < f w.1 ∧ f w.1 < 1) →
    (∀ w ∈ V₀', r_sm w = r_sm (cappedBottom U w.1.1)) →
    (∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hwU⟩)) →
    StrictMono slabCut →
    (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) →
    (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) →
    (∀ (k : ℕ) (w : CappedInterior U), r_sm w.1 = slabCut k →
        ¬ IsCriticalPt 5 (r_sm ∘ Subtype.val) w) →
    (∀ (k : ℕ) (x : P), r_sm (cappedBottom U x) = slabCut k →
        ¬ IsCriticalPt 4 (r_sm ∘ cappedBottom U) x) →
    (∀ (k : ℕ) (u : (⟨U, hU⟩ : TopologicalSpace.Opens P)), r_sm (cappedTop U u) = slabCut k →
        ¬ IsCriticalPt 4 (fun v : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U v)) u) →
    ∃ (F_morse : CappedCylinder U → ℝ)
      (V₀'' V₁'' : Set (CappedCylinder U)) (β : ℝ → ℝ)
      (X_trap : SmoothVectorField 5 (CappedInterior U)) (δ_wall : ℕ → ℝ),
      Continuous r_sm ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ Subtype.val : CappedInterior U → ℝ) ∧
      (∀ w : CappedCylinder U, |r_sm w - (Wctrl.r w).1| < 1 / 8) ∧
      Tendsto r_sm (cocompact (CappedCylinder U)) atTop ∧
      StrictMono slabCut ∧
      (∀ k : ℕ, slabCut k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) ∧
      (∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1)) ∧
      Continuous F_morse ∧
      ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      IsOpen V₀'' ∧ IsOpen V₁'' ∧ Disjoint V₀'' V₁'' ∧
      Set.range (cappedBottom U) ⊆ V₀'' ∧
      Set.range (cappedTop U) ⊆ V₁'' ∧
      V₁'' ⊆ {w : CappedCylinder U | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ U} ∧
      ContDiff ℝ ∞ β ∧
      (∀ s : ℝ, |β s| ≤ 1) ∧
      (∀ w ∈ V₀'' ∪ V₁'',
        F_morse w = (w.1.2 : ℝ) + (1 / 4 : ℝ) * (w.1.2 : ℝ) * (1 - (w.1.2 : ℝ)) * β (r_sm w)) ∧
      (∀ w ∈ V₀'', r_sm w = r_sm (cappedBottom U w.1.1)) ∧
      (∀ w ∈ V₁'', ∀ hw : w.1.1 ∈ U, r_sm w = r_sm (cappedTop U ⟨w.1.1, hw⟩)) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ (r_sm ∘ cappedBottom U) ∧
      ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞
        (fun u : (⟨U, hU⟩ : TopologicalSpace.Opens P) => r_sm (cappedTop U u)) ∧
      (∀ x : P, F_morse (cappedBottom U x) = 0) ∧
      (∀ u : U, F_morse (cappedTop U u) = 1) ∧
      (∀ w : CappedInterior U, 0 < F_morse w.1 ∧ F_morse w.1 < 1) ∧
      IsMorse 5 (F_morse ∘ Subtype.val : CappedInterior U → ℝ) ∧
      Set.InjOn (F_morse ∘ Subtype.val)
        {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w} ∧
      (∀ k : ℕ, {w : CappedInterior U | IsCriticalPt 5 (F_morse ∘ Subtype.val) w ∧
        r_sm w.1 ≤ slabCut k}.Finite) ∧
      (∀ k : ℕ, 0 < δ_wall k ∧ δ_wall k ≤ 1 / 16) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (F_morse ∘ Subtype.val) w →
        ∀ k : ℕ, δ_wall k < |r_sm w.1 - slabCut k|) ∧
      (∀ w : CappedInterior U, 0 ≤ X_trap.lieDeriv (F_morse ∘ Subtype.val) w) ∧
      (∀ w : CappedInterior U,
        0 < X_trap.lieDeriv (F_morse ∘ Subtype.val) w ↔
          ¬ IsCriticalPt 5 (F_morse ∘ Subtype.val) w) ∧
      HasAlternatingWallSigns r_sm slabCut δ_wall true X_trap
```

### BKKPR20_Step1_W2TradeDiscBottomBridge5D.lean

```lean
theorem w2_exists_interior_path_of_capped_path
    {O : Set (CappedCylinder U)} (hO : IsOpen O)
    {p q : CappedInterior U} (γ : Path p.1 q.1) (hγ : ∀ t, γ t ∈ O) :
    ∃ α : Path p q, ∀ t, (α t).1 ∈ O

theorem w2_exists_trade_lower_bridge_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (p q : CappedInterior U) (x y : P)
    (μ : Path p.1 (cappedBottom U x)) (ν : Path q.1 (cappedBottom U y))
    (β : Path p.1 q.1) (r₀ R c : ℝ) (hc : -(1/2:ℝ) < c)
    (hμ : ∀ t, |S.r_sm (μ t)-r₀| ≤ R ∧ S.F_self (μ t) < c)
    (hν : ∀ t, |S.r_sm (ν t)-r₀| ≤ R ∧ S.F_self (ν t) < c)
    (hβ : ∀ t, |S.r_sm (β t)-r₀| ≤ R) :
    ∃ α : Path p q, ∀ t, |S.r_sm (α t).1-r₀| < R+2 ∧ S.F_self (α t).1 < c
```

### BKKPR20_Step1_W2TradeDiscBottomCollar5D.lean

```lean
theorem w2_exists_trade_bottom_collar_paths_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (R c : ℝ) (hc : -(1/2:ℝ) < c) :
    ∃ a : ℝ, -(1/2:ℝ) < a ∧ a < c ∧
      ∀ w : CappedCylinder U, S.r_sm w ≤ R → S.F_self w ≤ a →
        ∃ γ : Path w (cappedBottom U w.1.1),
          ∀ t, S.r_sm (γ t) = S.r_sm w ∧ S.F_self (γ t) < c
```

### BKKPR20_Step1_W2TradeDiscCrossingArc5D.lean

```lean
theorem w2_trade_cross_vec_norm (d : ℝ) (hd : 0 < d) (v : Euc4) (hv : ‖v‖=1)
    (s : ℝ) (hs : |s| ≤ d) : ‖w2TradeCrossVec d v s‖ ≤ 3*d

theorem w2_trade_cross_vec_quad (d : ℝ) (v : Euc4) (hv : ‖v‖=1) (s : ℝ) :
    morseQuad 1 5 (w2TradeCrossVec d v s) = d^2

theorem w2_trade_crossing_arc_5d
    (X Y : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (F : M → ℝ) (p : M) (φ : OpenPartialHomeomorph M Euc5)
    (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hp : φ.symm 0 = p) {R d : ℝ} (hd : 0 < d) (hdR : 4*d ≤ R)
    (hcb : Metric.closedBall (0:Euc5) R ⊆ φ.target)
    (hF : ∀ y ∈ Metric.closedBall (0:Euc5) R,
      F (φ.symm y) = F p + morseQuad 1 5 y)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc5) R,
      chartVec φ X.toFun y = morseGrad2 1 y)
    (hY : ∀ x ∈ φ.symm '' Metric.closedBall (0:Euc5) R, Y.toFun x = X.toFun x)
    (v : Euc4) (hv : ‖v‖=1) :
    let γ : ℝ → M := fun s => φ.symm (w2TradeCrossVec d v s)
    ContMDiffOn 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc5)) ∞ γ (Set.Icc (-d) d) ∧
    Set.InjOn γ (Set.Icc (-d) d) ∧
    (∀ s ∈ Set.Icc (-d) d, F (γ s) = F p+d^2 ∧ φ (γ s) (0:Fin 5) = s) ∧
    Tendsto (fun t : ℝ => Φ (-t) (γ 0)) atTop (𝓝 p) ∧
    (∀ s ∈ Set.Icc (-d) d, s ≠ 0 → ∃ T < 0,
      Φ T (γ s) ∈ φ.symm '' Metric.closedBall (0:Euc5) R ∧ F (Φ T (γ s)) < F p)
```

### BKKPR20_Step1_W2TradeDiscDirection5D.lean

```lean
theorem w2_trade_exists_direction_avoiding_2d_trace_5d
    {Z : Set M} (hZ : IsSmooth2DTrace5D Z)
    (φ : OpenPartialHomeomorph M Euc5)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M) :
    ∃ v : Euc4, ‖v‖ = 1 ∧ ∀ x ∈ Z, x ∈ φ.source →
      ∀ a : ℝ, a ≠ 0 → dropCoord (0:Fin 5) (φ x) ≠ a • v
```

### BKKPR20_Step1_W2TradeDiscFill5D.lean

```lean
theorem w2_exists_trade_controlled_disc_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (γ : C(BoundaryS1, CappedInterior U))
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z)
    (hZ_trace : IsSmooth2DTrace5D Z) (hγZ : ∀ z, γ z ∉ Z) :
    ∃ F : C(ClosedD2, CappedInterior U),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      (∀ u, F u ∉ Z) ∧
      ∀ u, ∃ z : BoundaryS1,
        dist (S.Wctrl.r (F u).1) (S.Wctrl.r (γ z).1) < δ (S.Wctrl.r (F u).1)

theorem w2_exists_trade_bounded_disc_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (γ : C(BoundaryS1, CappedInterior U))
    {Z : Set (CappedInterior U)} (hZ_closed : IsClosed Z)
    (hZ_trace : IsSmooth2DTrace5D Z) (hγZ : ∀ z, γ z ∉ Z)
    (a R : ℝ) (hγ : ∀ z, |S.r_sm (γ z).1 - a| ≤ R) :
    ∃ F : C(ClosedD2, CappedInterior U),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
      (∀ u, F u ∉ Z) ∧ ∀ u, |S.r_sm (F u).1 - a| < R + 3/8
```

### BKKPR20_Step1_W2TradeDiscFlowTrace5D.lean

```lean
theorem w2_forward_trade_basin_trace_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦsm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {ι : Type} [Countable ι] (p : ι → M) (k : ι → ℕ) (R : ι → ℝ)
    (φ : ι → OpenPartialHomeomorph M Euc5)
    (hk : ∀ i, k i ≤ 2) (hR : ∀ i, 0 < R i)
    (hφma : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (hφzero : ∀ i, (φ i).symm 0 = p i)
    (hcb : ∀ i, Metric.closedBall (0:Euc5) (R i) ⊆ (φ i).target)
    (hmodel : ∀ i y, y ∈ Metric.closedBall (0:Euc5) (R i) →
      chartVec (φ i) X.toFun y = morseGrad2 (k i) y) :
    IsSmooth2DTrace5D {x : M | ∃ i, Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 (p i))}

theorem w2_regular_hit_time_continuous_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦsm : ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (F : M → ℝ) (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (hmono : ∀ x, Monotone (fun t => F (Φ t x))) (c : ℝ) :
    let W := {x : M | ∃ t : ℝ, F (Φ t x) = c ∧ 0 < X.lieDeriv F (Φ t x)}
    IsOpen W ∧
    ∃ τ : W → ℝ, Continuous τ ∧
      (∀ x, F (Φ (τ x) x.1) = c ∧ 0 < X.lieDeriv F (Φ (τ x) x.1)) ∧
      (∀ x : W, ∀ t : ℝ, F (Φ t x.1) = c → t = τ x)
```

### BKKPR20_Step1_W2TradeDiscLowerDescent5D.lean

```lean
theorem w2_exists_trade_descend_to_bottom_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (r₀ R c : ℝ) (hc₀ : -(1/2:ℝ) < c) (hc₁ : c < 11/2)
    (hNo : ∀ x : CappedInterior U, |S.r_sm x.1-r₀| ≤ R+4 →
      S.F_self x.1 < c → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (z : CappedInterior U) (hzr : |S.r_sm z.1-r₀| ≤ R) (hzF : S.F_self z.1 < c) :
    ∃ (x : P) (μ : Path z.1 (cappedBottom U x)),
      ∀ t, |S.r_sm (μ t)-r₀| ≤ R+4 ∧ S.F_self (μ t) < c
```

### BKKPR20_Step1_W2TradeDiscProjection5D.lean

```lean
theorem w2_exists_trade_forward_projection_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (r₀ R a b : ℝ) (ha : -(1/2:ℝ) < a) (hb : b < 11/2)
    (hb_reg : ∀ x : CappedInterior U, S.F_self x.1 = b →
      ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (hlow : ∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
      a ≤ S.F_self x.1 → S.F_self x.1 ≤ b → (S.critIdx x).1 ≤ 2)
    (hgerm : ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
      |S.r_sm p.1-r₀| ≤ R+4 → a ≤ S.F_self p.1 → S.F_self p.1 ≤ b →
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
        φ.symm 0 = p ∧ 0 < ρ ∧ Metric.closedBall (0:Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0:Euc5) ρ,
          chartVec φ S.X_self.toFun y = morseGrad2 (S.critIdx p).1 y)) :
    let M := CappedInterior U
    let F : M → ℝ := S.F_self ∘ Subtype.val
    let r : M → ℝ := S.r_sm ∘ Subtype.val
    let B := {x : M | |r x-r₀| ≤ R ∧ a ≤ F x ∧ F x ≤ b}
    let K := {x : M | |r x-r₀| ≤ R+4 ∧ a ≤ F x ∧ F x ≤ b}
    ∃ (Y : SmoothVectorField 5 M) (Φ : ℝ → M → M) (G Z : Set M)
      (τ : G → ℝ),
      IsOpen G ∧ IsClosed Z ∧ IsSmooth2DTrace5D Z ∧ Z = B \ G ∧
      (∀ x ∈ K, Y.toFun x = S.X_self.toFun x) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s+t) x) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓘(ℝ,Euc5))) (𝓘(ℝ,Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      Continuous τ ∧ (∀ x, F (Φ (τ x) x.1) = b) ∧
      (∀ x : G, ∀ t : ℝ, F (Φ t x.1) = b → t = τ x) ∧
      (∀ x : G, x.1 ∈ B → 0 ≤ τ x ∧
        (∀ t ∈ Set.Icc 0 (τ x), Φ t x.1 ∈ K) ∧
        |r (Φ (τ x) x.1)-r x.1| ≤ 4)
```

### BKKPR20_Step1_W2TradeHeightSchedule5D.lean

```lean
theorem w2_spread_of_finite_height_partition
    (N : ℕ) (c : ℕ → ℝ) (hmono : Monotone c)
    {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D)
    (f r : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hfm : MonotoneOn f (Icc a b))
    (ha : c 0 ≤ f a) (hb : f b ≤ c (N+1))
    (hpiece : ∀ j < N+1, ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      c j ≤ f s → f t ≤ c (j+1) → |r t-r s| ≤ D) :
    |r b-r a| ≤ (N+1:ℝ)*D

theorem w2_spread_of_gap_isolated_blocks_on_curve
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} (hr_cont : Continuous r_sm)
    {X_old X_new : SmoothVectorField 5 M} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hXold_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → M),
      IsPosCollinearCurve X_old γ a b → |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {K : ℕ → Set M} {A B : ℕ → ℝ}
    (hAB_le : ∀ m, A m ≤ B m)
    (hAB_width : ∀ m, B m - A m ≤ L)
    (hAB_gap : ∀ m, B m + R < A (m + 1))
    (hK_sub : ∀ m, ∀ w ∈ K m, A m < r_sm w ∧ r_sm w < B m)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve X_new γ a b)
    (hX_out : ∀ t ∈ Set.Ioo a b, (∀ m : ℕ, γ t ∉ K m) → X_new.toFun (γ t) = X_old.toFun (γ t)) :
    |r_sm (γ b) - r_sm (γ a)| ≤ L + 2 * R

theorem w2_spread_of_height_scheduled_gap_blocks
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 5) M]
    [IsManifold (𝓘(ℝ,Euc 5)) ∞ M]
    {r F : M → ℝ} (hr : Continuous r)
    (hF : ContMDiff (𝓘(ℝ,Euc 5)) 𝓘(ℝ,ℝ) ∞ F)
    {X Y : SmoothVectorField 5 M} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hY : ∀ x, 0 ≤ Y.lieDeriv F x)
    (hX : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (N : ℕ) (c : ℕ → ℝ) (hc : Monotone c)
    (hbounds : ∀ x : M, c 0 ≤ F x ∧ F x ≤ c (N+1))
    (K : ℕ → ℕ → Set M) (A B : ℕ → ℕ → ℝ)
    (hAB : ∀ j m, A j m ≤ B j m)
    (hwidth : ∀ j m, B j m-A j m ≤ L)
    (hgap : ∀ j m, B j m+R < A j (m+1))
    (hK : ∀ j m x, x ∈ K j m → A j m < r x ∧ r x < B j m)
    (hYout : ∀ j < N+1, ∀ x : M, c j ≤ F x → F x ≤ c (j+1) →
      (∀ m : ℕ, x ∉ K j m) → Y.toFun x = X.toFun x) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      |r (γ b)-r (γ a)| ≤ (N+1:ℝ)*(L+2*R)
```

### BKKPR20_Step1_W2TradeIteration5D.lean

```lean
theorem w2_trade_wallTrapped_from_local_moves
    (S₀ : WallTrappedSelfIndexedStructure hU D eU δ)
    (C₀ : CappedBoundaryCollarData5D S₀)
    (hd₀ : W2LocalDistinctCriticalHeights5D S₀)
    (hcap₀ : W2CapFreeSlabs5D S₀)
    (hNo₀ : W2No05 S₀.toBoundedSpread)
    (hEnd₀ : HasControlledEndPaths5D S₀.toBoundedSpread 1)
    (d : ℝ)
    (hlocal : ∀ (S : WallTrappedSelfIndexedStructure hU D eU δ)
      (C : CappedBoundaryCollarData5D S), W2LocalDistinctCriticalHeights5D S →
      W2CapFreeSlabs5D S → W2No05 S.toBoundedSpread →
      HasControlledEndPaths5D S.toBoundedSpread 1 →
      ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        ((S.critIdx p).1 = 1 ∨ (S.critIdx p).1 = 4) →
      ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
        (K : Set (CappedInterior U)),
        IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
        T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ T.δ_wall = S.δ_wall ∧
        W2LocalDistinctCriticalHeights5D T ∧
        (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
        W2No05 T.toBoundedSpread ∧
        (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
          ((T.critIdx x).1 = 1 ∨ (T.critIdx x).1 = 4) →
          IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ S.critIdx x = T.critIdx x) ∧
        (¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∨
          ((T.critIdx p).1 ≠ 1 ∧ (T.critIdx p).1 ≠ 4))) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      W2Pure23 T.toBoundedSpread

theorem w2_wallTrappedOneFourTrade_of_moves
    (d₁ d₄ : ℝ) (h₁ : W2WallTrappedTradeMove5D 1 d₁)
    (h₄ : W2WallTrappedTradeMove5D 4 d₄) :
    W2WallTrappedOneFourTrade5D
```

### BKKPR20_Step1_W2TradeLeveledStatement5D.lean

```lean
theorem w2_leveledTrade_of_already_pure23
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (hPure : W2Pure23 S.toBoundedSpread) (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C'

theorem bkkpr20Step1BObligation5D_v2_of_leveledTrade
    (hTrade : W2PreparedLeveledTrade5D)
    (hLevel : W2WallTrappedSameLevel5D_A1) : BKKPR20Step1BObligation5D_v2
```

### BKKPR20_Step1_W2TradeLimit5D.lean

```lean
theorem exists_w2_wallTrapped_trade_limit
    (S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D (S 0))
    (K : ℕ → Set (CappedInterior U))
    (hK : ∀ n, IsCompact (K n))
    (hlf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n))
    (hW : ∀ n, (S n).Wctrl = (S 0).Wctrl)
    (hr : ∀ n, (S n).r_sm = (S 0).r_sm)
    (hcut : ∀ n, (S n).slabCut = (S 0).slabCut)
    (hwall : ∀ n, (S n).δ_wall = (S 0).δ_wall)
    (hDistinct : ∀ n, W2LocalDistinctCriticalHeights5D (S n))
    (hF : ∀ n x, x ∉ K n → (S (n+1)).F_self x.1 = (S n).F_self x.1)
    (hX : ∀ n x, x ∉ K n → (S (n+1)).X_self.toFun x = (S n).X_self.toFun x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = (S 0).Wctrl ∧ T.r_sm = (S 0).r_sm ∧ T.slabCut = (S 0).slabCut ∧
      T.δ_wall = (S 0).δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x : CappedInterior U, ∃ N : ℕ, ∀ n ≥ N,
        (IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
          IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) ∧
        (IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → T.critIdx x = (S n).critIdx x)) ∧
      (∀ x, (∀ n, x ∉ K n) → T.F_self x.1 = (S 0).F_self x.1 ∧
        T.X_self.toFun x = (S 0).X_self.toFun x)
```

### BKKPR20_Step1_W2TradeMiddleHomotopy5D.lean

```lean
theorem w2TradeCircleParam_periodic (θ : ℝ) :
    w2TradeCircleParam (θ+2*Real.pi) = w2TradeCircleParam θ

theorem w2TradeCircleParam_continuous : Continuous w2TradeCircleParam

theorem w2_trade_homotopy_of_discs
    {M : Type} [TopologicalSpace M]
    (D₀ D₁ : C(ClosedD2,M))
    (hcenter : D₀ ⟨0,Metric.mem_closedBall_self zero_le_one⟩ =
      D₁ ⟨0,Metric.mem_closedBall_self zero_le_one⟩) :
    ∃ H : ℝ × ℝ → M, Continuous H ∧
      (∀ t θ, H (t,θ+2*Real.pi) = H (t,θ)) ∧
      (∀ t ≤ 0, ∀ θ, H (t,θ) = D₀ (boundaryS1ToD2 (w2TradeCircleParam θ))) ∧
      (∀ t, 1 ≤ t → ∀ θ, H (t,θ) = D₁ (boundaryS1ToD2 (w2TradeCircleParam θ))) ∧
      ∀ t θ, H (t,θ) ∈ Set.range D₀ ∪ Set.range D₁

theorem w2_trade_middleLevel_disc_radius
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (γ : C(BoundaryS1,S.intermediateLevel 2)) (a d : ℝ)
    (hγ : ∀ z, |S.r_sm (γ z).1.1-a| ≤ d) :
    ∃ G : C(ClosedD2,S.intermediateLevel 2),
      (∀ z : BoundaryS1,G (boundaryS1ToD2 z) = γ z) ∧
      ∀ x, |S.r_sm (G x).1.1-a| < d+43/8
```

### BKKPR20_Step1_W2TradeNoCrossingSpread5D.lean

```lean
theorem w2_curve_hits_atMostOne_no_crossing_support
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {X Y : SmoothVectorField 5 M}
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsPosCollinearCurve Y γ a b)
    (hYout : ∀ t ∈ Set.Ioo a b, (∀ i, γ t ∉ K i) → Y.toFun (γ t) = X.toFun (γ t))
    (hNoCross : ∀ i j, i ≠ j → ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      IsPosCollinearCurve X γ s t → γ s ∈ K i → γ t ∈ K j → False) :
    ∀ i j s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      γ s ∈ K i → γ t ∈ K j → i = j

theorem w2_spread_of_no_crossing_supports_on_curve
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    (r : M → ℝ) {X Y : SmoothVectorField 5 M} {d R : ℝ}
    (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hdiam : ∀ i x y, x ∈ K i → y ∈ K i → |r y-r x| ≤ d)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve Y γ a b)
    (hYout : ∀ t ∈ Set.Ioo a b, (∀ i, γ t ∉ K i) → Y.toFun (γ t) = X.toFun (γ t))
    (hNoCross : ∀ i j, i ≠ j → ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      IsPosCollinearCurve X γ s t → γ s ∈ K i → γ t ∈ K j → False) :
    |r (γ b)-r (γ a)| ≤ d+2*R

theorem w2_spread_of_no_crossing_supports
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    (r : M → ℝ) {X Y : SmoothVectorField 5 M} {d R : ℝ}
    (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (hlf : LocallyFinite K) (hdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hdiam : ∀ i x y, x ∈ K i → y ∈ K i → |r y-r x| ≤ d)
    (hYout : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hNoCross : ∀ i j, i ≠ j → ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve X γ a b → γ a ∈ K i → γ b ∈ K j → False) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      |r (γ b)-r (γ a)| ≤ d+2*R
```

### BKKPR20_Step1_W2TradePairHeight5D.lean

```lean
theorem w2_exists_general_pair_height_normalization
    {a b x y u v : ℝ} (hax : a < x) (hxy : x < y) (hyb : y < b)
    (hau : a < u) (huv : u < v) (hvb : v < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ a ∨ b ≤ t → φ t=t) ∧
      φ x = u ∧ φ y = v ∧
      φ =ᶠ[𝓝 x] (fun t => t+(u-x)) ∧ φ =ᶠ[𝓝 y] (fun t => t+(v-y))

theorem w2_raw_trade_reparam_pair_in_tube_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ f)
    (hMorse : IsMorse 5 f) (X : SmoothVectorField 5 M)
    (hXnn : ∀ w, 0 ≤ X.lieDeriv f w)
    (hXpos : ∀ w, 0 < X.lieDeriv f w ↔ ¬ IsCriticalPt 5 f w)
    (p q : M) (hp : IsCriticalPt 5 f p) (hq : IsCriticalPt 5 f q)
    {a b u v : ℝ} (hap : a < f p) (hpq : f p < f q) (hqb : f q < b)
    (hau : a < u) (huv : u < v) (hvb : v < b)
    {K : Set M} (hK : IsCompact K)
    (hcritK : ∀ w ∈ K, IsCriticalPt 5 f w → w=p ∨ w=q)
    (ρ : M → ℝ) (hρ : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ ρ)
    (hρmem : ∀ w, ρ w ∈ Icc 0 1) (hρvan : ∀ w ∉ K, ρ w=0)
    (hρp : ρ =ᶠ[𝓝 p] fun _ => 1) (hρq : ρ =ᶠ[𝓝 q] fun _ => 1)
    (hρinv : ∀ w ∈ K, f w ∈ Ioo a b → X.lieDeriv ρ w=0) :
    ∃ g : M → ℝ, ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g ∧ IsMorse 5 g ∧
      (∀ w ∉ K, g w=f w) ∧ g p=u ∧ g q=v ∧
      (g =ᶠ[𝓝 p] fun w => f w+(u-f p)) ∧
      (g =ᶠ[𝓝 q] fun w => f w+(v-f q)) ∧
      (∀ w, IsCriticalPt 5 g w ↔ IsCriticalPt 5 f w) ∧
      (∀ w, IsCriticalPt 5 f w → w≠p → w≠q → g=ᶠ[𝓝 w] f) ∧
      (∀ w,0≤X.lieDeriv g w) ∧
      (∀ w,0<X.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) ∧
      (∀ w,f w∉Ioo a b → g w=f w)
```

### BKKPR20_Step1_W2TradeRadialSchedule5D.lean

```lean
theorem exists_w2_trade_radial_block_schedule
    {M ι : Type*} [TopologicalSpace M]
    (r : M → ℝ) (hr : Continuous r) (a : ι → ℝ)
    (ha : ∀ i, -1 ≤ a i)
    (hfin : ∀ s : ℝ, {i : ι | a i ≤ s}.Finite)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i))
    (d R : ℝ) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hKrad : ∀ i x, x ∈ K i → |r x - a i| ≤ d)
    {lo hi : ℝ} (hheight : lo < hi) :
    ∃ (N : ℕ) (block : ι → ℕ) (color : ι → Fin (N+1)) (row : ι → ℕ)
      (G : ℕ → ℕ → Set M) (A B : ℕ → ℕ → ℝ) (c : ℕ → ℝ),
      (∀ i, block i = (N+1) * row i + (color i).1 ∧
        (block i : ℝ) - 1 ≤ a i ∧ a i < (block i : ℝ)) ∧
      (∀ j m : ℕ, {i : ι | (color i).1 = j ∧ row i = m}.Finite) ∧
      (∀ j m : ℕ, G j m = ⋃ i ∈ {i : ι | (color i).1 = j ∧ row i = m}, K i) ∧
      (∀ i, K i ⊆ G (color i).1 (row i)) ∧
      (∀ j m : ℕ, IsCompact (G j m)) ∧
      LocallyFinite (fun p : ℕ × ℕ => G p.1 p.2) ∧
      (∀ j m : ℕ, A j m ≤ B j m) ∧
      (∀ j m : ℕ, B j m - A j m ≤ 2*d + 3) ∧
      (∀ j m : ℕ, B j m + R < A j (m+1)) ∧
      (∀ j m x, x ∈ G j m → A j m < r x ∧ r x < B j m) ∧
      Monotone c ∧ c 0 = lo ∧ c (N+1) = hi ∧ ∀ j : ℕ, c j < c (j+1)

theorem w2_exists_disjoint_height_boxes_of_finite
    {ι : Type*} (I : Set ι) (hf : I.Finite) {a b : ℝ} (hab : a < b) :
    ∃ l u : I → ℝ, (∀ i, a < l i ∧ l i < u i ∧ u i < b) ∧
      Pairwise (fun i j => Disjoint (Set.Icc (l i) (u i)) (Set.Icc (l j) (u j)))

theorem w2_trade_critical_anchors_finite
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} {ι : Type*}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (p : ι → CappedInterior U) (hp : Function.Injective p)
    (hCrit : ∀ i, IsCriticalPt 5 (S.F_self ∘ Subtype.val) (p i)) :
    (∀ i, -1 ≤ S.r_sm (p i).1) ∧
      (∀ s : ℝ, {i : ι | S.r_sm (p i).1 ≤ s}.Finite)
```

### BKKPR20_Step1_W2TradeWallObstruction5D.lean

```lean
theorem w2_wallTrapped_bottom_color_extends_of_no1
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    {n R : ℕ} (heven : Even (n+R))
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (hno1 : ∀ x : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) x →
      x.1 ∈ slabWindow S n R → (S.critIdx x).1 ≠ 1)
    (Q : Set {x : P // cappedBottom U x ∈ slabWindow S n R}) (hQ : IsClopen Q) :
    ∃ E : Set (slabWindow S n R), IsClopen E ∧
      ∀ (x : P) (hx : cappedBottom U x ∈ slabWindow S n R),
        (⟨cappedBottom U x,hx⟩ : slabWindow S n R) ∈ E ↔
        (⟨x,hx⟩ : {x : P // cappedBottom U x ∈ slabWindow S n R}) ∈ Q

theorem w2_no_pure23_same_walls_of_merging_bottom_colors
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {n R : ℕ} (heven : Even (n+R))
    (p : CappedInterior U) (hp : p.1 ∈ slabWindow S n R)
    (Q : Set {x : P // cappedBottom U x ∈ slabWindow S n R}) (hQ : IsClopen Q)
    (x y : {x : P // cappedBottom U x ∈ slabWindow S n R}) (hx : x ∈ Q) (hy : y ∉ Q)
    (hjoin : (⟨cappedBottom U y.1,y.2⟩ : slabWindow S n R) ∈
      connectedComponent (⟨cappedBottom U x.1,x.2⟩ : slabWindow S n R)) :
    ¬ ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ W2Pure23 T.toBoundedSpread
```

