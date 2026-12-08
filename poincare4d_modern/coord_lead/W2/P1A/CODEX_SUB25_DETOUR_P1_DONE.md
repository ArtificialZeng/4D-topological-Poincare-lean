# OBSTRUCTION_VERIFIED — CODEX_SUB25_DETOUR_P1 (Case A, pure signed −w₂ detour)

**Status: Stage 1 delivered; Stage 2 not authorized by the sprint's conditional gate.**
The full-radius `V0CanonicalInv2V3` is untouched. `Extra05ESub25_FingerShellBodies`
has **not** been closed; do not decrement Sub2.5's `k=3` on this report.

## Exact scope and result

The new theorem
`Poincare4DModern.Core.cdx25p1_caseA_shell_straddles_fixed_bFiber`
proves a genuine geometric obstruction for the proposed **pure negative second
attaching-coordinate motion**, with the other attaching coordinates fixed,
of a Case-A (`isB = false`) `s2bShellPinched` shell crossing.

For a parallel Stage-1 torus satisfying `SwarmOblig2BStage1KindClear`, and
admissible shell parameters with a chosen exterior agreement collar strictly
larger than `ε_s`, the theorem constructs actual model data
`u, w₀, t, z` with

- `‖u‖ = 1`, `|w₀| ≤ 1/2`, `-8*α < t`, `|t| ≤ 1/2`;
- `z ∈ modelPuncturedTorus4D` and
  `1 < ‖torusThickInvTheta z-torusBaseE0‖² + ‖torusThickInvPhi z-torusBaseE0‖²`
  (strictly away from the local neck-replacement region);
- the actual unbumped shell map at `z` equals the lifted B-fiber point at `t`;
- the **same** B-fiber point at coordinate `-8*α` belongs to the literal
  `(S1.T k).stage.toThickened.thickening`.

For **every** continuous real path `f` on `[0,1]` starting at `t` and ending
at `f 1 ≤ t`, the theorem gives a disjunction:

1. the corresponding fixed-fiber trajectory meets the actual Stage-1
   thickening at some time in `[0,1]`; or
2. its final point still belongs to
   `Set.range (preparedCapBoundary (Qv.Q.transverseSurface m)
   (extra05_capBIdx Qv m)).map` — the **full** B attaching region, not a thinned one.

This blocks a one-coordinate negative angular bump supported away from the
Stage-1 thickening, regardless of smoothness or displacement budget.
A smooth flow moving solely along the second attaching coordinate and
fixing Stage 1 is a special case. This is incompatible with the proposed
simultaneous avoidance of Stage 1 and full B-cap clearance. The Stage-1
thickening is an obstacle in the kept body interface: `htor_lower` for
the own Stage-1 thickening and `hBody_clear_ext` for foreign Stage-1
thickenings. Additional obstacle restrictions cannot remove this conflict.

**Scope limitation (important):** this does not prove nonexistence of
arbitrary V3-compliant bodies, arbitrary 4D isotopies, or detours changing
the radial coordinates or the other attaching coordinates. Nor does it
assert that the Case-A shell occurs in every puncture selection. It rules
out the stated pure signed fixed-fiber detour when such a shell is present,
not all possible alternative shell constructions. No invariant weakening
is proposed.

## Why the obstruction is new (actual opposite-side Case-A crossing)

The negative-normal IVT root is taken with
`v_f = (1+ε_s) • rotAngle2D (-ψ) torusBaseE0`,
`π/2 < ψ < π`. It satisfies
`v_f 0 * stripDeriv (v_f 1) = -1`, `v_f 1 < 0`, and
`v_f 0 ≤ -1/2`. Strict monotonicity of `stripAngle` gives
`stripAngle (v_f 1) < 0`. Hence
`t = -8*(α+ρ*stripAngle (v_f 1)) > -8*α`.
At both this exterior crossing and the fixed Stage-1 point with
normal coordinate `-torusBaseE0`, the theta pinch scale is exactly `ρ`
and the phi pinch scale is exactly 1. Their first attaching coordinate
and circle coordinate coincide. IVT forces a downward trajectory which
tries to leave the full attaching disc to pass through the fixed
Stage-1 point.

The theorem uses the exact frozen `swarmParTorusMap`,
`s2bShellPinched`, `hLift.basisB_map_eq` and Stage-1 thickening identity,
rather than a schematic meridian picture or a presumed crossing.

### Collar-premise audit

The older frozen `s2b_obstruction16_shellPinched_hits_bB` has a
universal `hExt_lt` premise: the positive `ε_s` must be smaller than
**every** positive valid exterior agreement collar radius. This is
inconsistent with `V0Stage1ExtClear` and `ε_s > 0`, because any smaller
positive radius is again a valid agreement collar. The newly compiled
`cdx25p1_no_uniform_positive_collar_margin` proves this abstract
shrink-stability obstruction. It applies directly to the old premise.

The new geometric theorem does **not** use that contradictory premise:
it asks for one agreement radius `ε_ext > ε_s`. This is the ordinary
nonvacuous small-shell condition: first select a positive collar from
`V0Stage1ExtClear`, then choose the shell radius smaller than that
selected collar. No frozen file has been altered.

## Strict budget

`cdx25p1_full_bB_subset_chart` certifies the full unthinned B attaching
region lies in the actual corner-chart image, via the lifted model
thickening's radius-2 bound and the chart's radius-4 inclusion.

`cdx25p1_corner_chart_budget_v4` proves that **any** subset of this
corner-chart image has strict `HasControlDiameter` at both
`stage4TwoRoundEta_v4 η_fill` and the literal frozen handoff branch radius
`SwarmV5.swarmGuidePieceRadius η_fill`. Therefore the identified conflict
is geometric, not a control-radius shortage. This does not certify an
obstacle-free larger support or global body diameter after modifying a
shell outside this chart.

## Build and evidence

New module (only Lean source written):
`Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D`

File:
`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D.lean`

SHA256: `eba12041b9ef721b0a763c60ee442b1f86549521c032f815d65941ad73160c45`.

Mandatory queued build command (Lean 4.35.0):

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D
```

- Final build: **exit 0**, `Build completed successfully (4148 jobs).`
- Target freshly built in 78 seconds, **zero target warnings**.
- Lake replayed 1,232 warning lines from imported modules (pre-existing
  dependency diagnostics, including module-system warnings). These
  imports are read-only for this lane; the overall raw Lake output is not
  warning-free. No warning was silenced in the source.
- Independent direct queued target check also returned **exit 0, zero
  warnings in the complete output**, and exactly the nine axiom-print
  results below:
  `zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake env lean Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D.lean`.
  This check does not replay cached dependency build logs.
- All nine public theorems print exactly the three permitted standard
  axioms. A comment-stripped source token scan found zero prohibited
  declaration/proof constructs; nine public theorem declarations and
  nine axiom-print commands.

Verbatim theorem-level output (preserving multiline axiom lists):

```text
'Poincare4DModern.Core.cdx25p1_downward_fiber_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_no_uniform_positive_collar_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_negative_strip_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_bFiber_mem_full_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_par_map_at_negative_chord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_shell_straddles_fixed_bFiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_full_bB_subset_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_corner_chart_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_corner_chart_budget_v4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Handoff

**OBSTRUCTION_VERIFIED for the pure −w₂ detour.** The Stage 2 conditional
trigger is not met: no `Cdx25P1_02_CloseFingerShellBodies4D.lean` was created,
and the auto-chain is not triggered. Keep `V0CanonicalInv2V3` frozen.
Any future proof of the body-family obligation must use a geometrically
different modification that avoids the witnessed crossing obstruction
while retaining all literal V3 clearances. No other lane's source or
coordination state file was edited.

## Revalidation (2026-12-08, current sprint)

The existing Stage-1 source and its obstruction were independently rechecked
in the current repository, without changing the Lean source or any frozen
file. The SHA256 above is unchanged. The mandated queued single-target
`lake build` returned exit 0 and `Build completed successfully (4148 jobs).`
It replayed dependency diagnostics, but no warning was attributed to the
Cdx25P1 target. A new queued direct target check (`lake env lean`, command
above) returned exit 0, **zero warnings** and precisely the nine verbatim
axiom lists recorded above. A fresh nested-comment-aware source scan found
zero banned tokens, nine public theorems and nine corresponding
`#print axioms` commands.

The obstruction applies to a continuous pure signed fixed-fiber detour
that avoids the fixed Stage-1 thickening throughout the motion (in
particular a smooth supported flow fixing Stage 1). It does not exclude
a different shell construction or a motion which leaves that fiber.
The exterior-agreement collar margin and Case-A hypothesis are essential
to the stated theorem; they are not inferred for every arbitrary body.

**OBSTRUCTION_VERIFIED (revalidated)**. The Stage-2 and auto-chain
conditions remain unmet. `Extra05ESub25_FingerShellBodies` remains open;
Sub2.5 stays at `k = 3`. No alteration of `V0CanonicalInv2V3` or any other
lane is warranted.

---

# RETARGETED P2/P3 SPRINT — OBSTRUCTION18AB_CRITERION_VERIFIED

**Disposition (2026-12-08, GMT+8): four new modules, 29 audited declarations;
conditional obstruction certificates and an exact ChildA-to-ChildB transfer.
Neither universal factory is unconditionally closed or unconditionally
refuted. Keep Sub2.5 at `k = 3`.** The accepted Stage-1 result was not
revalidated or edited for this retargeting. The literal `Inv2 =
V0CanonicalInv2V3`, all frozen statements, and other lanes' source remain
untouched.

## A. New exact obstruction 18AB: the unrestricted Body quantifier

For EVERY abstract `Body : Extra05ESub25BodyData G`, including every
punctured branch, `cdx25p1_swapBody Body` is another inhabitant of the
**same frozen input type**. It is obtained from the existing
`torusSwapAB4D` of BKKPR17_18ContractionAndPushOff4D by precomposition
of each torus chart, not by ambient movement of any carrier.
The seam homeomorphism is composed with `torusPuncturedBdrySwap`.
The proof checks smoothness, regular derivative, injectivity, seam glue
and seam-open agreement, and all exact body clearances, including full
unthinned `hOpenBody_clear_bB`. In particular:

- `bodyEnv`, genus, target labels and star-union envelopes are preserved;
- the full framed boundary `bA` becomes the original `bB` and vice versa;
- all cross-branch disjointness and carrier clearance are unchanged.

This produces a new, stronger necessary consequence of the **literal**
`Extra05ESub25_ChildACapFactory`:
`cdx25p1_childAFactory_forces_both_bases` proves that, for each admissible
input Body and each puncture, **both** attaching regions must lie in the
same opposite Round-1 cap framing:

```
range ((Body.branch x).bA j).map ∪ range ((Body.branch x).bB j).map ⊆
  if y.2.1.isRight then range (sep.M_A1 l).disc.framing
  else range (sep.M_B1 l).disc.framing
```

Here `y := (Body.branch x).target j` and
`l := r2bChildATargetLabel sep y`. The existing R2B_09A obstruction 18
only tests the original A boundary. The new argument also tests the
original B boundary, using the admissible swapped body and the exact
same factory premises (including the original Sel).

`cdx25p1_obstruction18B_swapped_childA_empty` certifies emptiness of the
swapped ChildA data if a B-boundary point lies outside the prescribed
opposite cap. `cdx25p1_childAFactory_obstruction18AB` lifts violation of
the two-basis containment condition at any actual admissible input to
`¬ Extra05ESub25_ChildACapFactory`.

**Scope:** no admissible full Body with a violating point has been
constructed in this lane. These are compiled obstruction criteria, not a
global counterexample to P2. In particular, they do not establish any
obstruction to a body-local construction of the literal frozen V3
handoff using a *chosen* shell geometry. A proof for bodies with
`R2BSub25ChildAShellSpec` cannot simply discharge the unrestricted
`∀ Body` quantifier of the old factory.

## B. Conditional exact ChildB package by transporting ChildA

`cdx25p1_childB_of_swapped_childA` transports `CA` from
`cdx25p1_swapBody Body` to the original B boundary by equality of the
entire framed boundary. The cap framing, core, double-point set, and
extended core map are unchanged. Thus all finite-hit, signed pairing,
transversality, inner-hit, open-body/stage1/ext avoidance, cap-boundary
and neck/slab clearance fields transfer exactly. It constructs all fields
of the literal `Extra05ESub25ChildBData Body`, including the envelope,
under the indicated additional diameter condition.

For a B-target (`y.2.1.isRight = false`, Case A), choose
`m_dual = l`, `merTube = C_ball = (Qv.Q.cornerChart l).chart.imgBall`,
and `S_dual = C_ball ∪ range (sep.M_B1 l).disc.framing`.
The compiled `s31c_sub25_cball_props` gives the chart diameter and the
nonempty meeting set. The swapped A-cap framing is wholly in MB1 by
`hSub_Mcap`. Hence **no additional envelope premise is necessary in this
case**. The exact theorem
`cdx25p1_childB_of_childAFactory_all_B_targets` consumes the literal
P2 factory and an all-B-target Body and returns literal ChildB data.

For an A-target (`y.2.1.isRight = true`, Case B), the same proof works
if the target MA1 framing satisfies the native meridian envelope bound
`HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)`. Choose
`merTube = range (sep.M_A1 l).disc.framing`, with the same
`C_ball` and `S_dual`; the outer collar identity supplies the
required intersection. This yields
`cdx25p1_childB_of_childAFactory_and_MA_budget`.
The new strict inequality theorem
`cdx25p1_merTube_radius_lt_sep_radius` proves pointwise that
`stage4TwoRoundEta_v4 η_fill t < extra05_r1WhitRadius η_fill t`.
Thus the frozen `sep.hMA1_small` at the latter radius cannot supply
the additional former-radius condition by monotonicity.

This is a genuinely verified conditional reduction; it is neither
unconditional P3 closure nor a construction of the intended dual-sphere
meridian tubes for arbitrary A-target bodies.

## C. New core-room topological obstruction certificates

Define the common open-core obstacle as the union of all Stage-1
thickenings, all actual Stage-2 body carriers and the branch's
`v5cStage1ExtObstacle`. Every candidate child's full core must be in
the complement of this union **or in its own prescribed attaching
region**. (This is a necessary-room overapproximation; other
clearances may restrict it further.) ChildA also has the mandatory
intersection with the prescribed opposite cap framing.

`cdx25p1_no_cap_core_of_S1_projection` proves from the repository's
`DiffTop.no_retraction_stdDisk` that a continuous projection from a
candidate room to `BoundaryS1), restricting to the identity on its
zero-normal attaching circle, makes even an immersed cap impossible.
A disk core would compose with the projection to violate the
no-retraction theorem.

- `cdx25p1_childA_empty_of_coreRoom_projection`: local A-data emptiness
  under a projection certificate on a superset of the allowed
  opposite-cap core room.
- `cdx25p1_childB_empty_of_coreRoom_projection`: local B-data emptiness
  under a projection certificate on the common B-core room.
- `cdx25p1_childBFactory_obstruction_of_coreRoom_projection`: lifts the
  second certificate at a genuine admissible input to the exact
  `¬ Extra05ESub25_ChildBCapFactory`.

No such projection on the actual global room has been exhibited. A
winding argument confined to a planar slice cannot be used as one,
since a candidate cap can leave the slice.

## D. Remaining critical path and handoff

- R2B_08A's compiled central-slice pairing transfer supplies the
  pairing fields **after** producing the appropriate taper; it does
  not construct caps for arbitrary abstract Body. R2B_09A's
  `r2b_sub25_childA_of_pieces` uses a concrete shell specification and
  two still-supplied pieces.
- S31C_04B0's `s31c_sub25_childB_of_pieces` likewise needs its
  concrete shell specification, own-base probe, dual sphere piece
  and tube piece. The original abstract Body argument does not
  supply them.
- S2B_04B2C2's compiled `S2BGlobalBodyData` records
  `hBody_clear_thinB`, not the literal full-radius V3 body-clearance
  condition. The OAI locally-finite pasting engines can paste local
  supported diffeomorphisms once those exist; they do not supply the
  missing cap shape or its clearance corridor.
- The 19:07Z read-only SWARM_STATE snapshot already recognizes
  Cdx25P1's swap-interface audit and assigns concrete-body direct
  assembly to `CLI_F3_SUB25_DIRECT_SEAL`. Other lanes own the
  concrete detoured bodies, model taper and sphere/tube. No
  overlapping construction or edit was made.
- No unconditional proof of P2 or P3, and no fully admissible
  counterexample witness to either factory, has been obtained;
  do not register closure, decrement k, or infer a refutation of
  Inv2 from this report.

## E. Build and evidence (retargeted modules only)

Final queued single-target `lake build` audit (Lean 4.35.0), and
independent queued direct checks (`lake env lean` on each new source):

| Exclusive module suffix | SHA256 | Lake exit / jobs | Target warnings | Direct exit / warnings | Axiom prints |
|---|---|---:|---:|---:|---:|
| `Cdx25P1_02_ChildBasisSwap4D` | `632626a9040ea0e02a77bd47895076fddda02107855cdbeb2cf538b2c7ac5935` | 0 / 4167 | 0 | 0 / 0 | 9 |
| `Cdx25P1_03_ChildAObstructionAndChildBTransfer4D` | `db59f136272791492d46c17f4b45a8303144a06aa43fda1eb68f8d52884f78c8` | 0 / 4168 | 0 | 0 / 0 | 8 |
| `Cdx25P1_04_ChildFactoriesExactConsequences4D` | `6b3b57e2c180dd14f554bb73d88ecb0296c4fc301e1b4f5978c077c39d1da4ca` | 0 / 4169 | 0 | 0 / 0 | 5 |
| `Cdx25P1_05_ChildCoreRoomObstructions4D` | `42ce73fadd753ef478b68dfd7a9e59ae1ad12e7eeb283dc3896ec1a08fca7e1a` | 0 / 4170 | 0 | 0 / 0 | 7 |

Prefix: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_`.
Every raw Lake log replayed 1,233 pre-existing dependency-warning lines,
but zero target warnings. Direct target checks produced zero warnings
in the complete output. No warning suppression was added. Whole-source
token scans for all four new files returned zero matches of the eight
forbidden tokens. The new modules are not an independent Claude gate.
All `#print axioms` outputs were exactly the three allowed standard axioms.

Commands (using a single module or file per invocation):

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake env lean Poincare4DModern/Core/<Mod>.lean
```

Verbatim independent direct target axiom outputs, grouped by module:

### 02 — ChildBasisSwap4D

```text
'Poincare4DModern.Core.cdx25p1_swapPunctured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBranch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBranch_bodyEnv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBranch_genus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBranch_bA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBranch_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBranch_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapBody' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 03 — ChildAObstructionAndChildBTransfer4D

```text
'Poincare4DModern.Core.cdx25p1_rebaseCap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_rebaseCap_framing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_rebaseCap_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_rebaseCap_doublePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_rebaseCap_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_swapped_childA_forces_bB_sub_Mcap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_obstruction18B_swapped_childA_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childB_of_swapped_childA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 04 — ChildFactoriesExactConsequences4D

```text
'Poincare4DModern.Core.cdx25p1_childAFactory_forces_both_bases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_obstruction18AB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childB_of_childAFactory_and_MA_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childB_of_childAFactory_all_B_targets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_merTube_radius_lt_sep_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 05 — ChildCoreRoomObstructions4D

```text
'Poincare4DModern.Core.cdx25p1_zeroAtt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_no_cap_core_of_S1_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childCoreObstacle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childCore_sub_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childB_empty_of_coreRoom_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childA_empty_of_coreRoom_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childBFactory_obstruction_of_coreRoom_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Final retarget disposition: CONDITIONAL_OBSTRUCTIONS_VERIFIED,
P2/P3 OPEN.** Formal positive reduction for the literal ChildB package
in the all-B-target case, and exact negative certificates given actual
admissible violating inputs. These are ready for independent review; do
not count either universal factory as closed.

---

# SECOND RETARGET SPRINT — OBSTRUCTION18C_VERIFIED (embedded A-branch habitability criterion)

**2026-12-08 03:31 GMT+8.** Five further exclusive-prefix modules
`Cdx25P1_06..10` have compiled. The new strongest endpoint is

`Poincare4DModern.Core.cdx25p1_childAFactory_no_embeddedA`.

For the literal factory's admissible input parameters, **ANY actual global
`Body : Extra05ESub25BodyData G` having even one embedded A-side
parallel branch** (the branch index satisfies `x.2.1.isRight = false`)
implies `¬ Extra05ESub25_ChildACapFactory`. No premise specifying a
bad shell, a violating boundary point, a detour, a projection, or a
missing clearance corridor is needed. The original Sel is not needed:
the construction generates a legal new selection via the existing
generic-selection theorem.

**This is an obstruction theorem with an explicit habitability condition,
not an unconditional refutation of P2.** No fully instantiated
admissible input having an embedded A-side branch has been exhibited in
this lane. Do not decrement the frozen Sub2.5 count or claim failure of
`V0CanonicalInv2V3`. The chosen-body joint V3 assembly may still be
proved without the excessive universal factory. Stage 1 was neither
revalidated nor modified.

## Exact proof mechanism

1. `cdx25p1_stabilizeEmbedded` uses the existing compiled
   `SwarmV5.exists_swarm_local_puncture_fill` to replace an arbitrary
   embedded cap branch by a genuine genus-one branch with the same
   attaching seam, subcarrier, and all literal post-puncture clearances.
   Its target is its **own** original parallel branch. The frozen
   `hT_sub` holds with `T_arm = range (G.C x).disc.framing` and
   the frozen `hS_small` holds with a singleton `S_shell`.
   This establishes the freedom to create a legal puncture independently
   of Sel, rather than merely postulating a bad punctured Body.
2. `cdx25p1_embedded_block_disjoint_of_core_not_mem` constructs
   a positive thin puncture block away from any closed set missing
   an open core point. Replacing just that branch by a carrier subset
   preserves global pairwise body disjointness. Thus
   `cdx25p1_childAFactory_obstruction_of_embedded_core` actually
   constructs the offending global punctured input and derives a
   contradiction with the mandatory opposite-cap containment field.
3. `cdx25p1_embedded_reaches_interior` moves the zero-normal core
   to an arbitrary point of the open four-dimensional embedded carrier,
   with smooth regular injective coordinate map
   `(u,v) ↦ (u, (1-χ(u)*‖w‖) • v + χ(u) • w)`.
   The normal coefficient is positive for `‖w‖ < 1`, the handle maps
   into itself, and the full attaching region is fixed identically.
   By density and closedness, P2 necessarily forces the **entire
   embedded framing** into the opposite Round-1 cap, including the
   whole original attaching region.
4. `cdx25p1_reframeSep` constructs a new literal separated-cap
   package by shrinking B-cap normal fibres in the inner half. This
   operation preserves the entire extended `discCoreMap4D`, all core
   values, the full outer half collar, all transverse signs and original
   filled pairings, and the exact union
   `swarmRound2ExactDualCore`. The new cap framing is a subset of the
   old one, so the original strict size bounds remain valid.
   `cdx25p1_reframeGeneric`, `cdx25p1_reframeEmbedded`,
   `cdx25p1_reframePunctured`, and `cdx25p1_reframeBody` transport
   the original data with unchanged carriers and full frozen clearances.
5. The actual A-side Stage-1 boundary is disjoint from its own
   opposite B-cap outer half collar by the exact
   `swarmParTorusMap_basisA` formula and
   `swarmModelMeridians_disjoint` in the real radius-four corner
   chart. It is disjoint from the entire opposite B core by
   `sep.hM1_clear_stage1Tor`. Therefore the opposite B-cap can be
   thinned to miss that entire attaching region while retaining all
   input fields. Applying the universal P2 to the transported input
   and the stabilization construction contradicts step 3.
   These are changes to **hypothetical data values**, not to any
   frozen definition, invariant, or target statement.

## Builds (Lean 4.35.0)

All final single-target build/check commands employ the
mandatory slot queue; no global build, clean, update, or git mutation
was performed. The five new successful module builds are:

| Exclusive module suffix | SHA256 | Lake exit / jobs | Target warnings | Direct exit / warnings | Prints |
|---|---|---:|---:|---:|---:|
| `06_EmbeddedBranchStabilization4D` | `e775748cdb10cd03aa37dc9920c89784557d6aaad8b4a8e0320986cfe81e5380` | 0 / 4171 | 0 | 0 / 0 | 1 |
| `07_EmbeddedCoreFactoryObstruction4D` | `65aa019f2c8a33d4376c2c75bfbbb6f66fc86a7538655ddf0b55598d1e8c1003` | 0 / 4172 | 0 | 0 / 0 | 5 |
| `08_EmbeddedFramingFactoryObstruction4D` | `c8d9b8855c5e95c903e680d190280a68177935884db3b6c1fa690c6b33ce304b` | 0 / 4173 | 0 | 0 / 0 | 5 |
| `09_OppositeCapReframe4D` | `08d6015dcb6cc7bbe8e7a4c588cdf782740cb368625bb570869820a8594cc93a` | 0 / 4174 | 0 | 0 / 0 | 4 |
| `10_EmbeddedAFactoryNoGo4D` | `2a7a969b5f12e44cc4d3b54a65dd6b0a6a65f0392a9924927fc0358a02a6e9c8` | 0 / 4175 | 0 | 0 / 0 | 9 |

Module prefix: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_`.
All raw Lake runs replayed 1305 pre-existing dependency warning lines,
with zero warnings attributed to the newly built target. Direct queued
`lake env lean` checks gave exit 0 and no warnings. All five whole-source
eight-forbidden-token scans returned zero matches. The checks establish
24 new audited declarations; these are not an independent Claude gate.

Verbatim direct axiom outputs:

### 06
```text
'Poincare4DModern.Core.cdx25p1_stabilizeEmbedded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 07
```text
'Poincare4DModern.Core.cdx25p1_replaceBranch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_thinEmbedded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_embedded_block_disjoint_of_core_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_obstruction_of_embedded_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_forces_embedded_open_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 08
```text
'Poincare4DModern.Core.cdx25p1_reparamEmbedded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_embedded_reaches_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_forces_embedded_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_forces_embedded_framing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_obstruction_of_embedded_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 09
```text
'Poincare4DModern.Core.cdx25p1_thinHalfCollar_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_half_thin_params' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframe_exactCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframeSep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 10
```text
'Poincare4DModern.Core.cdx25p1_reframeGeneric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframeEmbedded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframePunctured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframeBranch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframeBranch_env' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_reframeBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_parallelA_disj_B_halfCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_parallelA_disj_B_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_no_embeddedA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Handoff:** use the exact 10 endpoint if a separate lane supplies an
actual, fully admissible Body with an embedded A-side branch; that
closes the remaining habitability gap for a refutation of P2. The
empty-puncture construction `CdxUltra25_10` internally constructs an
embedded Body under explicit no-puncture and exterior-clearance premises,
but does not by itself witness nonempty actual factory inputs with an
A branch. Neither P2 nor P3 is being marked closed; the concrete
body-local assembly path remains the appropriate positive route.

## F. Independent P3 envelope obstruction (03:33 GMT+8)

The exact native-radius ChildB envelope forces a new quantitative
necessary condition, independent of any model-shell or meridian-tube
construction. In `cdx25p1_childB_envelope_near_MB1`, for **every** point
`y` of the full literal candidate `CB x j` framing, the theorem proves
existence of `z ∈ range (sep.M_B1 (D.m_dual x j)).disc.framing` with

```
dist (r y) (r z) < (41 / 20) * stage4TwoRoundEta_v4 η_fill (r y).
```

The argument uses the nonempty intersections `hMerS` and `hCM`, the
subset `hSdual_sub`, the native-radius diameters of `merTube` and
`C_ball`, and the actual 1/20-Lipschitz bound of the five-link
`chainControlRadius` in the outermost `stage4PieceRadius_A3`.
If the first link leaves the tube for the corner ball, the second
radius is at most the first radius plus 1/20 of the first link's
length. Hence 41/20, with strict inequality. This is a bound in
control space `HalfLine`, NOT an ambient metric bound.

`cdx25p1_childBFactory_obstruction_of_remote_attachment` proves
`¬ Extra05ESub25_ChildBCapFactory` at an actual admissible Body if any
of its prescribed full B attaching points has distance at least
that bound from EVERY Round-1 B-cap framing point, at every label.
It uses the exact frozen `agrees_boundary` rather than a candidate
tube or its centre. No such remote attachment witness has been
constructed. This is a conditional obstruction, not an unconditional
P3 closure or refutation.

Build: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_11_ChildBEnvelopeObstruction4D`.
SHA256 `4d84cda8d3209d6627c6bf7973b5d5e5895368a41f18c1cef056ea46545c7d23`.
Queued single-target Lake build exit 0, 4174 jobs,
zero target warnings (1305 pre-existing dependency warning lines).
Queued direct target exit 0, zero warnings; whole-source token scan
zero matches. Verbatim direct output:

```text
'Poincare4DModern.Core.cdx25p1_childB_envelope_near_MB1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childBFactory_obstruction_of_remote_attachment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Final current sprint disposition:** 6 new compiled modules (06–11),
26 new audited declaration prints; `OBSTRUCTION18C_VERIFIED` under
the explicitly identified input habitability condition, plus the
quantitative P3 native-envelope obstruction criterion. No frozen source,
other lane file, or coordination state file was edited. P2/P3 both
remain open for unconditional closure/refutation; do not decrement
Sub2.5's `k`. The concrete selected-Body V3 path remains independent
of these excessive universal-interface obstructions.

---

# THIRD RETARGET SPRINT — OBSTRUCTION18D_VERIFIED: GENUS-INDEPENDENT UNIVERSAL-FACTORY COLLAPSE

**2026-12-08 03:45 GMT+8.** New modules `Cdx25P1_12..15` compile.
The literal P2 is incompatible with **any admissible global Body on a
nonempty parallel-branch index**, not merely with an embedded A branch.
The three original universal modular factories together are equivalent
to every admissible separated-cap input having **no parallel branches**.

This is a verified structural obstruction to the unrestricted universal
factory interface. It is not an unconditional refutation of P2: a
fully instantiated admissible input with a parallel branch and a
global Body remains necessary to derive the unconditional negation.
No such witness was supplied or found in this lane. Neither the
literal P2 nor P3 has been unconditionally proved. **Do not decrement
Sub2.5's k or count the empty-index consequences as geometric closure.**
The frozen invariant and the chosen-Body route remain unchanged.

## New proof mechanism

1. `cdx25p1_addPuncture` constructs a new literal punctured branch
   from ANY existing literal punctured branch and a positive disk
   strictly separated from all its old punctures and the unit-circle
   boundary. It uses the actual retained-base regular/injective
   neighborhood and `SwarmV5.exists_swarm_local_puncture_fill`.
   The newly inserted torus lies entirely in the old retained-base
   carrier; old torus maps and seam data are preserved. Both the old
   and new seam-open conditions are checked, including exclusion of
   the closed new block at old seams and exclusion of all old holes
   at the new seam. The resulting entire carrier is a subset of the
   original. The open part is a subset of the old open-body union,
   so the full, unthinned frozen B attaching-region clearance transfers.
   The new puncture targets its own branch, choosing the original G
   framing as its arm and a singleton as its shell envelope. No extra
   headroom or new Stage-1 motion is required.

2. `cdx25p1_punctured_outer_block` produces an actual positive full-normal
   puncture block in the outer collar of ANY punctured base whenever a
   closed obstacle is disjoint from its complete attaching region.
   The proof maximizes the base radius over the compact preimage of
   the obstacle together with the finite set of old hole outer radii.
   The maximum is strictly below 1. A new disk centered along
   `torusBaseE0` above that maximum meets none of these sets.

3. `cdx25p1_childAFactory_no_puncturedA` applies the already compiled
   B-cap reframe from modules 09–10, which preserves all literal
   separated-cap and Body hypotheses. Its opposite B-cap framing is
   disjoint from the entire A-side attaching region. The previous
   two lemmas construct a new legal puncture whose full A boundary
   misses that B-cap framing. The global Body is replaced by a carrier
   subset on one branch only, preserving `bodies_pw`. The factory's
   `hSub_Mcap` must contain that entire A boundary, a contradiction.
   No pre-existing bad shell, arbitrary 4D projection, remote-point
   premise, or assumed extra clearance is needed.

4. `cdx25p1_childAFactory_no_A_branch` combines the above with the
   earlier embedded-branch obstruction, eliminating the old genus
   restriction entirely; `cdx25p1_childAFactory_forces_noPar` uses the
   actual A-side partner of any parallel branch
   (`s2bBranchOfTor ... false`). It proves the exact consequence
   `IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)`
   at every admissible Body under the literal universal P2.

## Exact P3 and P1/P2 consequences

- `cdx25p1_childBFactory_of_childAFactory :
    Extra05ESub25_ChildACapFactory → Extra05ESub25_ChildBCapFactory`.
  This is an unconditional implication between the untouched original
  propositions, not an unconditional proof of P3. The implication
  uses the empty index forced by P2. It does **not** construct a
  meridian tube on a nonempty family.

- `cdx25p1_P1_P2_force_noPar`: on every admissible separated-cap input,
  the conjunction of P1 and P2 forces the same empty parallel-branch
  index, without assuming a generic family, selection, or Body.
  The generic-family/selection theorem
  `extra05E_sub25_step1_generic_and_selection` supplies the former;
  P1 supplies a Body.
- `cdx25p1_P1_P2_incompatible_of_par`: at any such input and any actual
  parallel-branch index element, proves
  `¬ (Extra05ESub25_FingerShellBodies ∧ Extra05ESub25_ChildACapFactory)`.
- `cdx25p1_factory_triple_iff_all_separated_noPar`:
  ```lean
  (Extra05ESub25_FingerShellBodies ∧ Extra05ESub25_ChildACapFactory ∧
    Extra05ESub25_ChildBCapFactory) ↔ Cdx25p1AllSeparatedInputsNoPar
  ```
  The audit-only RHS is the exact common admissible-input quantifier
  through `sep`, ending in the empty parallel-branch index, not a
  redefinition of a frozen proposition. Reverse direction constructs
  the explicit empty Body and top-cap families. This pins down the
  logical scope of the old decomposition: universal positive proofs
  of all three would necessarily show the nonempty parallel-torus
  regime never occurs. This also explains why a proof on a concrete
  shell choice cannot be converted into the old P2.

**Recommended disposition:** the concrete selected-Body direct V3
assembly already owned by the other lanes is the appropriate positive
route. The new obstruction eliminates arbitrary-Body P2 as a viable
nonempty factory, without changing `Inv2 = V0CanonicalInv2V3`.
An actual admitted nonempty parallel input is the remaining witness
needed for unconditional refutation of the old triple (and an admitted
global Body as well for direct unconditional refutation of P2).
The source-level `Cdx25P1_11` independent P3 obstruction criterion
still requires an actual remote-attachment witness.

## Build and provenance

All four new source modules were compiled with Lean 4.35.0 using the
mandatory single-target slot queue. No Stage-1 revalidation, global
Lake operation, git mutation, frozen-file edit, or outside-prefix
source change was performed. Whole-source scans report zero
forbidden tokens. Module prefix:
`Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_`.

| Module suffix | SHA256 | Lake exit / jobs | Target warnings | Axiom prints |
|---|---|---:|---:|---:|
| `12_PuncturedBranchStabilization4D` | `0c7fc35189977a1e6b0f83cd3763de0b2e41eafe3249488e135412be6e113c26` | 0 / 4176 | 0 | 1 |
| `13_AnyABranchNoGo4D` | `6ae2b9858fdc000044db9bf74df14eff153f148fc1065d995ae62033d1977fa9` | 0 / 4177 | 0 | 4 |
| `14_UniversalFactoryCollapse4D` | `939a2ab700d24e36fe338ab3fe64923350a416b632115a9154642f814e7ff83b` | 0 / 4178 | 0 | 3 |
| `15_FactoryTripleExactScope4D` | `9559287eb82afdc1c34bd8de41cdb8ff40f594fe7216ec926334b32c14f9d00f` | 0 / 4179 | 0 | 2 |

Each raw Lake run replayed 1305 pre-existing dependency warning
lines and zero new target warnings. The raw Lake output is thus not
globally warning-free; the independent direct queued checks below
isolate current target diagnostics. These builds do not constitute an
independent Claude gate.

Verbatim direct target output (queued `lake env lean`):

### 12 — exit 0, zero warnings
```text
'Poincare4DModern.Core.cdx25p1_addPuncture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 13 — exit 0, zero warnings
```text
'Poincare4DModern.Core.cdx25p1_punctured_outer_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_no_puncturedA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_no_A_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childAFactory_forces_noPar' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 14 — exit 0, zero warnings
```text
'Poincare4DModern.Core.cdx25p1_childBFactory_of_childAFactory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_P1_P2_force_noPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_P1_P2_incompatible_of_par' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 15 — exit 0, zero warnings
```text
'Poincare4DModern.Core.Cdx25p1AllSeparatedInputsNoPar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_factory_triple_iff_all_separated_noPar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Final verified third-retarget disposition (03:47 GMT+8):**
four new queued single-target builds, four successful independent
direct checks, ten exact permitted axiom outputs, zero target
warnings/forbidden tokens. The formal counterexample construction
now works for both genus-zero and positive-genus branches of any
admitted global Body. Conditional obstruction 18D eliminates the
unrestricted P2 route in the entire nonempty parallel-branch regime.
The universal factory triple is equivalent to the no-parallel
condition above. P3 follows logically from P2 but not by a nonempty
meridian-cap construction. No unconditional closure or unconditional
refutation of P2/P3 is claimed; the remaining concrete input
habitability issue and the direct selected-Body V3 construction are
explicitly distinct. Latest read-only SWARM_STATE (03:37 GMT+8)
records the selected concrete paths in the other lanes; this lane
did not change that state file, any frozen definition, or their files.

---

## Msg 26 retarget — selected Case-A ChildA witness / entry audit (04:14 GMT+8)

**Disposition: compiled constructive progress; V11 Slot #3 OPEN.**
The exact frozen proposition
`Sub25SealConcreteChildAFactory sub25SealOutCorSpec` has not been
proved or refuted here. The witness-specific route has advanced, but
`R2BChildAPiece1_ModelTaperMap` has not been closed either. Do not reduce
the V11 hypothesis count on the basis of this section.

### Exact interface audit

The fields of `Sub25SealOutCorBodyCert` are global body-union closedness,
range containment `hBA_sub_Mopp`, injective torus neighborhoods, and
control-diameter open meridian neighborhoods. None records the
longitude coordinate parametrization, a specific collar transition,
the associated tight shell parameters, the body-clear exit annulus,
or the complete body-clear C-curve continuation. In particular,
`r2b_08c_sub25_childA_of_piece1` consumes a different and strictly
more detailed *interface*, `R2BSub25ChildAShellSpec Body`; one cannot
pass the OutCor certificate to that theorem as if it were the required
shell spec. This is an interface audit, not a claim of logical
non-implication between the two inhabitation propositions.

The current selected wide body producer's existential conclusions
also erase essential witness metadata: `cdxUltra25_literal_branch_of_wide`
exports carrier equality only, while `cdxUltra25_literal_body_of_wide`
exports merely a nonempty literal Body type. Carrier equality is not
equality of the framed longitude map, target, or puncture index.
The new witness-preserving adapter below fixes that handoff on the
same selected Body without changing the frozen interfaces.

### New concrete selected-body results

1. **16_SelectedLongitudePullback4D**:
   `cdx25p1_selected_pinched_longitude_pullback` puts the actual selected
   framed longitude in the opposite generic collar:
   `max (G.r_col yopp) (3/4) < ‖u‖ < 1`, `‖v‖ < 7/8`.
   It uses the actual shell plan's `hδcol_opp` and `hShell_col_opp`
   and two explicit tight angular bounds.
   `cdx25p1_selected_bumped_longitude_sub_Mopp` transfers this to both
   the original bumped and wide Case-A maps, and proves full attaching
   region containment in the literal opposite Round-1 cap.
2. **17_BumpedLongitudeEntry4D**:
   a positive uniform neighborhood of the complete attaching region
   is fixed by both angular twists.
   `cdx25p1_exists_bumped_longitude_entry` reuses the original entry
   immersion in this fixed band, retains exact *framed* boundary
   agreement with both corrected shells, bijective derivative, the
   prescribed outer radius and normal bounds, and strict exit from
   both complete shell images in torus coordinates.
3. **18_SelectedGlobalEntryClear4D**:
   `cdx25p1_global_fixedBand_shell_mem_iff` and
   `cdx25p1_global_fixedBand_clear` transfer old-to-wide clearance
   across arbitrary shell source subsets in shared injective Voronoi
   neighborhoods, including foreign torus charts and any unchanged
   base/neck obstacle set already cleared. Both image-containment
   hypotheses and the fixed-band premise are explicit.
4. **19_CaseAMoppEntry4D**:
   `cdx25p1_exists_caseA_Mopp_longitude_entry` transports the selected
   entry into actual Round-1 B-cap coordinates. On the entire entry
   annulus `29/32 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1` its smooth map has bijective
   derivative, prescribed strict outer radius, `‖v'‖ < 1/8` and
   `v' 1 < 0`, exact boundary equality and wide shell exit in the
   corresponding chart. These are local taper properties, not a
   complete smooth cap map.
5. **20_SelectedBodyLongitudeWitness4D**:
   `cdx25p1_literal_branch_with_longitude` is a witness-retaining
   refinement of CdxUltra25_30's existing literal-branch adapter;
   it uses the same constructor and clearance lemmas, not a new
   finger-shell construction. It preserves the exact genus, childA
   attaching map, and selected target. The global variant retains
   closedness and carrier equality. Most importantly,
   `cdx25p1_literal_wide_body_with_outCorCert` produces a literal
   `Body` together with `Nonempty (Sub25SealOutCorBodyCert Body)`
   AND the original puncture indices, exact childA attaching maps
   and targets on that same Body. The stage1 diameter neighborhoods
   follow from compactness and the original scale ladder.
   It consumes a constructed wide body witness, Case-A selection,
   the actual outer-shell clearance guard, and the two tight angular
   bounds; it does not claim the unconditional V11 Body factory.
6. **21_SelectedRadialGap4D**:
   `cdx25p1_wide_shell_radial_bounds` proves the precise wide-shell
   radial interval `[1+ε_s-ε_t0, 1+ε_s+ε_t0]`.
   `cdx25p1_global_wide_foreign_shell_off_gap` excludes all foreign
   raw wide shell images from the complete selected ChildA entry
   band using factor-two radial separation on the same torus and
   Voronoi separation on different tori. It does not assert that the
   full taper remains within the band or that the kept bases and
   finger necks are automatically cleared.

### Exact interface counterexamples — not a global obstruction flag

Two new compiled scalar theorems isolate the producer data that must
not be lost when choosing the actual shell family.

* `cdx25p1_coarse_params_do_not_imply_longitude_normal_bound`:
  `τ=φ=0, s=1/16, ε_s=1/64, ε_t0=ε_t1=1/1024`, unit vector
  `v=torusBaseE0` satisfies `S2BShellParams` and the wide tilt
  inequality, yet `‖childA_wIn τ s ε_t1 false v‖ > 1`.
  Thus the coarse shell parameter interface alone does not certify
  use of the unit-normal collar pullback.
* `cdx25p1_radial_separation_not_entry_band_separation`:
  `ε_p=1/100, ε_q=11/1000, w_p=w_q=1/10000` satisfy the exported
  pairwise radial-shell separation inequality, but the radius
  `1+11/1000` lies strictly in the p-entry band and in the q-shell
  interval. Pairwise shell separation does not imply the full entry
  band clearance. This is not a claim that those scalar values
  arise from an actual selected global-plan witness.

**Producer handoff needed:** the implementation of
`cdxUltra25_exists_globalShellPlan_small` already selects its witness
with `|τ_star p| ≤ 1/32`, `|φ_star p| ≤ 1/64`,
`|s_star p| ≤ 1/64` (the internal `PSpec` / `hPspec`).
Its finite-halving construction also supplies the factor-two radial
separation via `hSepTor`. The theorem conclusion retains only the
coarser `hp_params`, tilt and width separation, not those strong
properties of the same witness. Preserve these actual bounds and
the pre-chosen per-torus entry threshold in the producer's exported
witness, rather than inferring them from `S2BShellParams` or invoking a
second unrelated existential plan. This is a source-level observation
about the specific existing proof; no unproved extraction from its
opaque existential conclusion is asserted.

The remaining mathematical task is the **global body-clear
continuation** from the signed entry into the central offset slice,
including safe compact C-curve thickening, entry radial-gap alignment,
smooth gluing, all-normal-fiber clearance and the full
`R2BChildAModelTaperData` output. Existing Piece 2 can then be applied
on that actual witness. No change to `Inv2 = V0CanonicalInv2V3` is
needed or permitted. The selected-family closure must not invoke
the old universal ChildA factory.

### Build and provenance (this execution)

All six distinct files below were checked with queued
`lake env lean Poincare4DModern/Core/<Mod>.lean` and built with queued
`lake build Poincare4DModern.Core.<Mod>` using Lean 4.35.0. Both checks
returned exit 0, with zero target warnings. Each raw Lake run replayed
1352 pre-existing dependency warning lines; this is therefore not a
globally warning-free Lake graph. Whole-source forbidden-token scans
of these six files returned no matches. These are local checks, not
independent Claude gates.

Module prefix:
`Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_`.

| Module suffix | SHA256 | Lake exit / jobs | Direct exit | Axiom prints |
|---|---|---:|---:|---:|
| `16_SelectedLongitudePullback4D` | `dc4de4a13a66041dca02caa0cd5d37e139d66eeea4e4edd3acbf573393fadb3c` | 0 / 4219 | 0 | 3 |
| `17_BumpedLongitudeEntry4D` | `e69590b64636d270a2f3607e2e595e1d56de312b0a9ffd5ded2cc6f2f0099e74` | 0 / 4206 | 0 | 4 |
| `18_SelectedGlobalEntryClear4D` | `92dfe4a08b8cde90e1924566cf8a4828eab61839c8e32551665100e4c5c0c9ee` | 0 / 4229 | 0 | 3 |
| `19_CaseAMoppEntry4D` | `bbe9b67fe4823e6bc97ffeddf6deeb985b4d8eadcd1d4c1ed7a9be8dae65ac6d` | 0 / 4211 | 0 | 3 |
| `20_SelectedBodyLongitudeWitness4D` | `63510b0f3636232a1cd013911351f733d919473ee11914a751140819973afa30` | 0 / 4239 | 0 | 5 |
| `21_SelectedRadialGap4D` | `318854f40d02008e578c6452fe1468e6f62707b300734537145ca220312a786d` | 0 / 4207 | 0 | 4 |

Verbatim successful direct target output:

#### 16_SelectedLongitudePullback4D
```text
'Poincare4DModern.Core.cdx25p1_opp_generic_outer_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selected_pinched_longitude_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_selected_bumped_longitude_sub_Mopp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### 17_BumpedLongitudeEntry4D
```text
'Poincare4DModern.Core.cdx25p1_bumped_image_mem_iff_of_fixedBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_longitude_fixedBand_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_longitude_fixedBand_radius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_bumped_longitude_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 18_SelectedGlobalEntryClear4D
```text
'Poincare4DModern.Core.cdx25p1_global_fixedBand_shell_mem_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_global_fixedBand_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_coarse_params_do_not_imply_longitude_normal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### 19_CaseAMoppEntry4D
```text
'Poincare4DModern.Core.cdx25p1_caseA_Apar_normal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_generic_extMap_eq_Mopp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_caseA_Mopp_longitude_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### 20_SelectedBodyLongitudeWitness4D
```text
'Poincare4DModern.Core.cdx25p1_literal_branch_with_longitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_literal_body_with_longitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_wide_body_longitude_sub_Mopp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_literal_wide_body_with_BA_containment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_literal_wide_body_with_outCorCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### 21_SelectedRadialGap4D
```text
'Poincare4DModern.Core.cdx25p1_wide_shell_radial_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_wide_foreign_shell_off_entry_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_radial_separation_not_entry_band_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_global_wide_foreign_shell_off_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Concurrency disposition:** at final source enumeration this execution
observed additional files under the very same assigned prefix
(`16_BumpedLongitudeEntry4D`, `16B…16H`), written by another active
execution during this sprint. None was created, edited, removed or built
as a target by this execution. In particular, the independently
present `16H_CaseASelectedEntry4D.olean` provides a near-boundary
actual glued-shell entry clearance theorem, useful with the exact
selected-body witness retention in module 20. Some entry results
overlap. To respect exclusive ownership/no duplication, this execution
stops further source construction in the prefix and leaves the other
execution's files untouched. Do not count the other execution's
endpoints in the six-module/22-endpoint audit above.

Read-only frozen checksums at this checkpoint:
- `V0_03B`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`
- `V0_03C`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`
- `Frontier_Swarm_V10.lean`: `0e4b0b0a88a373700e088bb46a7a3025725a9ba416d64c6d0b3be07cb6a0dfff`

No frozen statement or configuration was modified, no global Lake or
git operation was run, and no SWARM_STATE update is claimed. Slot #3
and the full selected positive-genus ChildA continuation remain open.


## Msg 26 V11 retarget — selected Case-A longitude-entry milestone

**Status: PARTIAL_VERIFIED — NOT SLOT-3 CLOSED.** The exact V11
`Sub25SealConcreteChildAFactory sub25SealOutCorSpec` is not yet proved,
and no unconditional refutation of it or of the frozen target is claimed.
The old unconstrained factory audit was stopped. The following is a
positive construction for the actual corrected Case-A shells and their
glued bodies.

### Main deliverable

`Poincare4DModern.Core.cdx25p1_exists_tight_wide_plan_longitude_ready`
(`16L_SelectedPlanLongitudeReady4D`) selects the actual tight
`CdxUltra25WideGlobalPlan` with a per-Stage-1-torus ceiling chosen **before**
the shell parameters. For every selected puncture and every matching
literal glued branch, it constructs an injective regular smooth model
entry on the full standard annulus `29/32 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1` in the
literal `r2bChildAMOppCap` coordinates. It matches the complete
`bA.map` attaching region, keeps the first output norm strictly in
`(r_lo,1)`, the second norm at most `3/4`, and the Case-A second normal
coordinate strictly negative. For all parameters with `‖u‖ < 1` in this
annulus, the image in M avoids **every** literal Stage-2 body, including
the own retained base, own glued neck portion, other handles of the
same branch, and all foreign branches. The entry retains full normal
framing (not just the core circle). The proof uses the compiled
`CdxUltra25_35Child_TightWidePlan4D` margin refinement, and does not
assume the selected plan's tighter angular inequalities as new
hypotheses: they follow from that plan builder.

### Proof breakdown and remaining gap

- `16`: restrict the genuine two-sided collar transition to the strict
  fixed band `|torusThickInvV (H z) 1| < 1/4`, retaining all attaching
  coordinates. The two bump maps preserve membership in their shell
  images on the corresponding fixed bands. Hence the ordinary smooth
  entry's avoidance of the unbumped shell transfers exactly, including
  bijective derivatives and the full framing match.
- `16B/C`: identify the actual generic B collar with the opposite
  Round-1 cap; obtain a torus-indexed positive ceiling which proves
  the precise OutCor hBA_sub_Mopp containment field for a matching
  selected Case-A corrected branch family.
- `16D`: use the same exact parallel-subcap coordinate transform
  `childA_A_par` as the central taper calculus. The entry is genuinely
  expressed in M_B1 coordinates; its normal coordinate sign and full
  normal-disc bound follow from Stage-1 α,ρ inequalities.
- `16E/F/G/H`: compactly separate the actual full longitude from the
  puncture seam, retained base, other handles, near-neck part and
  foreign branches; the glued-family exterior property places the
  rest in the raw corrected shell. Choose the common chart margin for
  the same Voronoi chart (not unrelated choices of neighborhoods).
  These prove a genuine whole-body-clear open entry germ.
- `16I/J/K`: normalize the body-dependent clearance collar to the
  standard input annulus by a positive affine radial reparametrization
  with smooth local inverse. Compactness and the embedding of the
  literal boundary yield injectivity on a neighborhood, so the
  normalized entry is globally injective on the annulus. The exact
  target parent cap is identified from the actual target branch.
- `16L`: choose the tight global shell plan with these positive
  thresholds before gluing and hence remove the entry's extra
  post hoc numerical smallness condition.

The frozen OutCor certificate itself gives boundary containment, global
body closedness and Stage-1 injective/meridian neighborhoods, but does
not directly supply a regular longitude extension or the interior
corridor. This work now supplies the regular body-clear entry for the
selected wide glued geometry. It still does **not** construct the
interior map down to r=0: the continuation from the entry through the
3-leg C-curve, its uniform clearance from the full body union on the
middle/straightening region, the central radial profile and small
normal tube, and smooth matching plus core injectivity across that
join are required by R2BChildAModelTaperData. These are logically
distinct from the annular entrance proved here. In particular neither
the whole R2BChildAPiece1_ModelTaperMap nor the full selected ChildAData
is claimed. The existing unconditional R2B_08C P₂ theorem is retained.
The selected-wide plan-to-literal-body metadata must retain the actual
glued torusMap equality and target identity when applying 16L; range
equality of body carriers alone is not substituted for that field.

No frozen source, root, other-lane file, lakefile, or invariant has been
edited by this sprint. No global build, clean, update, or Git mutation
was run. A separate same-prefix selected-longitude-pullback file that
appeared concurrently was read as reference only and is not counted
in this sprint's new-module totals.

### Build and independent direct audit
| Module suffix | SHA256 | Queued Lake build | Direct exit | Printed declarations | Direct audit |
|---|---|---|---:|---:|---|
| _BumpedLongitudeEntry4D | `ed6dc2a1438d54a8c84ca7907a0d97234c779484c22a6ceb9884500defc36314` | exit 0 | 0 | 5 | PASS |
| B_CaseAParentEntry4D | `5c5c9deb0331a73dcb2587d961e12334fbe89547e22a675efcd9a2ae06d41ab9` | exit 0 | 0 | 2 | PASS |
| C_CaseAOutCorBoundary4D | `d525717bdd13bb0aa1ad9f5c564df2e1334e9daef5615b2faeb2335621434d47` | exit 0 | 0 | 3 | PASS |
| D_CaseAParentModelEntry4D | `e9772b6889a2b4a4abb48e10e8a90f246a38d33cb0988e12f967d36491140e36` | exit 0 | 0 | 3 | PASS |
| E_CaseAForeignEntryClear4D | `8d0e3600a558173e606f9bb3c1e83e461e68bb384cd42eb2369132deec0ef3bb` | exit 0 | 0 | 4 | PASS |
| F_CaseAOwnEntryClear4D | `33cfbe73b82b634143b8af4ff96c0847de4c874d3ceb2404e82113f314f8cadb` | exit 0 | 0 | 6 | PASS |
| G_CaseAGluedEntry4D | `d1b4523b5c93723a2574953b846c33123766a67f86732588a0804c43ad73bcb2` | exit 0 | 0 | 3 | PASS |
| H_CaseASelectedEntry4D | `3d43e4c6869d4ca9cf7bf2589bc003df8824b73c50a8d9f8f973c00d1a25c39f` | exit 0 | 0 | 1 | PASS |
| I_RadialEntryNormalize4D | `eff92848f470885eba60a7141603f71e3f83cc6e48b54512b0a71d464ef17e64` | exit 0 | 0 | 5 | PASS |
| J_NormalizedInjectiveEntry4D | `d6ac2bc0d6def030206961abc504eb9848900fa681767288f83e58e369046ac1` | exit 0 | 0 | 2 | PASS |
| K_SelectedStandardLongitudeEntry4D | `386591565ae9d66b97acb2363536771029e98761d61962eea73c91dfe5f4af88` | exit 0 | 0 | 2 | PASS |
| L_SelectedPlanLongitudeReady4D | `ca935225cc8b19e921834536a6357ab3ed91dc5cc8d5943e71c8759df01ac4e9` | exit 0 | 0 | 1 | PASS |

All builds were single-target via the mandatory slot queue. Direct checks isolate target diagnostics from Lake's replayed pre-existing dependency diagnostics.

#### _BumpedLongitudeEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_basisB_fixedBand' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_fixedBandTransition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_bumped_image_iff_on_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_wide_image_iff_on_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_corrected_caseA_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### B_CaseAParentEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_generic_B_outer_in_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_parent_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### C_CaseAOutCorBoundary4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_targetLabel_eq_of_torusIdx_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_bA_parent_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_caseA_OutCor_boundary_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### D_CaseAParentModelEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_caseA_parent_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_generic_B_outer_eq_parent_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_parent_model_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### E_CaseAForeignEntryClear4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_entry_near_boundary_clear_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_body_bA_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_body_foreign_union_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_body_entry_clear_foreign' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### F_CaseAOwnEntryClear4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_angularSq_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_basisA_angularSq_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_nearNeck_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_bA_clear_punctured_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_own_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_entry_clear_own_body' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### G_CaseAGluedEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_wide_shell_ceiling_in_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_bumped_shell_ceiling_in_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_glued_exterior_sub_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### H_CaseASelectedEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_selected_wide_glued_model_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### I_RadialEntryNormalize4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_radialEntry_norm_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_radialEntry_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_radialEntry_leftInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_radialEntry_bijective_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_radialEntry_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### J_NormalizedInjectiveEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_matched_entry_inj_neighborhood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_normalized_matched_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### K_SelectedStandardLongitudeEntry4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_caseA_parent_extMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selected_caseA_standard_longitude_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### L_SelectedPlanLongitudeReady4D — direct exit 0

```text
'Poincare4DModern.Core.cdx25p1_exists_tight_wide_plan_longitude_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Audit summary:** 12/12 direct audits passed, 37 axiom prints; all verified with the permitted exact list when PASS. No slot-count decrease claimed.

### Integration follow-up — common limit-obstacle and ChildA margin

`16L` retained the original theorem and additionally exported
`cdx25p1_exists_tight_wide_plan_longitude_ready_with_margin`:
any further positive Stage-1-torus-indexed expansion ceiling can be
enforced on the **same** entry-ready selected plan.

`16M_LimitClearLongitudePlan4D` combines that new interface with the
existing selected-limit guard. Its theorem
`cdx25p1_exists_limit_clear_wide_plan_longitude_ready` constructs a
single actual wide plan for which every raw open wide shell avoids
the exact source Stage-1 extension obstacle, and for which each
matching glued literal branch admits the full standardized
body-clear longitude entry. This allows the same plan to feed the
selected-wide body constructor, instead of taking separate existential
plans for the limit guard and the longitude. It still requires the
same explicit actual torus-map/target metadata and does not prove
the full interior taper or V11 Slot 3.

The following fresh direct check supersedes the earlier 16L digest;
both queued single-target builds exited 0 without target warnings.

#### L_SelectedPlanLongitudeReady4D — SHA256 3bdaaaeb99eff0af9b4251cefa80a0db8f6df8541e6fec5ac8d6919322976b5b; direct exit 0; PASS

```text
'Poincare4DModern.Core.cdx25p1_exists_tight_wide_plan_longitude_ready_with_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_tight_wide_plan_longitude_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### M_LimitClearLongitudePlan4D — SHA256 0cb22e2ddefce25e230e829f2a359602be870fc78e5d982d5b3561fdb0475532; direct exit 0; PASS

```text
'Poincare4DModern.Core.cdx25p1_exists_limit_clear_wide_plan_longitude_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Final module audit summary: 13/13 new modules pass, 39 exact permitted printed declarations. Status remains PARTIAL_VERIFIED; frozen Inv2 unchanged by this lane.

Read-only frozen checksum comparison at 04:28 GMT+8 confirms all
three previously logged checksums are unchanged:
- V0_03B: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`
- V0_03C: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`
- Frontier_Swarm_V10: `0e4b0b0a88a373700e088bb46a7a3025725a9ba416d64c6d0b3be07cb6a0dfff`

The exact next proof obligation is not entry, but the globally
body-clear interior continuation with matching smooth germ required
by R2BChildAModelTaperData. 16M is compatible with the existing
selected-limit exterior guard and actual wide body constructor.
The present result is positive and nonvacuous at the local-entry
level; it makes no global factory closure or obstruction claim.

---

## Msg 26/27 continuation — original-family reserved ChildA corridor (04:37 GMT+8)

**Disposition: RESERVED_CORRIDOR_BODY_VERIFIED; V13 Slot #3 remains OPEN.**
Eight new exclusive modules (22–29), 23 axiom-audited public endpoints.
The exact frozen target `Sub25SealConcreteChildAFactory sub25SealOutCorSpec`
has not been unconditionally proved or refuted. Nor is a complete
`R2BChildAModelTaperData` claimed. The strict latest SWARM_STATE checkpoint
(04:33 GMT+8) has 4/5 atomic items closed and four named slots, with
the same ChildA proposition at V13 Slot #3. Do not decrement that count
on this report. Neither Inv2 nor any existing target statement is changed.

### New mathematical result: reserve the whole corridor before body construction

The central endpoint, **`cdx25p1_exists_original_body_reserve_childA`**,
takes an actual original generic family G and its exact Case-A selection
Sel, the existing selected-limit exterior guard, a CLOSED reserved set Z
disjoint from all Stage-1 thickenings and the original generic core/seam
union, and an arbitrary extra positive per-torus shell-size threshold.
It produces:

* a chosen tight wide plan and actual glued body on a core-map-preserving
  thin auxiliary generic family G';
* the ORIGINAL selection on G' (same finite puncture sets and exact
  partner assignment, not a different existential selection);
* a literal `Extra05ESub25BodyData G` on the original G, not merely
  a body with some similar carrier over another generic family;
* `Nonempty (Sub25SealOutCorBodyCert Body)` on this very body;
* disjointness of Z from **the entire union of literal body carriers**,
  including kept bases, tube/neck replacement regions and full shells;
* the same physical body carrier, genus, framed A/B maps and target
  labels as the selected wide construction (module 28); and the
  requested strict external shell-size bound.

This resolves the three separate reservation issues without duplicating
the S2B geometry producers or changing the frozen clearance fields.
The proof calls their existing constructors. In particular do not
replace G by G' in the subsequent ChildA statement: the reinterpreted
body is a literal body on G. Thus auxiliary normal thinning may increase
G'.r_col but does **not** force the subsequent ChildA construction to
use that increased collar threshold. The target can still use G.r_col.
No assertion is made that an arbitrary certified OutCor body admits
this preselection or that arbitrary closed sets meet the reservation
hypotheses.

### Module details

* **22:** any contact of the entire actual body family with the full
  B attaching region is in the original Stage-1 thickening union.
  Every compact normal trace on the full B boundary avoiding Stage 1
  therefore admits an inward radial collar clear of all Stage-2 bodies.
  From literal exact-dual-core avoidance, a positive uniform band
  `|w 1| ≤ δ`, `0 < δ ≤ 1/8` over the entire outer half-annulus is
  body-clear, with arbitrary first normal coordinate in the unit disk.
  This supplies the terminal horizontal slab of the desired taper.
* **23:** the actual metadata-rich `CdxUltra25SelectedWideBodyData`
  (master lane 35Child_SelectedBodyLimit) has the literal OutCor cert,
  exact **unbumped original** framed bA equality, and actual opposite
  collar transition. This is stronger than mere carrier equality and
  shows the old longitude formula remains applicable to the bumped
  wide shell at the entire attachment. Its selected-limit guard is
  retained explicitly.
* **24:** the compact wide shell limit is inside Stage 1. Thus one
  can preselect a uniform shell margin avoiding a closed Z missing
  Stage 1. Enlarge the wide-plan switch-region guard `W.Z` by Z,
  with no change of the raw plan or maps; the existing glued-neck
  constructor's high-band exclusion now excludes Z as well. Combine
  both to clear every actual glued torus, for every permitted thinning.
* **25:** independently, arbitrary closed Z missing the generic
  core/seam union can be avoided by normal thinning of *all* generic
  cap framings. This preserves the entire extended core maps,
  transversality, signs, finite hits, and local finiteness. The exact
  finite puncture sets and partners transport without change.
* **26–27:** use the existing selected-limit exterior guard, margin
  selection, glued-neck constructor and body constructor on the
  pre-thinned family. Prove complete reserved-set clearance of the
  literal metadata-rich body (including its kept bases), retain
  the external margin and OutCor certificate.
* **28–29:** reinterpret this same body on the original G by frame
  inclusion, preserving its carrier and both exact attaching maps
  and targets, and transport the OutCor certificate. No new body or
  ambient deformation is chosen here. This removes the artificial
  increase in collar threshold as an obstacle to subsequent use
  of the original generic collar.

### Exact remaining gap and next integration

The above is a genuine selected-body existence theorem with an extra
reservation, not an unconditional proof of Slot #3. We still need a
closed reservation Z that contains the required **actual complete
longitude continuation** (including positive-width all-normal fibers)
and can be chosen compatibly with the eventual selected tight plan.
In particular:
1. Its entry-to-corridor connector must use the same prescribed
   `r_near`, actual shell radius/angle data and selected diffeomorphism
   germ. A previously selected unrelated body or shell does not suffice.
2. The initial C-curve normal coordinate is
   `v0_s = ρ_y * 8 * τ_star`, `v1_s = o_y ± ρ_y * 8 * s_star`.
   A reservation containing every τ_star>0 all the way to τ_star=0
   need not avoid the generic core/seam union. A positive lower
   per-target angular envelope must be retained before choosing
   the shell-size margins. In the actual tight producer
   `CdxUltra25_35Child_TightGlobalPlan4D`, the internal PSpec has
   `|τ_s - τ_p p| < τ_min y / 4`, with
   `τ_min y = 1/(64*(mY y+1))` from the finite incoming selection,
   and the construction uses `τ_min y / 2 ≤ τ_star p`.
   The opaque exported tight conclusion retains only positivity
   and upper bounds, not this uniform selection-dependent lower
   bound; do not infer it from the exported coarse fields.
3. Need to establish a common finite/local-finite compact continuation
   reservation for the relevant angular ranges, choose its entry threshold
   in the same Voronoi chart witness, and use 24–29 to reserve it.
   Module 22 separately guarantees the actual terminal slab. The
   currently compiled 16M and 09B/ChildATap work cover entry and
   straightening, not the entire continuation. Do not call them
   complete taper constructors for this selected body.
4. The V1 intermediate R2B shell spec's hEntry clear field quantifies
   over whole near-boundary bands (not merely normal coordinates
   near the positive τ slab); it cannot be inferred from a local
   entry theorem or from a reservation's subset. The stronger V2
   model-taper chain and exact selected route must check all required
   clearance fields, including the transition from entry into the
   reserved corridor. We do not claim a contradiction of V1 unless
   an actual violating point is proved.

The new closed-corridor construction is the constructive route: it avoids
assuming arbitrary-Body ChildA data or weakening V0CanonicalInv2V3.
It can be used by the 16M/ChildATap/R2B/Sub25ChildAGlue lanes as soon as the
compatible reservation and connector are supplied. The exact OutCor
certificate alone still has no longitude-collar/continuation field.
No universal obstruction to *every* V3-compliant body has been claimed.

### Queued builds and exact axiom audit

All module names have prefix `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_`.
Both final queued target build and queued direct target check returned exit 0 for each module. Direct outputs were warning-free; raw Lake runs replay cached dependency warnings. No target warning or banned token occurred.

| Module suffix | SHA256 | Lake jobs | Replayed dependency warnings | Target warnings | Direct exit | Prints |
|---|---|---:|---:|---:|---:|---:|
| `22_BoundaryAndTerminalCorridor4D` | `e8f0a13197772e6799f6815d794c3472881bf221076eba224cad8b34545c6146` | 4240 | 1271 | 0 | 0 | 4 |
| `23_SelectedWideExactLongitude4D` | `de7f2391631962d8fb7ce67f2cc57bae34c75353a454d27face8c2829ad3e651` | 4273 | 1277 | 0 | 0 | 4 |
| `24_ReserveChildACorridor4D` | `3fa7516e33a61cc0786b85cef0b32a519da359ef3b063a698e27e521d91af668` | 4247 | 1277 | 0 | 0 | 3 |
| `25_CorridorGenericPrethin4D` | `c8d9f1ead69bc0ef785946ab3ff1648d6bf4ee0036670365561807155bdff1f6` | 4202 | 1270 | 0 | 0 | 2 |
| `26_LiteralBodyReservedCorridor4D` | `f75c936074701ce274451ba1b86909d2ed2c20b79f702dc77bbe2be967b3e1d4` | 4275 | 1277 | 0 | 0 | 3 |
| `27_SelectedBodyOffClosedCorridor4D` | `3f0ed584be2c23701474943a7fbe89956d1e30d9f970f3ab68345b99f97a9738` | 4277 | 1277 | 0 | 0 | 1 |
| `28_ForgetGenericPrethin4D` | `f75b2f964cf25261802d024f9d8aa23ae0b441b0ad15f8366c4baf0633d927f0` | 4278 | 1277 | 0 | 0 | 5 |
| `29_ReservedOriginalBody4D` | `361295c49d21ca6a5252fc68e3c0200cfbe35895e6a2b9dfc5ea4ad23d6a2583` | 4279 | 1277 | 0 | 0 | 1 |

Verbatim final queued direct target outputs:

#### 22_BoundaryAndTerminalCorridor4D

```text
'Poincare4DModern.Core.cdx25p1_body_inter_fullB_sub_parBdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_body_union_inter_fullB_sub_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_fullB_boundary_normal_corridor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_body_clear_terminal_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 23_SelectedWideExactLongitude4D

```text
'Poincare4DModern.Core.cdx25p1_selectedWide_OutCor_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedWide_old_longitude_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedWide_opp_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_selectedWide_OutCor_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### 24_ReserveChildACorridor4D

```text
'Poincare4DModern.Core.cdx25p1_wide_shell_reserve_closed_off_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_widePlan_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_wide_plan_reserve_childA_corridor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 25_CorridorGenericPrethin4D

```text
'Poincare4DModern.Core.cdx25p1_prethin_generic_reserve_corridor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_transport_selection_coreEq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 26_LiteralBodyReservedCorridor4D

```text
'Poincare4DModern.Core.cdx25p1_coreSeam_clear_of_framing_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_selected_limit_ext_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_selectedWide_reserve_corridor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 27_SelectedBodyOffClosedCorridor4D

```text
'Poincare4DModern.Core.cdx25p1_exists_selectedWide_off_closed_corridor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 28_ForgetGenericPrethin4D

```text
'Poincare4DModern.Core.cdx25p1_forget_generic_prethin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_forget_generic_prethin_env' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_forget_generic_prethin_genus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_forget_generic_prethin_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_forget_generic_prethin_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### 29_ReservedOriginalBody4D

```text
'Poincare4DModern.Core.cdx25p1_exists_original_body_reserve_childA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Frozen checksums observed unchanged against the prior checkpoint:
* V0_03B: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`
* V0_03C: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`

Only the eight new Cdx25P1_22–29 source files and this report were written
by this execution; other concurrently present prefix files (16B–16M)
were not edited. All compilation was single-target through
`zsh ../tmp/lean_slot_exec.sh`. No git operations, global build,
frozen-file edit, or SWARM_STATE edit was performed.

## MSG 27/28 continuation — OBSTRUCTION_VERIFIED (R2B V2 intermediate certificate ONLY)

**URGENT to ChildA/Taper/Glue lanes:** The new
`Cdx25P1_33_VerticalSlabObstruction4D` proves that the
`R2BSub25ChildAShellSpecV2 Body` of `R2B_09C` cannot exist when
ANY `Fin (Body.branch x).genus` is inhabited. This is an actual
literal-body obstruction, NOT just a missing bound. First direct target
check exit 0; all four theorem prints were exactly the three standard
axioms. The final target with selected-body specialization is being built.

* `cdx25p1_body_retains_outer_tail`: each literal Body branch retains
  an entire outer radial tail of a cap whose full framing is contained
  in its original generic cap.
* `cdx25p1_subcap_meets_interior_of_boundary_neighborhood`: if two
  smooth caps share the fixed attaching map and the smaller carrier is
  contained in the larger, every open coordinate neighborhood of a
  fixed normal boundary slice contains an interior point of the larger
  cap belonging to the smaller cap's retained outer tail. Compactness
  plus `SmoothCap4D.open_disj_bdy` and boundary injectivity prove this;
  no unstated equality of collar parametrizations is used.
* `cdx25p1_childA_specV2_no_positive_genus`: take the opposite
  branch of any puncture, and its old generic attaching slice
  `w=(8*τ_star,0)`. Its normal norm is at most 1/4. At the
  boundary the collar transition maps into the Stage-1 model, hence
  outside the positively expanded shell. By compactness and continuity
  there is an open coordinate neighborhood with exactly the V2
  vertical-slab inequalities and the SECOND disjunct
  (`q ∈ W_col ∧ H q ∉ own_shell`). The retained opposite branch
  necessarily contains an actual interior point there, contradicting
  `Spec.hVerticalSlab_clear_body`.
* `cdx25p1_childA_specV2_forces_genus_zero`: all genera must be zero.

**Scope:** This formally refutes using the broad
`hVerticalSlab_clear_body` as a field of a concrete positive-genus
body certificate. It does NOT prove `¬ Sub25SealConcreteChildAFactory
sub25SealOutCorSpec`, nor any impossibility of the unchanged
`V0CanonicalInv2V3` / `V0Sub2_5_Stage2GropeResolution_V3`.
The latter require only an actual taper, not every point of that
over-quantified slab. Do not try to inhabit the old V2 by adding
shell-angle separation: the offending points instead lie in the
retained opposite *base*, arbitrarily near its old attaching region.
The fix is path-specific clearance for the exact straightened entry
map near the attachment, and compact slab clearance only below the
interior radial ceiling. No frozen declarations should be edited.

Constructive parallel progress: `Cdx25P1_30` gives exact dependent
ChildA/ChildB-to-`CdxUltra25WideDirectCaps` adapter on the very same
selected wide body; `31` and `32` give a uniform closed global
interior-corridor reservation with a prescribed positive normal floor,
and a terminal-slab width from the exact generic dual-core avoidance.
Those modules have each compiled via the slot queue. They are usable
for a genuinely selected, path-specific witness chain (Msg 28).

**Final selected-body strengthening of the obstruction** (33 built, exit
0): `cdx25p1_selectedWide_no_specV2 D p` for any actual selected
puncture `p : S2BPuncIdx Sel`, and
`cdx25p1_selectedWide_no_OutCor_to_specV2 D p`. The latter uses the
already compiled actual `cdx25p1_selectedWide_OutCor_cert D`; hence
there is specifically no implication from the true OutCor certificate
of this selected positive-genus body to the old V2 certificate.

**Repair available for witness-chain integration:** 
`Cdx25P1_34_PathSpecificChildATaper4D` (direct Lean check exit 0)
defines `Cdx25p1ChildABaseGeometry`, `Cdx25p1ChildAPathSpec`,
`Cdx25p1ChildAModelTaperData` and proves
`cdx25p1_modelTaper_of_pathSpec` using the existing R2B_09B/09C
analytic maps. It removes BOTH the unused whole-band V1 entry
predicate and the impossible whole-slab V2 disjunction. The actual
cap construction uses these two explicit body-specific fields instead:

* `hInteriorSlab_clear_body`: only for
  `r_near < ‖fst q‖ ≤ 1-c_Lam/64`, with the same normal slab.
* `hActualEntry_clear_body`: only the exact
  `r2b_09b_straightEntryMap` on `29/32 < ‖fst z‖ < 1`,
  `‖snd z‖≤1`.

The three-leg compact corridor and prescribed straightening bundle
remain unchanged. This is not a fresh universal ChildA factory;
it is a targeted repair of the falsified intermediate record. 
`35_PathSpecificCapAssembly4D` is rebinding the compiled R2B_08C
assembly to this reduced record, with no alteration of the final
ChildA conclusions. The parallel `Sub25ChildAGlue` lane should
instantiate this path-specific geometry (rather than V1/V2), using
its actual `Z_obs` clear-body property for the exact entry path and
`Z_res` for the compact interior slab and corridor. Do not require
clearance of the retained-cap tail.

**Path-specific cap assembly now compiled:** `34` and `35` both
single-target Lake exit 0 and no target warnings. The theorem
`cdx25p1_childA_of_pathSpec` constructs literal
`Nonempty (Extra05ESub25ChildAData Body)` from a
`Cdx25p1ChildAPathSpec Body`, with no old V1 or V2 record in its
hypotheses. This reuses R2B_09B/09C's analytic maps and R2B_08C's
cap/finite-hit/pairing assembly, adapting only the dependent input
types and the two clearance calls. The frozen Body and ChildA
conclusions are unmodified. The more general
`cdx25p1_childA_cap_from_path_taper` also accepts *any* concrete
path-taper witness provider on `Cdx25p1ChildABaseGeometry Body`
(in particular the exact Case-A taper from the parallel
`Sub25ChildAGlue_04A` construction once its dependencies are green).

Direct same-body bridge:
`cdx25p1_round1_of_selected_pathSpec_and_childB` consumes a real
`D : CdxUltra25SelectedWideBodyData Sel`, the corrected path
certificate for `D.Body`, and ChildB for that very same body,
producing literal `V0Round1WitnessV3` via `CdxUltra25_45`.
This is a conditional assembly, NOT a claim that Slot #3 has gone
to zero. Instantiating all path-clearance fields of one selected
positive-genus Body remains essential.

## URGENT V14 EXACT SLOT AUDIT — OBSTRUCTION_VERIFIED (2026-12-08 05:16 MYT)

**Do not gate V14 with the old V2 shell specification.** In
`Cdx25P1_39_V14SlotObstructionAndRepair4D` the exact literal V14
bridge has been kernel-checked (queued direct Lean, exit 0, no warnings).

* `cdx25p1_selectedWide_specV2_empty_punc`: any selected wide body
  bearing old V2 has an empty puncture index.
* `cdx25p1_crossingSlab_no_specV2`: the independently defined
  `CaseASepBBCrossingSlabCert` forces positive genus in *every*
  literal Body on that separated input, even with a different
  generic family and puncture selection. Consequently no such
  body can carry old V2.
* `cdx25p1_v14_slot3_obstruction_of_crossing`: if that crossing
  certificate is realized on an admitted all-Case-A input, literal
  V14 Slot 3 is false. Conditional on an actual crossing witness;
  not an unqualified refutation of Slot 3.
* **`cdx25p1_v14_slot4_vacuous_due_specV2` inhabits the exact
  literal V14 Slot 4** (`V0D03SelectedCaseAChildBOnWideBody`),
  only because its V2 antecedent eliminates every genus index.
  This is **NOT a positive-genus meridian-cap closure**; do not
  count it as genuine geometric progress.
* `cdx25p1_v14_joint_iff_body_due_specV2`: literal old joint
  V14 witness obligation iff old Slot 3; old Slot 4 contributes
  no meridian construction.

**Concrete replacement bridge, without any frozen-file edits:** 
`Cdx25p1JointCaseAChildren` chooses one actual wide body and provides
its literal `Extra05ESub25ChildAData` and direct
`CdxUltra25WideCoreEntryCap` for each meridian.
`Cdx25p1JointCaseAPathAndChildB` instead supplies the corrected
path-specific longitude certificate. Compiled direct same-body
assembly and these exact transfer theorems:
`cdx25p1_jointCaseAChildren_of_path`,
`cdx25p1_sub25ClosedLoc_of_jointCaseAChildren`,
`cdx25p1_hP1A_v3_of_narrowShell_jointCaseAChildren`,
`cdx25p1_hP1A_v3_of_narrowShell_jointCaseAPathAndChildB`.
These keep the frozen conclusion and precise stage-aware
Case-A input; no V1/V2 clearance predicate is needed. A genuine
same-body path/caps witness still has to be constructed. No claim
of unconditional closure of the V13 or V14 geometric target.

Exact queued direct Lean output for module 39:

```
'Poincare4DModern.Core.cdx25p1_selectedWide_specV2_empty_punc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_crossingSlab_no_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_v14_slot3_obstruction_of_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_v14_slot4_vacuous_due_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_v14_joint_iff_body_due_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_jointCaseAChildren_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_sub25ClosedLoc_of_jointCaseAChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_hP1A_v3_of_narrowShell_jointCaseAChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_hP1A_v3_of_narrowShell_jointCaseAPathAndChildB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Queued compilation and exact axiom audit — modules 30–39

Every listed module separately passed single-target Lake build (exit 0); job counts below. Fresh queued direct checks isolate target warnings from replayed dependency warnings.

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D

Lake build exit 0 (4287 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `91518ba7d2b845dad2cc1185f5c6a01dbc6f3362c4bba6eed9f18f705602fd4d`.

```
'Poincare4DModern.Core.cdx25p1_localFillGrope_sub_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_literal_childA_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_literal_childB_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_wide_direct_caps_of_selected_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_round1_of_selected_children' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_31_UniformNormalCorridor4D

Lake build exit 0 (4281 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `1f93bbbd26abb0ccf0444d96f0d072924ed98295314ab4b438d2c4a5b31cccd6`.

```
'Poincare4DModern.Core.cdx25p1_compact_normal_band_clear_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_B_normal_trace_clear_generic_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_32_GlobalInteriorReservation4D

Lake build exit 0 (4282 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `98adf73fcf1cf13c9364f967b158b358f59ea6251f47779a3200c25495a0eabb`.

```
'Poincare4DModern.Core.cdx25p1_generic_cores_clear_terminal_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_BNormalCorridor_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_B_core_clear_normal_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_global_B_interior_reservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D

Lake build exit 0 (4285 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `ea817eebed3542cd564d2d2bffdd99dfd3cc3bc3c6e767ea2e457ba29e4ee90c`.

```
'Poincare4DModern.Core.cdx25p1_body_retains_outer_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_subcap_meets_interior_of_boundary_neighborhood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childA_specV2_no_positive_genus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_childA_specV2_forces_genus_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedWide_no_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedWide_no_OutCor_to_specV2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_34_PathSpecificChildATaper4D

Lake build exit 0 (4286 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `900e8be04fe11bfa5088b3ae036ec0545adec87a7f7c00a794aeaeaf799b8407`.

```
'Poincare4DModern.Core.cdx25p1_modelTaper_of_pathSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### V15 synchronization (05:21 MYT; active dependency pending)

Read-only `V0_03D_04_V15WitnessChainBridge4D` and
`Frontier_Swarm_V15` now discard the obstructed old certificate and
use `R2BSub25ChildAShellSpecV3`. The compiled
`v0d04_specV3_of_pathSpec` adapter accepts our corrected certificate
from module 34. Our exact Slot-3 closure adapter is prepared in
`Cdx25P1_40_CloseV15SelectedChildA4D`, named
`cdx25p1_v15_selected_childA_closed :
V0D04CaseABodyWithR2BChildASpecV3`, pending the active build of
`R2B_09D3_CloseSelectedWideCaseAChildA4D` (no duplicate construction or
compilation of the other lane). Its source exports
`r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc`, which
chooses the actual D over the original G/Sel and uses the already
admitted closed local-fill field to discharge the selected-limit
guard. Once the dependency is green, the adapter consumes exactly
the admitted V15 Slot 3 input and supplies `G, Sel, hCaseA, D, hSpec`
with no extra hypothesis. At this timestamp the dependency has
NOT yet compiled, therefore the Slot 3 theorem is **not yet closed**.

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_35_PathSpecificCapAssembly4D

Lake build exit 0 (4295 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `f17d04dd13ab8fcc4233a9d78674918f23189027a111543b6afd33e1abf12cbb`.

```
'Poincare4DModern.Core.cdx25p1_childA_cap_from_path_taper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_childA_of_pathSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_round1_of_selected_pathSpec_and_childB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_36_SelectedPathGeometry4D

Lake build exit 0 (4289 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `2095b849e371dbc20704ece6a84ce27a603907c91422365838558aa73fbf2062`.

```
'Poincare4DModern.Core.cdx25p1_selectedPunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selected_path_baseGeometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_caseA_path_room' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_37_PathReservationMargins4D

Lake build exit 0 (4287 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `357bf4f10c22fbdcf9ae6ccaa033639bd71c638c54010786cbc0f1192b82c829`.

```
'Poincare4DModern.Core.cdx25p1_compact_corridor_uniform_thickening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_straight_entry_slab_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_entry_clear_of_reserved_slab_and_outer_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_38_SelectedCoreEntryAssembly4D

Lake build exit 0 (4309 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `2fad06c391de954992e1c4f6d234a81fe1a2c610561195d58197cd2fb320c4a2`.

```
'Poincare4DModern.Core.cdx25p1_selected_childA_coreEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_round1_of_selected_pathSpec_and_meridian_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_39_V14SlotObstructionAndRepair4D

Lake build exit 0 (4414 jobs); fresh queued direct Lean exit 0, zero target warnings, zero banned tokens. SHA-256 `0827324955437c1dcbff224dc77894005059474fd5c7ea2d2f305c8739ef5e0b`.

```
'Poincare4DModern.Core.cdx25p1_selectedWide_specV2_empty_punc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_crossingSlab_no_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_v14_slot3_obstruction_of_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_v14_slot4_vacuous_due_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_v14_joint_iff_body_due_specV2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_jointCaseAChildren_of_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_sub25ClosedLoc_of_jointCaseAChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_hP1A_v3_of_narrowShell_jointCaseAChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_hP1A_v3_of_narrowShell_jointCaseAPathAndChildB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Consolidated lane inventory — 2026-12-08 05:23 MYT

Modules 30–39: **10/10 passed** fresh queued direct checks; 38/38 requested prints have exactly the standard three dependencies, no target warning and no forbidden source token. Earlier module audit blocks above retain their verbatim outputs. This is the full artifact inventory, not a new count of closed frontier cells.

- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_01_DetourBudgetAndClear4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_02_ChildBasisSwap4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_03_ChildAObstructionAndChildBTransfer4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_04_ChildFactoriesExactConsequences4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_05_ChildCoreRoomObstructions4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_06_EmbeddedBranchStabilization4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_07_EmbeddedCoreFactoryObstruction4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_08_EmbeddedFramingFactoryObstruction4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_09_OppositeCapReframe4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_10_EmbeddedAFactoryNoGo4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_11_ChildBEnvelopeObstruction4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_12_PuncturedBranchStabilization4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_13_AnyABranchNoGo4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_14_UniversalFactoryCollapse4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_15_FactoryTripleExactScope4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16B_CaseAParentEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16C_CaseAOutCorBoundary4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16D_CaseAParentModelEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16E_CaseAForeignEntryClear4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16F_CaseAOwnEntryClear4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16G_CaseAGluedEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16H_CaseASelectedEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16I_RadialEntryNormalize4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16J_NormalizedInjectiveEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16K_SelectedStandardLongitudeEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16L_SelectedPlanLongitudeReady4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16M_LimitClearLongitudePlan4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_BumpedLongitudeEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16_SelectedLongitudePullback4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_18_SelectedGlobalEntryClear4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_19_CaseAMoppEntry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_20_SelectedBodyLongitudeWitness4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_21_SelectedRadialGap4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_22_BoundaryAndTerminalCorridor4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_23_SelectedWideExactLongitude4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_24_ReserveChildACorridor4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_25_CorridorGenericPrethin4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_26_LiteralBodyReservedCorridor4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_27_SelectedBodyOffClosedCorridor4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_28_ForgetGenericPrethin4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_29_ReservedOriginalBody4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_30_SelectedWideDirectCapAssembly4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_31_UniformNormalCorridor4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_32_GlobalInteriorReservation4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_34_PathSpecificChildATaper4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_35_PathSpecificCapAssembly4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_36_SelectedPathGeometry4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_37_PathReservationMargins4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_38_SelectedCoreEntryAssembly4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_39_V14SlotObstructionAndRepair4D` — present.
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_40_CloseV15SelectedChildA4D` — PENDING — not a closure.

Read-only frozen-source verification: `V0_03B_Stage1ExtAndInv2V3Interface4D` SHA-256 `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`; `V0_03C_Sub1ExtAndSub2V3Reduction4D` SHA-256 `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`; `Frontier_Swarm_V13` SHA-256 `9d041c148158f0cb35787f9f0aecd9a6f4c046eea829baf447c312e72e98e72c`. No writes outside assigned source prefix and this report.

## GPT review directive (21:23Z): positive-genus same-body witness

`Cdx25P1_41_PathSpecConverseAndPositiveGenus4D` direct Lean
exit 0, zero warnings: the V3 certificate is not merely a weaker
interface. `cdx25p1_pathSpec_of_specV3` gives the exact original
`Cdx25p1ChildAPathSpec`. The truncated-slab plus actual outer
entry conditions imply the *whole* 29/32-to-1 entry region by
module 37, so the previously compiled taper assembly applies.
`cdx25p1_selectedWide_realizes_puncture D p` gives a literal
genus index for the SPECIFIED original puncture p (no existential
switch to a puncture-free Sel); and
`cdx25p1_selectedWide_meridian_room D x j` supplies an actual
strictly positive full framed meridian exit (d ≤ 1/16), avoiding
the entire literal body union, for every real genus index of the SAME
D. Neither result asserts a complete meridian disk.

Exact queued direct axiom output:
```
'Poincare4DModern.Core.cdx25p1_pathSpec_of_specV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedWide_realizes_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedWide_meridian_room' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The actual requested non-vacuity theorem is now prepared under
`Cdx25P1_42_PositiveGenusSameBodyWitness4D`:
`cdx25p1_exists_positive_genus_pathSpec_childA_meridianRoom`.
Its input is the accepted stage-aware Case-A selection and a real
`p : S2BPuncIdx Sel` (NOT a hypothesis on a supplied body or its
certificate); it outputs one `D` over this very Sel together
with its explicit genus index realizing p, OutCor, exact PathSpec,
literal ChildA, direct longitude core-entry and full framed meridian
exit room at every puncture. Awaiting completion of the actively
building R2B_09D3 concrete geometric constructor. Until that module
and this one compile, this theorem is **pending** and cannot be used
to increment the closed-slot count. Full meridian continuation on that
same body remains the additional ChildB burden.

## GPT29-SAMEBODY — 05:31 MYT acknowledgment

Read the new lead Msg 29. Withdrawn the uncompiled local 40 Slot-3
adapter and its sleeping dependency watcher (no other lane/process
or source touched): GPT's independent `GPTLead29SelectedBodySupplier4D`
now exclusively owns that adapter. The 41 converse / puncture / full
framed exit lemmas are compiled, Lake exit 0 (**4300 jobs**), with the
verbatim direct outputs just above. This lane owns the distinct
positive-genus same-D theorem 42 only; its source awaits the active
original R2B_09D3 supplier build. Actual p is an explicit legal
selection index, not a constructed proof that an arbitrary admitted
input has one. The final ChildB continuation requires the actual
`CdxUltra25WideCoreEntryCap` on precisely the D from this witness;
the positive-length exit is not that full cap. No new conditional
frontier, no modification of the frozen target.

**Independent actual positive-genus partial witness (no 09D3 dependency):**
`Cdx25P1_43_PositiveGenusReservedBody4D` /
`cdx25p1_exists_positive_genus_reserved_body_and_meridian_room`
passed queued direct Lean (exit 0, zero warnings). From a legal
Case-A selection, its specified actual puncture p, and the admitted
ClosedLoc, it **constructs** the globally closed, core/seam- and
Stage-1-clear compact interior corridor at a prescribed positive
normal floor; pre-thins G without changing the core maps, selected
puncture sets or partner assignment; chooses the actual wide D;
realizes p in that D's literal genus index; produces OutCor;
reserves the whole compact corridor from that very body's carrier;
and supplies every full framed meridian exit of strictly positive
length on the same D. No extra assumption of a body, clearance
cert or path spec. The corridor is a genuine interior reservation,
not yet the matched actual straightened-entry path of 42, and
the meridian exit is not yet the full meridian continuation/cap.
The theorem therefore does not claim ChildA or ChildB closure.

```
'Poincare4DModern.Core.cdx25p1_exists_positive_genus_reserved_body_and_meridian_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Module 43 single-target Lake build **exit 0 (4327 jobs)**; direct
check exit 0, no target warnings, no banned tokens. SHA-256
`87f16d8559294c366a5ec3b0dd2da9c6d88533d99411a9a499af74a3d33581a7`.
Module 41 SHA-256
`f961e89455b100faef62cd85e0dd81b580c214372958117f690488ad3b278902`.

## GPT30-235 dependency status — 05:39 MYT

Read lead Msg 30: upstream `R2B_09D3` task-235 ended **build failed**,
and did not produce an artifact. The first reported genuine issue is
line 235:14 (dependent chart mismatch), followed by 240:42 (nonexistent
`hV_sub_Vinj` field; correct existing field is `hV_sub_inj`). The
original author and GPT's exclusive extracted shell proof own the
repairs. This lane will not edit or duplicate those proofs, the V15
Slot-3 adapter, or the other meridian/input-witness lane. Full 42
remains an uncompiled draft pending a green original supplier.
The compiled independent positive-genus reserve witness 43 and
converse/meridian-room results 41 do not depend on that failed build.

## Final lane handoff — 2026-12-08 05:44 MYT

Own-prefix inventory: 54 compiled artifacts, 1 pending source module. All new 30–39, 41 and 43 separately passed queued single-target builds and direct checks with zero warnings and exact standard dependencies. 40 was withdrawn in obedience to GPT29 exclusive ownership; no new frontier was created.

- Pending `BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_42_PositiveGenusSameBodyWitness4D`, SHA-256 `c819f9020277328995acbc8d0e1087ee8a0f0e55d0da1903e0319fb7690d1db7`: **not compiled or gated**.

The 42 dependency watcher explicitly timed out after 10 minutes; 09D3 still has no usable artifact. Lead Msg 30 confirms the earlier build failure and the compiled exact shell-lemma repair owned by GPT; the original author must incorporate it and complete the remaining proof. No duplicated 09D3, Slot-3 adapter, mixed-hit input proof, or ChildB continuation was attempted.

**Exact accounting:** 43 constructs a concrete positive-genus reserved body and full framed meridian departure FROM a legal given puncture. It does not construct an admitted upstream input containing a puncture. 42 would add the actual longitude PathSpec and full ChildA on that same body, but is pending. Complete ChildB core-and-entry on the same body and the joint restoration/choice remain open. The old pure detour and V2 whole-slab obstructions are verified, not an obstruction to the frozen conjecture or the new V3 path. No closure-count decrement claimed.

## GPT29-SAMEBODY continuation — 05:55 MYT, 2026-12-08

**New distinct geometry for ChildB coexistence (NOT another frontier
or Slot-3 adapter):** module
`Cdx25P1_44_SimultaneousMeridianRooms4D` was built through the required
queue, exit 0 (4349 jobs), target zero warnings; queued direct Lean also
exit 0, no warnings. It proves that every full selected-meridian seam
lies in its own literal compact outer shell; the seams are compact,
and their pairwise disjointness and local finiteness produce a
simultaneous family of pairwise disjoint locally finite *open* rooms.
It also gives exact radial time rescaling of the **whole** framed
departure, preserving strict positive time.

Exact direct output:
```
'Poincare4DModern.Core.cdx25p1_meridianSeam_subset_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_meridianSeam_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_exists_simultaneous_meridian_rooms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdx25p1_wideExit_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
```
SHA-256 `5a1e0176407ab00785508460605159c8deeefbf100c88f9abb7fcb923e09901f`.

**Handoff to Cdx25B / Cdx25B2:** the next module
`Cdx25P1_45_SimultaneousRegularMeridianExits4D` has passed queued
direct Lean exit 0, zero warnings (single-target Lake pending at this
timestamp). The theorem `cdx25p1_simultaneous_regular_meridian_exits`
takes a FIXED selected D and a closed reservation Z disjoint from
the entire literal body union. It chooses positive departure widths
and regular full 4D annuli at ALL actual genus indices of D with:
- exact bB boundary parameter equality on D.Body and exact shell
  facing inner frame (not up to reparametrization);
- full open annulus clearance from the wide carrier obstacle;
- closed annulus Stage-3/exact-dual clearance and native diameter;
- the **whole closed annulus** avoiding Z, and all closed annular
  images locally finite and pairwise disjoint.

The actual-index bijection
`cdx25p1_selectedPuncEquiv D : Cdx25p1SelectedBodyPuncIdx D ≃ S2BPuncIdx Sel`
is explicit; the wide index for `i : Cdx25p1SelectedBodyPuncIdx D`
is `D.f i.1 i.2`. Thus the ChildB lane can retain precisely the
already selected D and its ChildA corridor, including an optional
preselected compact corridor Z. These are departure annuli only,
not complete incoming annuli or `CdxUltra25WideCoreEntryCap`.

At 05:55, task-306 R2B_09D3 has been running on the original author's
modified source since 05:44 (Lean PID 39618), no olean yet. It is
not the failed task-235. Do not duplicate or interrupt it. Msg 30
amendments read; do not claim the pending module 42 or any full
ChildA/body supplier compiled. Original positive-genus input
existence is still a separate task and owned by the existing lanes.

### 05:59 MYT verified update

Module 45 single-target Lake **exit 0 (4352 jobs)**, target no warnings;
queued direct Lean exit 0 and zero warnings. Source SHA-256
`1560ca4c47880329f8a4970b4e254a7ae79f7a274421c96262d5faa9ef0d9eac`.

Exact direct output:
```
'Poincare4DModern.Core.cdx25p1_selectedPuncEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_selectedPuncEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_regular_meridian_exit_in_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_meridianSeam_subset_body' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_simultaneous_regular_meridian_exits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Constructive same-body witness upgrade (no 09D3 import):**
`Cdx25P1_46_PositiveGenusJointCorridorExits4D` /
`cdx25p1_exists_positive_genus_joint_corridor_exits` single-target
Lake **exit 0 (4379 jobs)**, target zero warnings. Source SHA-256
`1849f45f14a519f80c41b28048b76bbb036e11af6238c6bd57915cee89fc14d3`.

From a legal upstream Case-A selection with a SPECIFIED actual
original puncture p and ClosedLoc, this theorem constructs the
closed interior longitude reservation Z (prescribed normal floor
and strict radial bands), pre-thins the generic family retaining
its entire core maps and selected partners, and chooses ONE selected
wide D with OutCor. It exhibits the literal genus index i matching p,
explicit positive wide genus, and disjointness of D's entire body
from Z. Crucially, the output now includes **one joint regular
meridian exit family on all actual i**, preserving exact endpoint
frames, all open-carrier and closed exact-core clearances, and native
diameter; the ENTIRE closed annular images are mutually disjoint,
locally finite, and each avoids Z. This is not a mere chosen-body
hypothesis and is not a restatement of the final root. It strengthens
43 / 65 from a pointwise exit to genuinely simultaneous global
clearance. It does NOT construct the full ChildA taper or the full
ChildB incoming cap. Do not decrement the residual count.

Verbatim Lake output:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_46_PositiveGenusJointCorridorExits4D.lean:85:0: 'Poincare4DModern.Core.cdx25p1_exists_positive_genus_joint_corridor_exits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4379 jobs).
```

No banned tokens in 44–46 (raw scan); frozen and other-lane files
untouched. In addition to the pre-reserved model corridor, module 47
is being checked for simultaneous reservation of full framed
strictly truncated portions of actual ChildA caps, to be used once
the actual A data is available. At 05:59 the original author task-306
is still live, with no usable 09D3 artifact.

### 06:01 MYT — actual ChildA protection lemma (compiled)

`Cdx25P1_47_ActualChildATruncationReservation4D` single-target Lake
**exit 0 (4353 jobs)**, target zero warnings; SHA-256
`8ff5828f32bf3cf4bda51976b3a76e6e96a2d7d39da0f742e33255d17e2a32ad`.
This is independent of 09D3 and gives a stronger, exact handoff:
given the actual literal A-cap family on D (not merely a prospective
model corridor), its full framing family is locally finite.
For ANY per-puncture radial cutoff `a i < 1`, the union of the
closed truncated full framed ChildA images is closed and disjoint
from the entire body. Apply module 45 with this exact union as Z.
This proves the simultaneously chosen meridian exits can avoid every
actual ChildA truncated interior, including near-entry annular
bands up to any strict cutoff. It does not (and should not) require
disjointness at the actual attaching seam or claim caps are already
constructed. The A-cap hypothesis must come from the actual geometry,
not a universally asserted shape-free factory.

Verbatim Lake:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_47_ActualChildATruncationReservation4D.lean:94:0: 'Poincare4DModern.Core.cdx25p1_actualChildA_full_lf' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_47_ActualChildATruncationReservation4D.lean:95:0: 'Poincare4DModern.Core.cdx25p1_actualChildATruncation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_47_ActualChildATruncationReservation4D.lean:96:0: 'Poincare4DModern.Core.cdx25p1_actualChildATruncation_closed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4353 jobs).
```

Read GPT31-STEREO; no duplicate stereo construction. The independently
owned ChildALead_02B source includes a proposed Euc4 Bool-index
local generic-cap witness and the legal-stage4 dichotomy; it has no
usable compiled artifact at this check, and the former is not the
full upstream Stage4 legal input. We did not edit or duplicate it.
The new 44–47 are all compiled source witnesses (12 audited
declarations), no banned tokens in their code. `Inv2` and all frozen
files remain untouched. The active root and closure counts remain
unchanged.

### 06:04 MYT — task-306 failed, actual dependency blocker

**09D3 ORIGINAL BUILD FAILED (task-306)**: PID 39202/39618 exited,
no usable .olean. The read-only original author's task-306.log ends
`error: build failed`. The first genuine errors are **289:12,
291:12, invalid `▸` notation** (dependent equality transport), then
361:6 linarith, 451:46 unsolved goals, 622:51 linarith, 718:8 whnf
heartbeat timeout, followed by further pre/post-data declaration
and field errors. This is NOT a geometric impossibility certificate.
The original author and GPT retain exclusive ownership and already
have GPT's exact shell lemma. This lane will not rewrite or duplicate
09D3/Slot-3. Module 42 is still pending. No new freeze or closure count.

### 06:06 MYT — full actual ChildA protection (not merely truncation)

A stronger result supersedes the need to truncate ChildA for departure
clearance: the torus model separates the **full** framed A and B
attaching regions in its normal coordinates. In
`Cdx25P1_48_ActualChildAFullSeamClear4D` the exact literal bA/bB
ranges on ANY two actual indices are disjoint: different branches use
disjoint body carriers, different punctures in one branch use disjoint
torus carriers, and the same puncture uses the injective torus map
and the previously compiled full attaching-region separation.
Because the actual A open interiors miss every body, their **entire
closed** framing union (including attaching regions) is closed and
misses every B seam. It is NOT asserted disjoint from the whole body.

Module 48 Lake exit 0 (4356 jobs), no target warnings, queued direct
Lean exit 0 and no warnings. SHA-256
`3be03a68ae2a49e0187d1670ffa7eae9a4d0739d9b836dc69f224a4bc519ae62`.
Verbatim direct:
```
'Poincare4DModern.Core.cdx25p1_meridianSeam_eq_literal_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_literal_bA_bB_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_actualChildAFullUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdx25p1_actualChildAFull_closed_clear_meridianSeams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Direct ChildB lane handoff:** import
`Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_49_SimultaneousExitsOffActualChildA4D`.
The theorem `cdx25p1_simultaneous_regular_exits_off_actualChildA D CA`
needs only the SAME selected D and its actual complete **literal**
ChildA family CA. It constructs regular meridian departures at all
actual indices, all the exact endpoint/obstacle/diameter conditions
of 45, pairwise disjointness and local finiteness of entire closed
departure annuli, and disjointness of every such annulus from
**the entire actual ChildA family including all boundary normal
disks**. No extra geometric assumption about compatibility between
the full A caps and the B departure is required. Neither D nor CA is
changed. This does not assert that the subsequent B continuation
or B cap is disjoint from A; the remaining full B construction is
still owned by the ChildB lane.

Module 49 single-target Lake exit 0 (4357 jobs), zero target warnings;
SHA-256 `eeac16973dbd94c9a20bb8103b585d1f403c2e25f99505b3ea9142e7c8f2151d`.
Verbatim:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_49_SimultaneousExitsOffActualChildA4D.lean:65:0: 'Poincare4DModern.Core.cdx25p1_simultaneous_regular_exits_off_actualChildA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4357 jobs).
```

Read the newest GPT31-STEREO amendments: S31S_00E2 and the lead's
exact full-spec transfer have succeeded. No duplicate stereo
proof was undertaken. The immediate real blockers are the failed
09D3 full selected A supplier and the full B seam-to-shell
continuation. Existing 42 remains pending and unchanged; 46
constructs from a supplied legal p, while 49 preserves the full
actual A once available. A local Euc4 generic-cap example (even if
it compiles) must not be counted as a complete admitted Stage4
input with Qv/S1/sep/ClosedLoc.

### Final continuation handoff — 06:07 MYT

Six new owned modules 44–49 have each passed individual queued
single-target Lake builds and final queued direct Lean checks, exit
0, zero target-source warnings, and no banned source tokens. (Lake
replays diagnostics from old dependencies; no frozen-file warnings
were repaired.) Total new audited declarations: **18** (44–47 count
corrected to 13). All exact printouts are above; final direct checks
for 46, 47, 49 also returned precisely the listed three standard
dependencies. No new conditional root / Slot-3 adapter or universal
factory was written.

At this last check **ChildALead_02B has now acquired its own
.olean**; its `childALead_euc4_concrete_positive_genus_caseA_witness`
constructs a legal Bool-indexed generic-cap example in Euc4 with
a physical mixed hit and an actual puncture. This is useful
independent local non-vacuity, not an instance of the entire
Stage4 Qv/S1/sep/ClosedLoc input. Its separate
`childALead_arbitrary_legal_input_dichotomy` accounts for the
no-puncture and given positive-selection branches. This lane
has neither duplicated nor edited those source proofs.

**Exact remaining status:** The full same-D positive-genus
`ChildA + ChildB` instance and `CdxUltra25JointWideCoreEntry sep`
are OPEN. Module 42 cannot be compiled because the protected
09D3 task-306 failed and no usable supplier artifact exists.
Module 46 is the actual positive-genus reserved-body and ALL
regular meridian-exit witness from a legal given p; module 49
constructs the fully compatible departure family once the actual
ChildA family is available. These do not supply a full incoming
meridian continuation or cap. Neither p-origin nor any full-root
closure is claimed by these new lemmas. No k decrement, no change
to frozen Inv2 or Pillar B.

## GPT32-JOINT continuation — 06:18 MYT (2026-12-08)

Read Msg 32: the root switch is exclusively owned by CLI_F3_V10_WIRE;
the actual legal positive-Stage4 input construction is exclusively
assigned to ChildALead_02B's author. No duplicate source, no new
Slot-3 adapter. Keep Inv2/Pillar B untouched. We inspected the
compiled `cdxUltra25_positiveJoint_actual_nonempty_stage1` in
`CdxUltra25_PositiveJointUpstream4D`: this is genuine zero-hypothesis
nonempty legal Stage1 on the Euclidean DET witness, but it stops
before the actual `sep` and does not provide any Stage2 puncture.
The local generic-family Bool example and the given-crossing
results of ChildALead_02B likewise cannot replace the missing full
legal Stage4 example. Task-341 (09D3 original owner) is still
running and no artifact exists as of 06:18; do not call it closed.

### Module 50: actual sphere-ready native departure + full ChildA protection

`Cdx25P1_50_SphereReadyExitsOffActualChildA4D` queued Lake **exit 0**
(4368 jobs, target 0 warnings). SHA256
`7fe9a285f276b2248abd957168595e32491cc36d98a0c0bd27d0c92851fb1b62`.
First attempt timed out at an image-inclusion tactic; replacement by
explicit preimage witnesses resolved it (second compile 10s).
The result is stricter than 49 for the actual ChildB assembly:
the native annulus is the literal map used by
`Cdx25BWideExitReady` / `Cdx25BWideIncomingCorridor` and
`cdx25B_wide_coreEntry_of_incoming`. For every actual index of the
same literal D, keep the prescribed V2 sphere, shorten its positive
width to any specified positive upper bound, and obtain pairwise
disjoint locally finite full native departure images all disjoint
from the entire actual CA family, including full boundary frames.
No free sphere or body switch. The chosen CA and sphere data are
inputs here, not claimed outputs of 50.

Verbatim successful target build:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_50_SphereReadyExitsOffActualChildA4D.lean:127:0: 'Poincare4DModern.Core.cdx25p1_wideExitReady_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_50_SphereReadyExitsOffActualChildA4D.lean:128:0: 'Poincare4DModern.Core.cdx25p1_nativeExit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_50_SphereReadyExitsOffActualChildA4D.lean:129:0: 'Poincare4DModern.Core.cdx25p1_sphereReady_exit_in_room' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_50_SphereReadyExitsOffActualChildA4D.lean:130:0: 'Poincare4DModern.Core.cdx25p1_simultaneous_sphereReady_exits_off_actualChildA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4368 jobs).
```

**ChildB handoff:** Use `cdx25p1_sphereReady_exit_in_room` for a
prescribed full-seam room and upper bound on departure length, or
the simultaneous theorem for a fixed actual D and CA. The exact
native exit image is `cdx25p1_nativeExit D i d '' cdx25B_annulus`.
No reparametrization or loss of the actual full q map in the B
join. This does not demand global A/B top-cap disjointness (not a
field of the literal V3 assembly). Only shell-side departure
clearance is provided.

Read-only now compiled: `S31S_00E3_MasterStereoPuncture4D` and
`Cdx25B2_34_DualSphereClosure4D`; module 51 is queued to construct
the *actual* V2 paired spheres and vertical base exits for all
original indices, with these same protected sphere-ready shell
departures and additionally disjointness from the associated full
base-side annulus. No dependency on an assumed stereo profile.

### Module 51: actual V2 sphere + base-side annulus, with protected shell-side exit

`Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D` queued Lake
**exit 0 (4525 jobs)**, target zero warnings, SHA256
`1bdbd4463656ed73eb175beecc6596a4e389aa7cc05d19dba633f546d12c7808`.
The first build encountered a dependent record elaboration timeout;
the existential form of its actual data compiled in 12s. It invokes
the now-compiled `cdx25B2_dualSpherePieceV2` and
`cdx25B_wide_vertical_base_exit`, constructing an actual sphere
with filled pairings and actual regular sphere-to-native-base exit
for *every* original index on one D. The output includes all native
base endpoint equations, complete carrier/exact/sphere clearances
and control budget, and simultaneous sphere-ready shell exits:
each of the latter avoids both the entire actual CA family AND
its own associated entire closed base-side annulus. This supplies
the base-vs-shell cross-piece clearance required by
`cdx25B_wide_coreEntry_of_three_pieces` (83); no new B factory,
no stereo assumption, no second D. It remains a construction
on the given D and actual CA, not a full B cap.

Verbatim successful target build:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D.lean:140:0: 'Poincare4DModern.Core.cdx25p1_selectedPartnerTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D.lean:141:0: 'Poincare4DModern.Core.cdx25p1_actual_sphere_base_exit_at' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D.lean:142:0: 'Poincare4DModern.Core.cdx25p1_actual_spheres_base_and_Aprotected_departures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4525 jobs).
```

**Major read-only handoff at 06:24:** `ChildALead_03_CloseV15Slot3_4D`
has a compiled artifact (06:20) with
`childALead_03_exists_selectedWide_caseA_body_and_childA` and
`childALead_03_v15_slot3_uncond`. The original protected 09D3
task-341 is still running; no new adapter or duplicate producer
has been written. Instead module 52 consumes the independently
compiled ChildALead_03 supplier directly, retains the exact original
G/Sel and specified p, and combines its actual literal CA / corrected
specification with the paired sphere and both regular meridian
endpoints from 51. This bypasses the *compilation dependency*
of the old 42 draft, not the missing original full B connector.

### Module 52: **actual ChildA + paired B endpoints on the same positive-genus D**

`Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D` queued
Lake **exit 0 (4591 jobs)**, compile 10s, target zero warnings,
SHA-256 `c96405c075f9c57e454f3b68301fea92f539fdd415d0df96bcf32b33ed0c8326`.

The theorem
`Poincare4DModern.Core.cdx25p1_positive_actual_childA_and_meridian_endpoints`
is the constructive given-p non-vacuity checkpoint. In contrast to
42/43/46/49, it constructs **actual** D with **actual literal CA**
and the complete corrected `Cdx25p1ChildAPathSpec D.Body` from the
legal upstream parameters and the original supplied p, all on the
original G/Sel. The index j literally satisfies
`cdx25p1_selectedPunc D p.1 j = p`, `0 < (D.B.branch p.1).g`.
It also produces the OutCor certificate, all literal native A
`CdxUltra25WideCoreEntryCap` witnesses, actual paired V2 sphere at
the specific partner, actual full regular sphere-to-base annulus
with exact normal parameter equations and requested budget, and
native `Cdx25BWideExitReady` at the exact same D.B, p.1, D.f p.1 j.
The shell-side exit avoids the entire actual CA family and its own
closed base-side annulus. Neither A-spec nor A-cap nor a paired
sphere nor a base or shell endpoint is a hypothesis.

Verbatim:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D.lean:85:0: 'Poincare4DModern.Core.cdx25p1_positive_actual_childA_and_meridian_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4591 jobs).
```

**Separate accounting:** The legal full Stage4 positive input
(origin of p) is still being constructed by the designated
ChildALead author. 52 takes p as INPUT, so it is not that closed
instance. Also 52's meridian output is paired V2 sphere plus
both regular endpoints, NOT a full
`CdxUltra25WideCoreEntryCap D.B p.1 ((D.B.branch p.1).bB (D.f p.1 j))`.
The actual middle regular connector with full seam matches and
cross-piece clearances remains with ChildB lanes. No root or
joint-hypothesis decrement. The prior pending 42 is unchanged;
it is no longer the critical dependency for this given-p result.
There is still no claimed obstruction to the V15 actual joint
interface or to frozen Inv2.

**Root state read-only:** coordinator's GPT32-JOINT receipt
now records the root's switch to the three-witness-chain theorem
and three real pending geometry slots. We did not edit it.

### Module 53: descent-reserve entry without changing the protected departure

`Cdx25P1_53_KeepProtectedDepartureIntoDescent4D` queued Lake
**exit 0 (4603 jobs)**, 11s, target zero warnings, SHA-256
`d4a72eb2c0d8e7385bcfd0ab8b58a952de3c9fcc2cc8d3593dbed1eb0c3b3f53`.
The exact `cdx25p1_keep_nativeExit_into_descentReserve` keeps the
*already chosen* width d from modules 51/52 rather than choosing a
new departure. For ANY positive descent angle threshold it chooses
a positive normal narrowing of the opposite (incoming) end,
with its full disk in `cdxUltra25_selectedDescentReserve`, and
keeps the original literal full bB attaching region exactly.
The result includes both closed- and open-annulus image inclusions
into the exact earlier native exit. Thus every 51/52 A-protection,
base-annulus cross-piece clearance, sphere clearance, exact carrier
clearance and diameter inequality transfers by monotonicity. This
can also be consumed by 91's more general regular-exit interface;
no dependency on a hypothetical new body or separate ChildA witness.

Verbatim:
```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_53_KeepProtectedDepartureIntoDescent4D.lean:84:0: 'Poincare4DModern.Core.cdx25p1_keep_nativeExit_into_descentReserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4603 jobs).
```

### GPT33-SAME-D-EXIT receipt / final handoff (06:29 MYT)

Read and complied with Msg 33. Lead independently accepted
ChildALead_03's source, has independently compiled the same-D vertical
exit combination, and explicitly recognized this lane's compiled 52.
The actual complete CA, corrected SpecV3/PathSpec, exact positive genus
index and both real ChildB endpoints are now together in module 52
**for a legal supplied p**. For all actual indices, choose the body
and CA once with ChildALead_03 and use module 51 directly.
Use module 53 if the torus-side incoming path requires a narrow
descent-reserve frame while preserving the exact original protected
exit already chosen in 51/52. The full mid-connector remains with
the existing ChildB principal authors; no duplicate work on their
middle seam was undertaken. No substitute universal body factory.

All four new modules 50–53: individually successful queued Lake
builds, nine audited declarations (seven theorems and two definitions) with the exact three standard
axioms, zero target-source warnings, raw forbidden-token scan zero,
445 total source lines. Existing dependency warning replays are
unchanged. No edits to frozen Inv2, Pillar B, other prefixes, synced
sources, root, or lakefile; no prohibited Git or global Lake commands.
At the last check task-341 (09D3) is still running with no artifact.
We have a separate compiled supplier and do not depend on this task.

**OPEN / no closure claimed:** (1) actual full legal Stage2 puncture
input (p-origin) still belongs to its designated positive-witness
author; (2) full middle framed meridian seam continuation, which
must join the actual paired sphere/base exit to the already chosen
shell exit, avoiding all specified obstacles and preserving all
parameters; (3) the resulting B-cap at D.B, p.1, D.f p.1 j, then
all-j family on that same D and actual joint root. The root now has
three pending geometry slots (owner's GPT32 receipt); neither
`CdxUltra25JointWideCoreEntry sep` nor the joint V15 slot is closed
by this lane. No k decrement, no root-ready marker, no auto-chain.
