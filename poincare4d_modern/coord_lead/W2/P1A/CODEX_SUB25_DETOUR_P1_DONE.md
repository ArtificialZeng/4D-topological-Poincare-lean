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
