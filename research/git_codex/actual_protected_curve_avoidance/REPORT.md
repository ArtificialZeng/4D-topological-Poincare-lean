# Actual protected-curve/disk local avoidance — author checkpoint

**Both frozen targets proved; ALL43 owned declarations PASS.** Official Lean 4.35.0.
No Git, new model, foreign source edit, or dependency rebuild was performed by this author.

## Scope and actual downstream gap

The existing original raw generic Whitney-filling packet proves finite transverse/no-triple geometry
and an embedded protected boundary collar. It does **not** yet follow that an interior source point
cannot map to a protected boundary point. This packet constructs the genuine next local producer;
it does not pretend the current Whitney packet already has a clean boundary.

The new scope is `research/git_codex/actual_protected_curve_avoidance/`.
The actual downstream packet is the existing C4
`research/git_codex/original_raw_generic_whitney_filling/`, with its original raw no-triple and isolated
double-point consumers. A finite whole-boundary avoidance producer is still needed to strengthen that
packet to interior-only self-pairs. This local result and its compact-preservation step are usable
immediately in that finite assembly; that assembly has **not** been claimed here.

## Exact raw theorem

`Poincare4D.ActualProtectedCurveAvoidance.protectedCurveAvoidanceTarget_holds`
starts with the SAME original native four-dimensional target `X`, globally smooth `d : ℂ → X`,
globally smooth `c : ℝ → ℂ`, open permitted source region `U`, `y ∈ U`, `c t0 ∉ U`,
the actual original equality `d (c t0) = d y`, and native interiority of that image.
It also accepts **any** open parameter gate `G ⊆ Ambient` containing zero and any positive budget.

It constructs, rather than assumes:

- The canonical actual native interior chart at the original common image.
- A genuine smooth compact bump `ρ`, valued in `[0,1]`, supported inside `U` and the old chart source.
- An actual OPEN real parameter neighbourhood `T ∋ t0` with `ρ (c t)=0` throughout `T`.
- An actual OPEN neighbourhood `W ∋ (t0,y)` in the ORIGINAL `ℝ × ℂ` source, on which the curve bump
  is zero, the disk bump is one, and both original target values belong to the same actual chart.
- A real parameter `v ∈ G`, below the given norm budget, and the literal same one-bump patch

```lean
β := e.patchMap d (fun z => e (d z) - ρ z • v)
```

The patch is globally smooth, has genuine `RelativeReplacement d β U`, is EXACTLY the old map outside
the actual compact bump support, fixes `c(T)` pointwise, and satisfies
`∀ q ∈ W, β (c q.1) ≠ β q.2` on the ENTIRE open region, not just at its centre.
No desired avoidance/bump/chart/family certificate, whole-image chart, or `Boundaryless X` is input.

## Exact fixed-data finite-assembly theorem

`Poincare4D.ActualProtectedCurveAvoidance.fixedCurvePatchStepTarget_holds`
is a **distinct** frozen target. It accepts fixed genuine smooth compact bounded bump/chart data,
the explicit old chart/zero-one plateau conditions on open `W`, and ANY old compact curve-free set
`L ⊆ ℝ × ℂ`. It constructs the actual same patch in ANY prescribed open parameter gate and preserves
curve-freeness on `L ∪ W`, with global smoothness, exact compact-support fixedness and full relative homotopy.
It does not require the current centre to remain a coincidence after previous updates.

This is an actual producer, not a successful-parameter assumption. Internal use of fixed data does not
weaken the raw theorem: `ProtectedCurveFinal` first derives all such data from the original raw inputs.
`ProtectedCurveConsumer` independently elaborates the full literal quantifiers and outputs of BOTH targets.

## Mathematical proof and sign/dimension check

1. An actual smooth bump at `y` has closed compact support in `U ∩ d⁻¹(e.source)`.
   Its support misses `c t0`; continuity of the ORIGINAL curve gives an actual open zero neighbourhood.
   The bump's actual one-neighbourhood and chart-source continuity give the actual open region `W`.
2. The original pinned chart-patch theorem constructs the jointly smooth small-parameter family on
   `ball 0 δ × univ`; no desired family is assumed. Actual compact support gives unchanged germs and
   a radial relative homotopy. These statements concern the original target and original source.
3. On any old compact curve-free `L`, joint continuity and the CLOSED diagonal in the actual T2 target
   give ONE open parameter neighbourhood retaining all of `L`. No target metric or infinite open
   intersection is used. Intersect that neighbourhood with the arbitrary gate and the actual smooth ball.
4. Apply actual Sard to the ORIGINAL difference map

```lean
H (t,z) := e (d (c t)) - e (d z)
```

   on `W`. The source `ℝ × ℂ` has real dimension **3** and `Ambient = ℂ × ℂ` has real dimension **4**.
   A genuine surjective derivative is impossible by the actual finite-dimensional rank inequality,
   so every regular value has empty preimage. The original Sard theorem supplies a small such value `p`.
5. Select `v := -p` in a small ball lying in the actual open parameter gate. The curve is fixed on `W`
   while the disk coordinate becomes `e(dz)-v`. A hypothetical new coincidence would imply `H=p`
   (equivalently `H=-v`), contradicting the actual Sard avoidance. The sign is proved by native additive
   algebra in Lean. Old compact `L` survives by the parameter neighbourhood from step 3.

The mathematical source is finite relative general position via Sard in dimensions `3 < 4`.
`SUPPLIER_PINS.json` binds the unchanged original manifold patch/Sard source, object and successful
author receipt, and the compact tube supplier. Lean origin checks independently bind their module names.

## Actual compilation and acceptance evidence

| Module | Current successful receipt |
|---|---|
| `ProtectedCurveTarget` — raw and fixed targets frozen first | `build/ProtectedCurveTarget-001.json` |
| `CurveDifferenceSard` — actual real3→real4 exclusion | `build/CurveDifferenceSard-001.json` |
| `ActualCurveBump` — genuine bump and open original curve/pair regions | `build/ActualCurveBump-002.json` |
| `CurveCompactPreservation` — actual compact old-region continuity | `build/CurveCompactPreservation-001.json` |
| `CurvePatchRelative` — actual fixedness, germs and radial homotopy | `build/CurvePatchRelative-003.json` |
| `FixedCurvePatchStep` — fixed data, old compact region, arbitrary gate | `build/FixedCurvePatchStep-003.json` |
| `ProtectedCurveFinal` — full original raw target | `build/ProtectedCurveFinal-001.json` |
| `ProtectedCurveConsumer` — literal raw/fixed consumers | `build/ProtectedCurveConsumer-001.json` |
| `AuditProtectedCurve` — ALL43/std3/safety/origins | `build/AuditProtectedCurve-001.json` |

All current receipts have actual exit 0 and zero warnings, with current source/log/object hashes checked.
All **43** declarations from the eight mathematical modules, including all private/generated declarations,
pass the standard-axiom and safety audit: only `propext`, `Classical.choice`, `Quot.sound`, with no owned
axiom, unsafe, partial, or implementedBy. Accepted imports do not include exploratory `ProbeBump`;
its successful type inspection and all earlier failed compiler receipts remain preserved honestly.

## Honest remaining work

There is no remaining obligation in either bounded frozen target. The finite global protected-boundary
coincidence cover and master-family parameter selection have not been proved in this packet.
There is no assertion that all self-pairs already lie in the source interior, nor that an arbitrary
curve is globally fixed from only `c t0 ∉ U`. Whole protected curves outside `U` are handled by the
actual compact-support fixedness in a future finite consumer. Native rank/self-transversality/no-triple
preservation is available through an external actual open master gate; it is not silently added here.
Whitney framing, embedded disks, DET, geometric handle cancellation and the final Poincaré theorem remain
separate project obligations. Independent substantive milestone review is root's separate step.
