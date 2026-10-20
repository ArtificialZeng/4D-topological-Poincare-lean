# DS100 — actual Whitney-corner velocity independence

Status: **AUTHOR_COMPILED**, current-source all-owned Audit passed.  This is a
host manifest candidate, not an independent mathematical acceptance, task
claim, or integration decision.

## Actual prerequisite

The new environment records the root-supplied DS099 host commit
`9fb95bdff3f43ad4f09b92e1cfcbc266b066e0da`, its two mathematical modules
`RegularAmbientArcComposition` and
`ActualAmbientRegularWhitneyBoundaryArcs`, its all-owned `Audit`, and the
actual source, receipt, log, environment and objects-bank paths and SHA256
hashes.  The DS099 objects bank is inherited immediately after the new DS100
bank; the rest of the inherited DS099 `LEAN_PATH` is retained unchanged.

## Proved helper terminal

`Poincare4D.ActualWhitneyCorners.transverse_curve_velocities_independent` in
`TransverseCurveVelocities.lean`.

At an actual meeting `e (Γ t) = f (Δ t)`, actual
`MeetTransverseAt e f (Γ t) (Δ t) h` and the two actual nonzero forward
velocities imply

```lean
LinearIndependent ℝ ![
  mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => e (Γ s)) t (1 : ℝ),
  equalTangentFiber (𝓡∂ 4) h.symm
    (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (fun s => f (Δ s)) t (1 : ℝ))]
```

The proof uses the chain rule to place each actual velocity in the
corresponding actual derivative range, then the disjointness half of the
actual complementary ranges.  No immersion, rank, determinant, framing,
disk, Whitney move or desired-corner hypothesis is added.

## Proved actual consumer terminal

`Poincare4D.ActualWhitneyCorners.exists_actual_corner_regular_parallel_whitney_boundary_arcs`
in `ActualWhitneyCorners.lean`.

It invokes the delivered DS099 theorem
`Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs.exists_actual_ambient_regular_parallel_whitney_boundary_arcs`
exactly once, keeps its actual normal value `a`, both finiteness statements,
and for each requested pair the SAME source curves `Γ, Δ` with every endpoint,
injectivity, coeffient-map smoothness/regularity, endpoint-only crossing law,
ambient smoothness and everywhere nonzero ambient velocities.  It then
produces the endpoint equality proofs from the actual meeting equalities and
appends linear independence of the two forward velocities at both `t = 0` and
`t = 1` of those SAME arcs.  No arc producer is reselected and no new `a`,
`Γ` or `Δ` is chosen.

Source-manifold smoothness needed for the chain rule is obtained from DS099's
actual coefficient-map smoothness through the canonical
`ActualSmoothMorseNormalProducts.cellBoundary3_factor_smooth` factor.

## All-owned Audit

`Audit.lean` audits every declaration owned by both new mathematical modules,
including generated/private declarations.  The actual run reports:

```text
AUDIT	Poincare4D.ActualWhitneyCorners.exists_actual_corner_regular_parallel_whitney_boundary_arcs	false	false	#[propext, Classical.choice, Quot.sound]
AUDIT	Poincare4D.ActualWhitneyCorners.transverse_curve_velocities_independent	false	false	#[propext, Classical.choice, Quot.sound]
AUDIT	Poincare4D.TransverseSphereIntersections.equalTangentFiber.congr_simp	false	false	#[propext, Classical.choice, Quot.sound]
MODULE	TransverseCurveVelocities	2
MODULE	ActualWhitneyCorners	1
COUNT	3
```

Only `propext`, `Classical.choice`, and `Quot.sound` are used.  No owned
axioms, `sorry`/`admit`/`sorryAx`, `unsafe`, `partial`, or `implementedBy`
declarations occur in the audited modules.

## Exact compilation receipts

All commands use the pinned Lean 4.35 executable, the exact absolute module
path, `--root` set to this directory, and the absolute `objects/<Module>.olean`
output, with the environment's `LEAN_PATH`.  Full argv, cwd, observed finish
time, source hash, log path and log hash are in `verification.json` and the
receipts below.

| module | receipt | exit | finished_at |
| --- | --- | --- | --- |
| `TransverseCurveVelocities` | `build/TransverseCurveVelocities-004.json` | 0 | `2026-10-20T06:31:29.925891+00:00` |
| `ActualWhitneyCorners` | `build/ActualWhitneyCorners-001.json` | 0 | `2026-10-20T06:32:23.869624+00:00` |
| `Audit` | `build/Audit-001.json` | 0 | `2026-10-20T06:32:35.163320+00:00` |

The two mathematical logs are empty (SHA256
`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`); the
Audit log is the real all-owned report above.

## Residual scope

This packet proves only actual endpoint velocity independence for the SAME
DS099 arcs.  It provides no framed Whitney disk, boundary smoothing, locally
flat disk, boundary collar, orientation/sign supplier, Whitney move,
cancellation, DET argument, or Poincare theorem.  Simple connectivity of the
actual common level and all later disk/collar obligations remain unproved.

## Administrative scope

Only the new directory
`research/git_deepseek/DS-100-actual-whitney-corners/` was written.  No prior
mathematical source, Git/index state, task registry, dispatch state or other
worker's scope was changed.  The host manifest's `files` list excludes
`.gitignore` and all objects/caches and lists only the delivered sources,
environment, build script, receipts, logs, report, verification data and the
manifest itself.
