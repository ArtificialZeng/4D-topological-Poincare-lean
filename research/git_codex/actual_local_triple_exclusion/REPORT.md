# Actual local triple exclusion with two movable sources

## Exact raw result

`Poincare4D.ActualLocalTripleExclusion.localTripleExclusionTarget_holds` proves the
frozen original contract for the SAME globally smooth `d : ℂ → X`, allowed open U,
and three DISTINCT original sources x,y,z with equal original images and actual interior image.
Only **x and y** are required to lie in U. The third source z may be protected.
`X` has the original half-space-four model JFour, with no Boundaryless assumption.

Internally obtain the canonical actual native interior chart e at d x, two genuine disjoint
compact smooth bumps ρ and η, and a fixed OPEN triple region W containing (x,y,z).
Their supports lie in U ∩ d⁻¹(e.source); on W the bump values are
(ρ(a),η(a))=(1,0), (ρ(b),η(b))=(0,1), (ρ(c),η(c))=(0,0).
The third source image and nearby third-source patch are thus unchanged.

The ACTUAL two-parameter patch is

```lean
triplePatch e d ρ η p :=
  e.patchMap d (fun t => e (d t) - ρ t • p 0 - η t • p 1)
```

Here `p : Fin 2 → Ambient`, `Ambient=ℂ×ℂ`; its two independent parameters are v=p 0,w=p 1.
An actual δ>0 is produced before the requested small budget. The family is jointly smooth
on ball(0,δ) × the ENTIRE source. For EVERY ε>0 a genuine p with ‖p‖<min ε δ is constructed,
with global smoothness, full `RelativeReplacement d (triplePatch ... p) U`, and
**NO triple coincidence anywhere in W**, not just at the original centre.

The expanded exact consumer is `original_local_triple_exclusion` in `LocalTripleConsumer`.
Import `LocalTripleFinal` or `LocalTripleConsumer`; prepend this scope's objects and the existing
pball `actual_local_pair_transversality/supplier_verified_objects` overlay through the saved environment.

## Actual proof chain

- `exists_two_actual_triple_bumps`: construct a genuine smooth bump at x avoiding y,z,
  then one at y avoiding the first entire closed support and z. These choices give
  disjoint actual supports; eventual 1/0 identities and actual chart continuity give W.
- `exists_actual_two_parameter_patch`: instantiate the already-proved actual finite master
  with two copies of e and the two bumps. Its real intermediate target conditions prove
  that the actual sequential two-step fold equals the above literal SUM patch.
  Hence global joint smoothness and actual coordinate/source formulas hold for small p.
- `triple_patch_relative_replacement`: a genuine compact union of supports gives source germs;
  the actual radial parameter path t↦t•p gives a continuous fixed-outside-U homotopy.
  Every time lies in the proved parameter ball, so no target-range or homotopy assumption is inserted.
- `tripleDifference e d (a,b,c) = ![e(d a)-e(d c),e(d b)-e(d c)]`.
  It is genuinely smooth on W in real source dimension SIX and target dimension EIGHT.
  `exists_small_avoiding_triple_difference` applies the ORIGINAL verified Sard supplier
  `exists_norm_lt_regular_value_on_partialDiffeomorph` on an actual identity source chart.
  `triple_linear_not_surjective` certifies that a real linear map from dimension6 to dimension8
  cannot be surjective. Thus the Sard-selected regular value p has NO preimage in W.
- For a triple coincidence of the ACTUAL perturbed d on W, apply e and the exact patch
  coordinate formulas. The proved bump identities give H(a,b,c)=p, contradicting that empty preimage.
  Parameter signs, the order of both subtractions, and all three original sources are retained.

Neither a successful no-triple family, a no-image certificate, a chart covering the whole original image,
three movable points, rank preservation, nor desired genericity is assumed.
This is a local producer, not a new proof of Sard.

## Reproducible kernel evidence

Frozen raw target: `LocalTripleTarget-001`, exit0, before Core work.
`ActualTripleBumps-001`, `ActualTriplePatchFamily-001`, `TripleDifferenceSard-001`,
`LocalTripleFinal-001`, `LocalTripleConsumer-001`: all exit0 on official Lean4.35.0.
Every successful current-source/log/olean hash is bound in `VERIFICATION.json`.
`AuditActualLocalTriple-001` exited 0: **ALL44 STD3/SAFETY PASS**, including private/generated declarations.
`AuditActualLocalTriple` runs #print axioms and all-owned standard-three-axiom/safety checks,
including all structure projections, private and generated declarations, and verifies supplier origins.
It rejects owned axioms, unsafe, partial, implementedBy, sorryAx, and nonstandard transitive axioms.
All failed probes are retained separately and contribute no completion evidence.
Warnings are only unused section assumptions.

Existing pball's verified private suppliers were reused READ-ONLY. No missing supplier was rebuilt,
no foreign source/object was changed, no Git operation was run, and no model was spawned.
`SUPPLIER_PINS.json` records original Sard and prior actual-master source fingerprints.

## Honest limits

This closes genuine LOCAL triple exclusion under the stated original hypotheses.
It does NOT preserve rank or earlier transverse regions by itself; arbitrary-small selection and the
actual joint family make the parent's independent compact stability gate applicable later.
Finite global triple cover/control/selection, global no-triples, global self-transversality,
framed immersed Whitney disks, DET and the Freedman theorem are not proved here.
Independent milestone acceptance and Git integration remain with the parent.
