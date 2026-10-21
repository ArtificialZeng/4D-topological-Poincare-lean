# Actual same-S p-chart flow rates — author package

Status: **AUTHOR COMPILED; exact scoped target closed.** Human review: **NOT_REVIEWED**. Original theorem: **NOT_COMPLETE**. This is an author proof package, not an independent referee report.

## Exact statement

`PChartFlowRates.pChartFlowRatesTarget_holds` proves the target frozen and typechecked in Target-001. It retains the original `W = CappedCylinder (U : Set P)` with actual `fiveModel`, raw original D/F, p/q memberships, smooth g, positive epsilon, original chart-radius inequalities and gap, and the supplied SAME `C : CanonicalFullCancelConsts D F hp hq epsilon`.

For literally `k := canonicalFieldParameters D F hp hq hg hepsilon hchart hlt C`, the sole dynamical input is an arbitrary actual `Phi : Flow Real W` and actual `IsMIntegralCurve (fun t => Phi t z) k.field` for each z. This is the precise task's allowed input; the frozen flow producer at root commit `7cac8638a4b79b50126fbe156a8dc82a5ea84bba` already supplies such a Phi/hcurve. This task does not select a new field or substitute the old F for Phi.

At ANY real s with `Phi s x` in the actual original p-ball `chi_p '' {y | N(y)^2 < 3 epsilon}`, put `y(t) = chi_p.symm (Phi t x)`. The two outputs are:

- `HasDerivAt y (actualPVelocity k (y s)) s`;
- `HasDerivAt (fun t => N(y t)^2 - axial(k.e1,y t)*N(y t))` at s, with literal rate
  `2 dot(y,v) - axial(k.e1,v)*N(y) - axial(k.e1,y)*dot(y,v)/N(y)`,
  where `y = y(s)` and `v = actualPVelocity k y`.

The origin is included. There is no Good, Boundaryless, nonzero, bare-norm-derivative, desired-coordinate-ODE, sign or exit hypothesis.

## Actual source and proof

`actualPVelocity` is ONLY the literal RHS of the existing `k.pullback_field_p_of_sq_lt`: original p model field `modelField 0 k.rp`, SAME k.pModel, and the SAME oriented-tube middle term with SAME beta/psi/lambda/beta'/psi' and SAME k.pChartZ. It defines no replacement ambient field. The actual canonical parameters, e1, original chart and q-dependent transverse field are retained.

`coordinate_rate` follows the actual manifold chain rule specialization of root's frozen q bridge (`312630139cfbf80de895979019ccf86364ded5ec`), with the actual p pullback. Original radius inequalities put the given coordinate witness in the real chart source. The inverse chart is differentiable at the actual point; compose it with the actual S integral-curve derivative, then identify the literal existing pullback. No chart-stay certificate or Boundaryless assumption is needed. The result holds for any assembly k and its actual Flow, and is specialized to the literal canonical k by the raw target.

`radialDefect_rate` calls only the public all-points `NativePChartRadialDefect.hasDerivAt_radialDefect`, at root's frozen commit `6faf20e7278b78c169b91989adb19ff28c22a7f7`. It works for any fixed e, with no unit-axis assumption. `radialDefect_rate_at_zero` explicitly specializes this actual-coordinate curve at `y(s)=0` and uses the already proved `radialDefectRate_zero` to obtain derivative zero. Bare norm differentiability at zero is never asserted or reproved. The raw target specializes to the SAME canonical k.e1.

No q bridge, DS196, radial-defect source or object, previously frozen middle/flow/field source, or Claude angular-weight/rho scope was edited or recompiled.

## Actual checks and provenance

| Check | Actual receipt | Result |
|---|---|---|
| Frozen raw target | NativePChartFlowRatesTarget-001 | official 435 rc0 |
| Actual p-chart and scalar consumer | NativePChartFlowRates-003 | official 435 rc0, no errors/warnings |
| All new mathematical declarations + raw consumer | AuditPChartFlowRates-001 | official 435 rc0 |

The gate checks ALL **14** declarations owned by the two new mathematical modules: Target 9 and Main 5, including private/generated declarations and the explicit origin corollary. Every axiom set is contained in `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial or implementedBy declaration. The exact raw same-field consumer unfolds BOTH the nonnormalized scalar and its literal division formula, and passes the same restrictions. Its printed type retains original W/fiveModel, raw inputs, the SAME C/k, and arbitrary Phi with SAME S integral curves.

Each actual attempt has an unchanged before/after source hash, an actual pre-execution source snapshot, command, cwd, actual UTC start/finish, return code, full log, environment hash and successful object hash. The two initial rejected attempts were section-variable inclusion/doc-comment syntax repairs; their source snapshots and failed receipts are retained. They are not pass receipts. No dependency or old-bank build was performed.

## Source bindings

- `AuditPChartFlowRates.lean`: `78da195eafc190215c2be6c640e50cd9fe54d8e5f0716bd08c57a5d2bf10a08a`
- `NativePChartFlowRates.lean`: `33e22dfeda32b8157b051c58deaf0618fc1537fc90bb7c871fc243a10a9ae812`
- `NativePChartFlowRatesTarget.lean`: `0ce2a0d4f0508766514bc8869b09c8d8c1213bdbfb290aa02b0c984ca5e08c51`

## Boundary of this result

No angular-weight bound, radial-defect sign bound, rho choice, p-ball finite exit, p entrance, all-strip escape, new Good package, cancellation, product, DET/Whitney or original theorem is claimed. Only actual same-field p-coordinate and nonnormalized scalar derivatives are closed. Git/integration remain root's responsibility; no Git, shared state, UI or extra model calls were used.
