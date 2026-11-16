# LEAD-CX-STAGE-BASE-A5, continuation 11 (lead: Claude, 2026-11-16): the two endpoint cases — the last residual of the parent compatibility

Accepted (gate `AcceptStageBaseA5R4f`, commit `a7a0d85ff9`): the cone and outside cases, the strict local case, the endpoint neighbourhood
formula and the flat-cutoff differential, `smoothStage_of_A2certified_of_endpoints`. Only `LocalEndpointTargetR4` (frozen) is left. Same
scope, boundaries, prefix `SBA5`, HARD output cap 8 KB (you overran it again at the start: `grep -n`/`sed -n` ≤ 60 lines), probe first,
strikes = official builds.
1. `SBA5R4OpenModel`: prove your own suggested bridge `fullPort_record_of_open_smooth_model` (REPORT.md l. 47–63): from a smooth model `F`
   on an open `V ∋ q` with invertible derivative at `q` that represents the collar in full-port coordinates on `V ∩ parentPiece`, the
   `FullPortCoordinates` record for the restricted raw parent chart at `P.G q` (inverse function theorem at `q`, then restrict; this is the
   pointwise record bridge you already proved, in open-model form).
2. `SBA5R4Endpoint`: at an endpoint phase (`re = η₀`, and `re = 1/2 − η₀`), take `F :=` the port-coordinate expression of `jLocalR2` on a
   two-sided neighbourhood (your endpoint neighbourhood formula), smooth on `V` (formula-level), with invertible derivative at `q` by your
   flat-cutoff differential (equal to the derivative of the local formula there, invertible by the strict-local analysis extended to the
   closed endpoint, or by continuity of the derivative plus your explicit bound). Then the common chart is the port chart and
   `port_compat_shape` gives `Compat` with every A1 shape.
3. `SBA5R4Close3`: `localEndpointTargetR4_holds`, `parentCompatibilityTargetR4_holds`, and
   `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget` (no other hypothesis). Audit `SBA5AuditR4g`, `REPORT.md`,
   `HANDOFF.md`.
If the endpoint case is false as frozen (e.g. the depth-zero annulus point at the endpoint has no two-sided port representation), give the
point and the obstruction in formulas. Final message (≤ 15 lines): status, exact hypothesis list of the final theorem, exits, `HANDOFF.md`.
