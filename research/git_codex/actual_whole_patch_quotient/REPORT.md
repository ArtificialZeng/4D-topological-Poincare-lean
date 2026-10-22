# Actual whole-patch quotient coordinates — author complete

Contract `d26bbdde92ae92f2fb7da2e62fd27a50607bc97f`. Work is confined to this new exclusive scope. No Git, new models, UI, foreign writes, supplier rebuilds, or pushes. The coordinator supplies the host commit SHA.

## Proved outputs

Namespace `Poincare4D.ActualWholePatchQuotient`.

`wholePatchAllTauTarget_holds` and `wholePatchSelectedTarget_holds` prove both unchanged frozen targets. The selected producer obtains τ internally from the sealed scalar `crossing_parameter` API. No global frame, global reading, or desired index is supplied by the caller.

The produced family is the explicit `globalReading : Plane → (Four →L[R] C)`. On the WHOLE C2 rectangle [0,1]×[0,2], it is continuous in operator norm, has kernel exactly `range(fderiv R completePatch q)`, and is surjective. `globalQuotientEquiv` is a genuine continuous linear equivalence on the literal original quotient, with its exact value on every original ambient class. Closedness of the derivative range is derived from finite dimensionality.

At q0=(τ,1/4), `center_normalization` gives the exact existing e2/e3 quotient coordinates. `normalization_complex_mk` additionally states this literally as `Complex.mk ((reading q0 w).1) ((reading q0 w).2)`. The actual whole-coordinate section `q ↦ globalReading q e1` is continuous and has precisely the one zero q0 on the rectangle, using C2's certified actual quotient zero theorem.

The actual transition is exactly `L(q)(x+i*y)=globalReading q (x*e2+y*e3)`. It is continuous over the rectangle, invertible when aCoeff≠0, and equals the identity at q0. `actual_transition` proves `R(q)w=L(q)(complexify(reading q w))` on that domain for every original w.

For every sufficiently small positive radius, `global_local_loops` produces the actual global-coordinate e1 loop inside the rectangle interior with aCoeff≠0, a homotopy to the previously certified actual local quotient loop, and existing integer winding -1. The earlier derivative/remainder/local winding proof is reused, through `negativePatchCircleTarget_holds`.

## Explicit construction in the original model

This uses the task-permitted direct global-frame route. Every map is constructed in the original `Four = Fin4 → R`, with its existing topology and actual fderiv. The native global-trivialization sources were read as references; this construction does not use a native adapter or identify Four with a native tangent quotient.

Let a,b,d be the three actual vertical derivative coefficients, n=sqrt(a²+b²+d²), and K=(0,a,b,n+d). The proof establishes n>0 and n+d>0 on v≥0. For the latter, a=b=0 forces sin(theta)=0, cos(theta)=-1 and amplitude'=1/2; the actual d formula and amplitude nonnegativity give d≥0, excluding the negative pole.

The rank-one reflection is

`H(w)=w-[(a*w1+b*w2+(n+d)*w3)/(n*(n+d))]*K`.

`reflect_involutive` proves its actual inverse identity. The shear `S(w)=w-w0*(Fu-e0)` has an explicit proved inverse and carries Fu to e0. The composition T=H∘S carries Fu to e0 and Fv to -n*e3. We set `R(w)=Complex.mk ((T w)2) (-(T w)1)`. Its exact kernel, surjectivity, continuity and center normalization are proved from these identities, including where aCoeff=0. The original rational reading is used only for its legitimate local comparison where aCoeff≠0.

For the local comparison, a ball about q0 lies inside the rectangle interior and the aCoeff≠0 domain. `contraction_formula` proves the exact spatial path `(1-t)q+t*q0`. The homotopy acts by `L((1-t)q+t*q0)` on the fixed certified local loop value. Invertibility along the path proves it remains nonzero; the center identity gives the local loop at the end. Existing integerWinding homotopy invariance transports its already proved value -1. This is a coordinate comparison, not rectangle boundary/excision.

## Frozen targets and exact receipts

- `TARGET_FREEZE.json`: both raw targets frozen from successful `build/WholePatchTarget-001.json`, before every Core/proof attempt. The source has not changed.
- `CHECKPOINT1.md`: expanded actual coordinate checkpoint `build/WholePatchCoordinateConsumer-001.json`, including the literal quotient equivalences and normalization.
- `CHECKPOINT2.md`: complete transition/index and selected producer checkpoint.
- `build/WholePatchMain-001.json`: both full frozen targets, exit0.
- `build/WholePatchConsumer-001.json`: both fully expanded raw consumers and literal Complex.mk normalization, exit0.
- `build/WholePatchAudit-001.json` and full log: **108 owned declarations across all 11 modules**, including 41 generated declarations and the current audit, pass std3/safety. Private declarations are included in the scan (none occurred). Only propext/Classical.choice/Quot.sound are permitted. Axioms, unsafe, partial and implementedBy declarations are rejected. Fourteen exact producers/consumers have std3 axiom reports.
- `FINAL_VERIFICATION.json`: every current source/object/successful receipt pin, full owned inventory, unchanged freeze-before-Core ordering, all attempt snapshot/log/environment hashes, supplied source hashes and 13 coherent existing source/object/receipt supplier pins pass. `environment/verify_packet.py` reproduces this verification.

Official435 version/executable and the unchanged copied bounded wrapper are pinned in `environment/official435.json`. Live guards are 5 GiB RSS / 240 seconds per Lean process, plus finite heartbeats. There were 18 compiler attempts: 11 successful, seven failed, all preserved; no watchdog kills or within-attempt environment changes. Largest observed RSS was 4,417,732,608 bytes. Nonfatal linter warnings are retained. `RUN_ACCOUNTING.json` records the finite 1800-second run.

## Honest remaining DAG

No assigned raw target remains open. This closes the actual whole-patch coordinate and normalized local-index leaf.

The independent DS209 whole-rectangle boundary/excision result and its literal `f(z)=R(re z,im z)e1` assembly remain outside this packet. No full outer-boundary winding theorem is proved here.

Original geometric successors remain: actual adapted native room and finite patch insertion with global separation; a new whole original collar matching the changed inward derivative; complete canonical old/new actualFrontierLift comparison at every physical frontier point, including corners, through the genuine old/new tangent-quotient transport; and the resulting actual signed Whitney integer change. C2's independent native room work is not modified or duplicated. The canonical section and old/new quotient transport obligations are preserved. No DET, Casson or Freedman completion is claimed.

## Host handoff

`PROVENANCE.json`, `SUPPLIERS.json`, and `DIRECT_SUPPLIER_PINS.json` record the inputs and route. `HOST_COMMIT_FILES.txt` lists the exact files; `MANIFEST.sha256` hashes them except its own bytes. All `objects/` files are local only and excluded from host commit. No new commit SHA is claimed.
