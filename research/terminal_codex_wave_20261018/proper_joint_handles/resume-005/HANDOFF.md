# Resume005 author handoff — native full-neighborhood flow and completeness

**Bounded gate complete; frozen pending independent review.** The original
Poincare formalization and the entire original regular-slab homeomorphism are
still incomplete. This is author verification, not an independent PASS.
Model/effort recorded: gpt-6-astra / ultra. Writes are confined to resume-005.
No earlier source/evidence, native/canonical object, toolchain or configuration
was changed. No child agent or external submission was used.

## Actual mathematical result

`Poincare4D.NativeBoundaryFlow.exists_actual_joint_handles_and_native_complete_dynamics`
in `ActualNativeCompleteDynamics.lean` consumes the ROOT_ACCEPTED resume004
producer with the same original h, p, c, hc. It retains every literal original
U/W/g/f₀/f₁/K/ℓ/D/R/S witness, nonempty cap, end proper retractions, all five
controls, full lower-attaching formulas and simultaneous joint handles. It
also retains both prior regular-field and native-local-dynamics predicates.

For every original closed band [a,b] with a<b and no critical points in all
three actual strata, `HasNativeRegularSlabCompleteDynamics U g a b` now
provides ONE V satisfying every original whole-slab field condition together
with the prior native dynamics and the new complete solution family.
`has_native_regular_slab_complete_dynamics` destructures the existing field
witness and reuses that identical V. It does not input a flow, extension,
confinement, common neighborhood or completeness certificate.

The central geometric outputs are:

- `exists_capped_boundary_joint_integralCurves`: uniform-time joint smooth
  native solutions on an OPEN neighborhood in the FULL original W at either
  boundary, including nearby interior initial points.
- `exists_capped_joint_integralCurves`: the same statement at EVERY original
  point. The interior branch derives its ambient chart ball from the actual
  point's interior status, without a Boundaryless W assumption.
- `exists_capped_uniform_local_time`: a finite cover of the EXACT compact
  `tsupport V` yields a uniform positive time for every point; off that
  support, the solution is proved stationary.
- `exists_capped_global_integralCurve`: native compact-support completeness.
  The UniformTime gluing proof now uses the accepted native uniqueness at its
  two uniqueness calls. No Boundaryless instance is installed.
- `exists_capped_complete_solution_family`: a single actual all-time family
  with the native differential equation, initial identity, flow law, separate
  original bottom/top membership iffs, support membership iff, stationarity
  outside support and full-W joint smoothness near (0,p) for every p.

## How the boundary gap was closed

`NativeHalfspaceCoordinates` constructs the explicit continuous linear
coordinates L on the EXISTING native ambient model and identifies its range
exactly with the closed halfspace. It proves the original boundary chart
center has zero normal coordinate and derives a relative chart neighborhood
from the actual target's relative openness.

`NativeChartExtension` defines the exact coordinate expression of the SAME V
using the actual tangent trivialization and chart inverse. Native smoothness
proves its `ContDiffOn` hypothesis. The real existing
`DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary`
then supplies an actual smooth extension and its agreement. No ambient ball
inside a native boundary chart is assumed.

`CappedCoordinateTangency` derives zero coordinate-normal component from the
actual end solutions and their native derivatives. `CappedAmbientExtension`
uses a smooth cutoff to obtain a genuine globally smooth ambient extension
whose normal component vanishes on the hyperplane. The ambient local ODE is
then constructed by the existing Euclidean producer. Horizontal boundary
solutions and local uniqueness prove hyperplane invariance; connected-time
arguments prove halfspace confinement. Shrinking a true ambient flow domain
proves chart-target confinement. `NativeCoordinateTransport` proves the
inverse-coordinate derivative identity in the unchanged native atlas.
`CappedBoundaryLocalFlow` combines these into the full-W joint family.

The original compatible puncture smoothing c/hc remains a genuine explicit
input. There is no new smoothing hypothesis and no boundaryless atlas on W.

## Verification and reuse

Official tool: Lean 4.35.0, arm64-apple-darwin24.6.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

- 22 fresh whole-source compilations: 15 own mathematical modules, 5 unchanged
  reference prerequisites rebuilt only into this task's prefix, 2 audit modules.
  Every exit code is 0; every compilation has zero warnings. The 20 mathematical
  and reference compile logs are empty. Development logs are separate from the
  fresh verification evidence; reported warning counts refer to the fresh builds.
- Native `Lean.collectAxioms` audits all 223 compiled mathematical/reference
  declarations with no public-name filtering: 54 own declarations (including
  4 private and 18 internal/generated), and 169 unchanged-reference declarations.
  Across both groups there are 122 private and 156 internal declarations;
  these categories overlap. Only propext, Classical.choice and Quot.sound occur.
- The two compiled audit modules are additionally inspected by a native stdin
  reader. Neither exports any declaration. No new axiom, sorry/admit, unsafe,
  partial or implemented_by is present in compiled task/reference source.
- Native `findOLean` records and checks all 7,181 actual loader paths against
  the resolved sources and exact objects; 7,183 source headers were resolved.
  Development objects are absent from the verification search path.
- 61,368 tracked source/object/tool/config/evidence hashes are identical before
  and after the fresh build. Frozen resume003 and resume004 sources/evidence
  and all imported research/native prerequisites remain unchanged.

Use `evidence/environment.json` for the exact official compiler, native cwd
and LEAN_PATH. Reusable new objects are `evidence/objects/`. Source hashes are
`source-sha256.json` and `source-sha256.txt`; own object hashes are
`evidence/compiled-artifacts-sha256.json`. The five exact unchanged reference
source hashes are in `verification.json`. `evidence/actual-loader-provenance.json`
records every imported source/object pair and its hashes. Exhaustive declaration
rows are in `evidence/all-compiled-declarations-axioms.json`.

`verification.json`, `verification-run.log`, `evidence/runs.json`, the native
axiom-audit logs and the auxiliary-reader log contain the author evidence.
The `SPEC.md` is the initial specification; `progress.json` records the final
bounded scope. Root alone owns acceptance and integration.

## Exact remaining work

`GAP.md` gives the next signature and the actual same-W consumer. The complete
family has only been proved jointly smooth near time zero on full-W
neighborhoods, not jointly continuous for arbitrary (t,p). The latter should
follow from a finite support cover, stationarity on the open complement and
the proved flow law; it is not an added hypothesis here.

The entire-slab map must still be constructed:
`H(x,t)=Φ x (a-t)` from the original a-level × [a,b], with inverse
`z ↦ (Φ z (g z-a), g z)`. Its band confinement and rate identity must be proved
from the retained global derivative bounds and whole-slab dg(V)=-1. Neither
this homeomorphism nor full handle crossing is claimed. No lower-sublevel-plus-
one-handle substitute has been introduced. Freedman product/DET, compatible
smoothing and the original theorem remain incomplete.

Latest STEERING was read at handoff: resume004 is now ROOT_ACCEPTED by
parametric_compactification/resume007; the assignment remains the same-W
full-neighborhood/completeness/product sequence. This deliverable stops at
the coherent native compact-support completeness gate as instructed.
