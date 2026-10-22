# Original lens round rooms: actual compiled partial packet

Dispatch `0886a00fd`. Exclusive scope:
`research/git_codex/actual_original_lens_round_rooms/`.

**The frozen original finite reflected-room target is OPEN for nonempty families.**
No theorem claiming `originalLensRoundRoomsTarget` is supplied, and no full raw
room consumer is mislabeled as proved. The packet contains actual source-faithful
core proofs, not a successful-map/desired-orientation assumption.

`OriginalLensRoomsTarget.lean` contains the unchanged quantified contract: original
injective interior points, a positive ceiling, a common radius, disjoint original
closed rooms, every old lower/upper boundary parameter, and the literal formula
`center l + (portRadius/a) • star u` on all closed rooms. It compiled and was
frozen before any own core proof source was written. The first three failed
target attempts preserve an import-prefix and missing object-sidecar correction;
the final compiled target is attempt 004. No source library was rebuilt for
these environment corrections.

## Actual proved core

`ExplicitLensStrip.lean` constructs the actual partial diffeomorphism

```
F(z) = ⟨2*Re z-1, 2*sqrt(q)-4*Im z/sqrt(q)⟩,  q=Re z*(1-Re z),
F⁻¹(w) = ⟨x,q/2-Im w*sqrt(q)/4⟩,  x=(Re w+1)/2.
```

Both inverse laws were checked algebraically on the open strips, and both
directions are C∞ there. The inverse used in the proof is algebraically equivalent
to the proposed expression in the SPEC; the printed proposal was not accepted
without checking. Smoothness at either lens vertex is neither needed nor claimed.

`LensStripDerivative.lean` constructs an explicit continuous real-linear derivative
and proves `HasFDerivAt`. `LensStripDeterminant.lean` proves the real matrix has
first row `(2,0)` and lower-right entry `-4/sqrt(q)`, hence actual determinant
`-8/sqrt(q)<0`. The lower-left entry is the explicit derivative evaluated at 1;
its continuous-linear-map formula is given in `stripDerivative`.

`ScaledStripCharts.lean` proves the scaled determinant
`-8*R^2/sqrt(q)` and constructs actual centered/scaled complex and Euclidean
partial diffeomorphisms. `LensEuclideanOrientation.lean` proves the Euclidean
chart derivative and its negative determinant by actual linear conjugacy.
`Complex.orthonormalBasisOneI.repr` is the genuine linear isometry. Its norm and
closed-ball image equations are proved; the sup norm on `ℝ×ℝ` was not silently
substituted for the complex/Euclidean norm.

`LensBoundaryUniqueness.lean` proves that any two comparisons satisfying the
original `BoundaryComparison` agree on the WHOLE original frontier. It includes
both vertices and proves the nonpositive-imaginary-part uniqueness case rather
than incorrectly treating nonpositive as strictly negative. The corollary is
also proved on the SAME complex source with `sameSourceDiskHomeo`.

`OriginalSquareStrip.lean` internally obtains the existing actual square quotient
comparison from `comparison_with_square`, derives strict interior inequalities,
checks the square/strip equation, and proves that this actual comparison equals
`F` at every original interior point. No arbitrary selected comparison is called
smooth. Both old boundary branches retain every original time parameter.

`ScaledOriginalComparison.lean` constructs the actual scaled disk homeomorphism,
retains both boundary branches, the interior strip equation, and agreement with
ANY originally selected comparison on its whole frontier. It proves the literal
`n=0` original-room conclusion with a positive radius below the ceiling, without
a nonempty-family assumption.

`LensInteriorImages.lean` proves the actual strict complex norm bound `‖F z‖<1`
for original interior points. It derives injectivity of the actual finite image
configuration from the constructed homeomorphism. It then genuinely invokes the
sealed finite smooth two-pass transport on those image centers and the literal
standard centers. This yields actual compact support and translation germs on
the image side, with no successful-map input.

`OriginalFiniteCenters.lean` proves closed-disk preservation from the forward and
inverse support equations, restricts the smooth map to the closed disk, and
constructs an actual original-lens homeomorphism placing every finite original
center at its standard center. It preserves every lower/upper time and the whole
frontier of ANY originally selected comparison. **This is a center-placement
theorem; it does not assert the required positive-radius original room formula.**

`RawLensAnalyticConsumer.lean` gives an exact expanded consumer of the actual strip
inverse/smoothness/derivative/determinant/Euclidean-ball conclusions. It is
explicitly separate from the OPEN raw finite reflected-room target.

## Checks, provenance and handoff

Three real checkpoints are recorded in `CP1_ACTUAL_STRIP_DERIVATIVE.json`,
`CP2_SAME_ORIGINAL_SQUARE_AND_CHARTS.json`, and
`CP3_ACTUAL_FINITE_CENTERS_AND_ANALYTIC_CONSUMER.json`. Their exact declaration
counts and successful gate receipts are in `VERIFICATION.json` and `RECEIPTS.json`.
The final gate covers every owned declaration, including private/generated
declarations and all imported/current audit modules. It checks transitive axioms
against exactly `propext`, `Classical.choice`, and `Quot.sound`, rejects owned
axioms, unsafe/partial/implementedBy declarations, and requires audit modules to
introduce zero declarations.

Every Lean attempt used the actual official 4.35.0 binary, autoImplicit=false,
8 million heartbeats, a finite 240-second watchdog and a 5 GiB per-process RSS
ceiling sampled through macOS `proc_pid_rusage`. Exact observed RSS, success and
failure counts, and any watchdog events are recorded in the receipts. No aggregate
memory ceiling is claimed. All failed source snapshots, logs and receipts are
retained, including two premature consumers attempted before their prerequisite
module compiled. Current source/object bindings must be taken from the latest
matching successful receipt. Harmless unused-simp-argument linter warnings remain.

`environment/reference-inputs.json` binds 18 selected actual suppliers and true
APIs. Successful upstream compile triples are distinguished from inherited
Mathlib/Poincare object reuse with current successful import. Source and receipt
snapshots are local; no foreign source or object was altered. All manifest entries
of the preceding sealed round-transport packet were verified unchanged.

The named DG manifold-isotopy theorem is not yet available as a compiled module
in the inherited environment. `environment/pending-isotopy-closure.json` records
the exact 92 genuinely missing transitive DG modules and their source hashes.
They are **not built and not consumed**. The packet did not launch a broad
library rebuild, import a desired conclusion, or invent an isotopy supplier.
The local namespace view only supplies the already existing CrossProduct object
and sidecars through read-only links. Its replay script and link inventory are
included; targets are not traversed or whole-bank-hashed.

`host_commit_files.json` is the exact host list and **excludes all objects and
object namespace directories**, as requested. `MANIFEST.json` binds the listed
regular source/evidence files; object hashes remain in their actual receipts and
bindings. No Git, new model dispatch, foreign writes, push, account changes or
host commit for this packet is claimed.

## Exact remaining DAG

1. Make the named actual compact supported partial-diffeomorphism isotopy API
   available on official 4.35 with the required scoped provenance/safety checks,
   without rebuilding unrelated modules.
2. At each original point, compare the proved centered/scaled strip chart with
   `u ↦ q_l+star u`. Supply the latter actual chart/determinant, choose genuine
   disjoint target neighborhoods, and internally choose common source closed
   balls whose images under BOTH charts lie in their assigned neighborhoods.
3. Invoke the actual isotopy producer, then compose finitely many endpoints with
   disjoint compact supports. Prove every full-ball equation survives all other
   corrections. This is the missing original reflected-germ rectification.
4. Compose that rectification with the already actual finite image transport;
   choose a positive common original radius below every produced germ,
   separation, interior and user ceiling. The current image-side transport alone
   does not prove a translation in the original source coordinates.
5. Produce and finitely compose the actual supported positive radial expansions
   in disjoint standard neighborhoods, from radius `a` to literal `1/4`.
   Derive the exact original closed-room formula and prove the frozen target
   and its literal expanded full-room consumer. Retain the SAME selected-e whole
   frontier equations already proved here.
6. Supply the SAME-G consumer using the actual original center/interior
   producers. It must consume the completed room producer; it is not provided as
   a conditional success wrapper here.

Root owns the separate radial outer-boundary strengthening, outside/trace and
complete quotient assembly. The explicit conjugation must remain in BOTH base
and normal factors in that downstream comparison. The corrected whole-solid-
torus framing comparison, zero Whitney framing obstruction, embedded/disjoint
disks, filled Casson construction, DET, geometric cancellation, same-W product
and the original theorem remain unproved by this packet.
