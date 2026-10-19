# NATIVE-JOINT-SUSPENSION — arbitrary-H actual native compact suspension

Owner: Codex proof-engineering subagent (not external Claude), `agent/codex`.
Exclusive scope: `research/git_codex/native_joint_suspension/`.

Proof and actual verification commit: `39473dcb0a9caabcc416fa978dd98cb584fa2866`.

## CP1 — the ACTUAL time derivative is supplied and proved smooth

`parameterDerivative I H z := mfderiv (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) H z (0,1)`.
`parameterDerivative_smooth` proves this is C∞ for ANY joint C∞ H on a native
model with boundary, using H's genuine tangentMap composed with the genuine
smooth global time-direction section `(0,1)` and its real target fiber.
`parameterDerivative_hasDerivAt` produces the original fixed-x scalar derivative.
The existing `parameter_rate` proof supplies its fixed-x inclusion chain rule;
scalar differentiability itself follows from the proved smooth time slice.
Neither dtH smoothness nor a HasDerivAt coefficient is accepted as an input.
Only the external parameter line is boundaryless.

## CP2 — actual compact suspension on the original capped W×R

`exists_general_comparison_suspension U H hH ε hε hK V` produces
`Nonempty (GeneralComparisonSuspension U H ε)` from exactly:

- original P with Euclidean4 charted/smooth structure and T2;
- original U and `W := CappedCylinder U` with native-Icc model;
- `[SigmaCompactSpace W]`, arbitrary joint native-C∞ H, and ε > 0;
- compactness of the ACTUAL strip `K = {|H| ≤ 2*ε, s ∈ [0,1]}`;
- the already proved ACTUAL `V : SpatialFamilyField U H K`.

There is NO single-critical InteriorRounding datum, affine-in-time formula,
chosen cutoff, desired suspension or desired flow input.

The proof uses the EXISTING native compact cutoff producer to construct χ=1
on K, 0≤χ≤1 and compact tsupport χ. It forms the actual compact spatial
`active := Prod.fst '' tsupport χ`, then constructs ρ=1 on
`active × [-1,2]`, 0≤ρ≤1 and compact tsupport ρ. It retains the literal field

`Z(z) = (χ(z) • (dtH(z) • V.V(z)), ρ(z) * temporalCutoff(z.2))`.

The actual smoothness, compact support, original end tangency, time bounds,
time-unit-on-active statement and spatial-zero-outside-active statement are
all proved. On EVERY point of K, the actual joint level rate is zero because
its spatial contribution is -dtH and its time contribution is +dtH. The
original arbitrary-H scalar derivative comes from CP1, not an assumed affine
comparison coefficient.

## CP3 — real completeness, reusing existing ODE mathematics

`GeneralComparisonSuspension.hasProductCompleteSolutionFamily` directly consumes
EXISTING `ProductCompleteness.exists_product_complete_solution_family` with the
actual Z smoothness, original end tangency and compact support. It gives a
REAL complete integral-curve family on the SAME original W×R with the existing
flow law, both-original-end preservation, support preservation, stationarity
outside tsupport Z and local joint smoothness. No replacement boundaryless
atlas and no assumed product flow are introduced. No ODE proof was rewritten.

## Precise difference from the old single-critical comparison

The reused `resume-008/ComparisonSuspension` depended on one old
InteriorRounding and used its affine coefficient and a proved deep separation.
The new structure accepts the ACTUAL arbitrary-H spatial producer and the
ACTUAL compact parameter strip; CP1 supplies the coefficient honestly.
There is deliberately NO `spatial_zero_deep` or deep-fixing conclusion, since
root has not yet supplied that separation for the simultaneous actual family.
There is no original upper-sublevel homeomorphism or relative full comparison
claim. Completeness of the actual suspension is not itself such a comparison.

## Reuse and verification

The original `NativeSuspensionFields`, `NativeCompactCutoffs`,
`NativeComparisonRates` and `ProductCompleteness` mathematical APIs are reused.
The actual cutoff assembly follows their existing construction. No existing
source, architecture or completion estimate was modified. Source references
and the actual first import object paths are recorded in provenance.json.

Official Lean4.35 receipts `JointParameterDerivative-003`,
`GeneralComparisonSuspension-001`, `GeneralSuspensionCompleteness-001` and
`Audit-001` all returned exit0. The audit checks all FORTY-SEVEN owned
declarations across the three new mathematical modules. They compile with
zero warnings and only the standard three transitive axioms. The owned audit
covers every new source's generated/private constants, structure declarations,
projections and proof terminals; it rejects nonstandard/owned axioms,
unsafe/partial/implementedBy, and prints exact terminal types. Actual successful
receipts, source hashes and audited count are frozen in VERIFICATION.json/build.
Failed author attempts are distinct from accepted successful source receipts.

## Next actual consumer

Root can feed the actual normalizedFamily, compact strip and newly produced
SpatialFamilyField into this producer, then use its actual complete Z family
for the original moving-level comparison. Deep-fixing, global hitting-time
comparison, original upper-sublevel recognition, proper products, handle
cancellation, DET, smoothing and original Poincare completion are NOT claimed.
