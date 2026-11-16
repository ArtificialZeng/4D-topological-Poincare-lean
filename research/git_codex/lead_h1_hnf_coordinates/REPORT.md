# LEAD-CX-HNF-COORDS — completed author verification

2026-11-16, continuation 2. Lead: Claude. All requested Lean terminals are proved
and the official throwing audit passes. Lead integration/acceptance is separate.
The overall four-dimensional topological Poincare project is not claimed complete.

## Exact results

Namespace `Poincare4D.H1.Handle`:

```lean
hnf_coordinatesTarget_holds : hnf_coordinatesTarget
handleNormalFormTarget_holds : handleNormalFormTarget U
handleModelExistsTargetR21_holds : handleModelExistsTargetR21 U
handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode
```

The three H1 results have only the existing ambient parameters
`{P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
[IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}`.
No sign-control, coordinate, domain-regularity, normal-form, collar, tube,
model-existence or neatness supplier remains as an extra hypothesis.

`HNFCMain` supplies every field of the original `HNFCoordinates` record:
smooth map, smooth inverse on the closed image, left inverse, map into the open
model, relative open image, fixed core, face equivalence, both strict bounds and
exact mu0 sign equivalence. All placements are covered, including both half and
mixed placements. The record construction works for every k; the final theorem
specializes it to the frozen range 1 ≤ k ≤ 2 without changing that target.

`HNFCFinal` consists of three one-line accepted-supplier compositions. The actual
`handleNormalFormTarget_of_HNF` signature has three supplier arguments; its
accepted `hnf_domainTarget_holds` argument is supplied explicitly in addition to
sign control and coordinates. The two H1 chain reductions then discharge the
normal-form input of the model-existence and both-mode neatness targets.

## Construction and semantics

See PLAN.md and dev/num/HNFCCheck.py. Define
`r_a(t)=t+41*expNegInvGlue(t-1)/expNegInvGlue(a)` and let q_a be its smooth inverse.
This expanding profile is strictly increasing with positive derivative, is the
identity on t ≤ 1, and sends 1+a to 42+a > 40. Consequently q_a fixes t ≤ 1,
preserves the threshold 1 and maps input radii ≤ 40 below 1+a. Only this bounded
input interval is needed; q_a is an ambient diffeomorphism, not globally bounded.

Normalize x by sqrt(1+norm(z)^2), apply q_a radially, and scale z by
beta=b/(41*(1+b)). This corrects the missing normalization in the initial suggested
formula and keeps z inside the radius-40 open model even for large b. The inverse
uses r_a, inverse transverse scaling and the recovered normalization. Smoothness
at the radial origin follows from the profile being the identity nearby.
Strictly positive scalars preserve fc nonnegativity and fc=0, hence domains and
faces in both directions. The ambient homeomorphism sends the open radius window
to an ambient open set; intersecting with the model gives the exact relative
open-image field. Numerical checks (12000 samples) are diagnostics only; all
properties used by the terminals are proved in Lean.

## Official verification

All commands were run from this scope with the supplied wrappers. No dependency
was rebuilt and no exit-0 module was edited afterward.

| Module | Probe exit-0 run | Official receipt | Exit | Lines |
|---|---:|---|---:|---:|
| HNFCProfile | 006 | build/HNFCProfile-001.json | 0 | 106 |
| HNFCMap | 009 | build/HNFCMap-001.json | 0 | 89 |
| HNFCInverse | 011 | build/HNFCInverse-001.json | 0 | 124 |
| HNFCMain | 013 | build/HNFCMain-001.json | 0 | 107 |
| HNFCFinal | 014 | build/HNFCFinal-001.json | 0 | 28 |
| HNFCAudit | 015 | build/HNFCAudit-001.json | 0 | 88 |

Commands: `python3 dev/probe/run.py dev/probe/<Module>.lean` followed by
`python3 environment/build.py <Module>` for each module. Every official module
succeeded on attempt 001, within the supplied 240 s / 8 GiB caps. Earlier failed
probes and all archived snapshots/logs remain preserved. Runs 001 and 012 are the
lead-prepared import probes, not additional official proof builds.

Throwing HNFCAudit checks the four exact terminal types, including the fully
expanded frozen coordinates target, and rejects missing roots, unknown closure
constants, unsafe/partial/implemented-by owned declarations and nonstandard axioms.
It checks all 105 owned declarations, including generated/private names:
HNFCProfile 26; HNFCMap 19; HNFCInverse 29; HNFCMain 28; HNFCFinal 3.
Its transitive closure contains 54792 constants. Official output:

```text
EXACT_COORDINATES_AND_THREE_UNCONDITIONAL_H1_TYPES PASS
ALL_OWNED_AND_FINAL_H1_SAFE_STD3_CLOSURE PASS
```

All four terminal axiom prints give exactly
`[propext, Classical.choice, Quot.sound]`. There are no additional axioms or
unresolved supplier hypotheses. The audit module is now frozen after exit 0.
Current source, source-after-build, snapshot, object and log hashes were checked
against all six official receipts; see HNFCArtifacts.json.

The read-only frozen HNFStatements.lean SHA256 is
`58391dfdc8f5cfc6ffda8eae702f6feb32ab5a3e4e5aacbc4022526e5a1ac2f4`.
The first three modules retain their accepted AcceptHNFCoordsWIP source hashes.

## Boundaries and handoff

All writes stayed within lead_h1_hnf_coordinates. No network, installs, Git
mutations, session control, subagents, environment edits, or other-worker writes.
All Lean invocations used the supplied probe/build wrappers. No pending Lean
obligation remains in this packet. Import HNFCFinal for the final H1 results;
HNFCAudit is the throwing gate. All source modules remain ≤ 300 lines.
