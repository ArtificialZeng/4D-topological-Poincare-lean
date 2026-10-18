# Independent review of frozen Casson resume-006

**Bounded PASS. No defect was found in the stated mathematical results.** All
seven complete frozen sources compiled freshly with official Lean 4.35.0 and
zero target diagnostics. Native axiom and safety inspection passed for all
**195 compiled declarations**, including all **76 private/generated names**
and the auditor's six declarations. Only `propext`, `Classical.choice` and
`Quot.sound` occur. Root retains acceptance and integration.

The reviewer (gpt-6.1-sol, max) authored none of these Lean targets. All seven
sources, HANDOFF, SPEC, verification and source/artifact manifests were read.
Root's initial reverse-disk paper proposal was read as a proposal, not a proved
premise. Only new files under this resume-009 were written. No child agents,
research skills, external messages, publication, author edits, canonical or
reference edits, toolchain/dependency/config changes were used. Casson007 was
not read, imported or credited. The original Poincare formalization is incomplete.

## Actual proved mathematics

The immediate closed consumers are in `Poincare4D.ReverseClasp`:
`frozen_parallel_homology_sum`, `actual_normal_local_homology`,
`localizedDiskClass_eq_origin`, and `meridianAt_homology`.
They take the Boolean sign, finite puncture index where relevant, and an
arbitrary actual circle H1 class where relevant. They do not take ZeroFraming,
a desired local class value, a generator, a nonzero-meridian theorem, a linking
formula, or a wanted geometric comparison as input.

**Reverse disk and exhaustive intersections.** The actual map uses
rho=1+(s²-t²)/200, X=rho*s, Y=rho*t and
M=1/2+Y/8+i*eps*(X*Y+s*t/100)/8 in the original closed complex unit disk.
Its height is the original sqrt(1-|M|²), and its phase is the original
Circle.exp((3*pi/2)*X). The proved |M|<=4/5 supplies actual sphere membership
and continuity. `reverseDisk_boundary` is literal equality with the unchanged
`sphereParallel b`. This is a continuous disk MAP; no embedding or Seifert
surface is asserted.

`core_intersection_iff` retains all normal and phase equations. If t is nonzero,
the equations and rho>=199/200 give |x-X|<=1/50. Exact phase periodicity gives
x-X=(4/3)*m with integer m, hence m=0, then s=x=0. But the remaining circle
condition requires |y|=1 while |rho*t|<1. Thus every intersection lies on the
real diameter. With y=0 and x=+/-1, the actual interval bounds exclude every
other phase period.

| k | Cubic level | Actual core point | Root interval | Phase shift |
| --- | ---: | ---: | --- | ---: |
| 0 | 1 | 1 | (9/10,1) | 0 |
| 1 | -1 | -1 | (-1,-9/10) | 0 |
| 2 | -1/3 | 1 | (-1/3,-3/10) | 4/3 |
| 3 | 1/3 | -1 | (3/10,1/3) | -4/3 |

The cubic s+s³/200 is proved strictly increasing on all real numbers. IVT
proves existence at these four levels, and strict monotonicity proves
uniqueness. Choice selects from those proved existences; no numerical root,
root equation, uniqueness, or finite-preimage condition is an input. Every
branch is attained, and `disk_hits_core_iff` proves the ENTIRE actual core
preimage is exactly the four distinct interior punctures.

**Direct target assembly.** The open four-puncture complement A in the disk
maps to the ORIGINAL CORE COMPLEMENT, by the exact preimage theorem. The
original boundary misses the punctures and maps to the literal unchanged
`parallelInComplement b`. Pairwise puncture distance>=1/2, radius-1/1000 open
ball disjointness, openness of A and the covering condition are proved.
Actual relative excision and its component law therefore apply without an
assembly certificate input. The contractible-disk connecting isomorphism
constructs the actual disk relative class from the actual boundary class.
The concrete finite coproduct gives its four actual local relative classes.
Connecting naturality proves

```
Hmap (parallelInComplement b) c
  = sum_k localContribution b k (localDiskClass c k).
```

This is directly the requested target group H1(SphereThree minus core_b).
It does not exchange core and parallel complements or require link-order
symmetry, Alexander duality or a detection theorem.

**Literal reflected normal coordinates.** For x_k=Re(corePoint k),
d_k=x_k-level k, the recovered tube parameters use
B_k(z)=X(z)+d_k+iY(z) and
N_bk(z)=|B_k(z)|-1+i*eps*(d_k*Y(z)-Re(z)*Im(z)/100).
The imaginary sign compensates for the frozen tube's complex conjugation,
which occurs for BOTH Boolean signs. The old disk radius is 1/100, the frozen
parallel normal radius is 1/200, and neither is changed. The corrected
exponents remain -2 for false, +2 for true. Actual radial/phase recovery and
the exact shifts above prove `reverseDisk_in_tube` pointwise in original
coordinates. This is not an assumed tubular comparison.

The explicit open `normalDomain` contains the actual root, lies inside the
disk and its puncture ball, requires B_k nonzero, and keeps |N_bk|<1/100.
All continuous parameter maps and subtype premises are supplied there.
`normalCoordinate_zero_iff` follows from the global preimage theorem and
puncture separation. Thus intermediate size/nonzero hypotheses of the generic
factorization lemma are genuinely produced. No ambient open-chart
homeomorphism is asserted by that parameter recovery.
`meridianAt_homology` proves equality of the actual radius-1/200 normal-circle
H1 maps at all core parameters using the actual tube torus and product H1
maps. It assumes no meridian generator or nonvanishing.

**Actual local H2 sign action.** The full REAL Frechet derivative of N_bk at
the real root is proved, with diagonal entries

```
a_k = x_k*(1+3*root(k)^2/200)
b_bk = eps*(d_k*(1+root(k)^2/200)-root(k)/100).
```

Both entries are proved nonzero and an inverse real continuous linear map is
constructed. The determinant is computed in the actual (1,i) real basis.
Its signs are (-,-,+,+) for false and (+,+,-,-) for true, in the actual reflected
normal input coordinates. These are not merely numerical determinant reports.

`actual_normal_local_homology` applies the native derivative-to-relative-map
comparison to the ACTUAL centered normal map, with actual zero value,
HasFDerivAt, continuity and neighborhood hypotheses proved. It constructs a
positive ball inside normalDomain, the restricted actual map h, and its
punctured pair condition. Restriction naturality and the actual local excision
isomorphism J give h_* composed with J^{-1}=A_*. The native linear-equivalence
local-homology theorem and finrank_R(C)=2 then give localSign(b,k) times identity
on H2(C,C-minus-zero;Z). Relevant native theorem statements and proof mechanisms
were inspected. No local degree or homology-value premise is supplied.

**Whole-class normalization.** `localizedDiskClass k c` pushes the WHOLE disk
relative class along p->p-root k into (C,C-minus-zero). This is a valid pair map
because A excludes root k. `originDiskClass c` is defined by the actual plane
connecting isomorphism and the ordinary circle inclusion. The explicit
homotopy q->q-t*root k stays nonzero since |root k|<1. Actual connecting
naturality and homotopy invariance prove `localizedDiskClass_eq_origin` for
arbitrary c. No numerical generator or desired complement value is hidden in
that definition. Detailed inspection is in [REVIEW_NOTES.md](REVIEW_NOTES.md).

## Exact limitations

Localization of the WHOLE disk class is **not** an identification of the
separately extracted kth excision summand. The packet does not prove that the
other three summands vanish after localization, nor identify/shrink the kth
summand to the ball supplied by the local H2 theorem. It also does not compose
the actual tube factorization with the punctured boundary, eliminate its
longitude coordinate and compare the normal boundary radially with the fixed
radius-1/200 common meridian. Those are the two stated composition gaps.

Accordingly no theorem here proves

```
localContribution b k (localDiskClass c k)
  = localSign b k • Hmap (ClaspHomology.normalMeridian b) c.
```

ZeroFraming is not proved. The sign pattern is a genuine local-H2 action but
is not yet the final contribution calculation. Whitehead recognition,
Casson standardness, framed generator-seam/retained-torus recognition and the
original Poincare theorem remain separate. These unasserted results were not
demanded as additional acceptance conditions. No circularity or assumption of
the intended output was found in the bounded producers.

## Fresh gate, ownership and loader

The gate mechanically adapts the accepted resume-008 gate, whose base is the
accepted casson_clasp_intersection_independent gate. Their exact source hashes
and adaptation diff are retained. This run's gate completes successfully as
one script; every recorded stage exits0. All seven target objects were absent
initially and built with official Lean4.35, explicit own -o, and no shared
object writes. All seven reproduce the author final object hashes exactly.

| Module | All compiled | Private/generated |
| --- | ---: | ---: |
| ReverseClaspDisk | 25 | 10 |
| ReverseClaspIntersections | 30 | 11 |
| ReverseClaspAssembly | 36 | 7 |
| ReverseClaspNormalCoordinates | 36 | 13 |
| ReverseClaspLocalHomology | 35 | 15 |
| ReverseClaspClassNormalization | 27 | 15 |
| Audit006 | 6 | 5 |
| Total | 195 | 76 |

The native census enumerates ownership by actual compiled module after turning
export filtering off. All public/private/generated declarations are included,
including Audit006 itself. Native collectAxioms permits only the standard three
axioms; own axioms, unsafe/partial declarations and implemented-by overrides
are rejected. The independent helper owns zero compiled declarations, checked
natively. The independent census, author auditor rerun against fresh objects,
and frozen author census agree exactly. Full names, flags and axiom sets are saved.

The final LEAN_PATH begins with new `resume-009/objects`, then exactly:

1. Accepted005 `periodic_lift/resume-008/objects-fresh2`, verification SHA256
   `a7010b0ac6c4f0c1c7eda86199b209ffb35da790a01eedad1cb9f7b295d302af`.
2. Accepted004 `research/parallel_codex/casson_clasp_intersection_independent/objects`,
   verification SHA256 `7b8caf8913c86b84dabf40e3ef80075762763d3111c079813d30969c25498799`.
3. Accepted003 `periodic_lift/resume-005/objects`, verification SHA256
   `1b14dfd9d5d6a7a149c17eed6c18b22c2ed0b94a1fb5048fecbf301246907f92`.

Only the original configured native caches follow these prefixes. All three
root receipts, exact source/object pairs and hashes were validated. No author
or development target prefix, author old research object prefix or Casson007
prefix is present. The author HANDOFF's pending005-review label is historical;
this review uses its actual subsequent ROOT_ACCEPTED peer and receipt.

The measured native loader is **6,970**, exactly the recursive real-source
header closure; the number was not forced. It consists of seven fresh targets,
13 accepted research objects, 6,940 already-accepted native objects and ten
additional existing configured native objects. The ten additional modules are:

```
DifferentialGeometry.External.CanonicalTopology.Analysis.LocalDerivativeHomotopy
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainMaps
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Cochains
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism
DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeZero
```

Their exact full source/object, binary-header-prefix and present companion
hashes are in `additional-native-closure.json` and `cache-reuse.json`. All
6,963 reused objects match frozen author object hashes. Three of the ten new
native source hashes also occur in the author's scoped/direct source records;
the other seven full source hashes are independently recorded and preserved
here, not represented as previously source-frozen by the author. All ten are
existing native-cache dependencies, reused read-only rather than rebuilt or
claimed to receive a new complete native-dependency declaration audit.

All **66,361** fixed source/object/companion/config/evidence hashes agree
before/after. All 81 fixed author artifacts and 302 prior worker artifacts in
the current preservation scope remain unchanged, including the accepted008
freeze and root receipt. Only the author's mutable event stream differs from
its pre-final-message artifact manifest and is recorded separately. The
historical snapshot also included the root-owned current CLI process.json,
which had changed before this assignment; its exact old/current hashes are
recorded separately and it is excluded from frozen-proof preservation. No
frozen mathematical source or proof evidence changed.

STEERING.md was read at the start and again at handoff. It remains the stale
resume-007 instruction; the later explicit review assignment and resume-009
RESUME.md govern. Root acceptance of this packet is separate.

Primary evidence: [verification.json](verification.json),
[compiled-declarations.json](compiled-declarations.json),
[compiled-declaration-safety-flags.json](compiled-declaration-safety-flags.json),
[actual-loader.json](actual-loader.json), [gate.log](gate.log),
[SOURCE_FREEZE.json](SOURCE_FREEZE.json), [hashes-before.json](hashes-before.json),
[hashes-after.json](hashes-after.json),
[native-author-provenance-comparison.json](native-author-provenance-comparison.json),
and [FINAL_REVIEW_FREEZE.json](FINAL_REVIEW_FREEZE.json).
