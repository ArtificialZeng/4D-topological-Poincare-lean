# Independent review: frozen Casson clasp intersection certificate 004

**PASS for the bounded derivative/intersection certificate.** All five complete mathematical sources and the supplied `Audit004` source were independently read and freshly compiled. The calculation is on the original sphere and the same frozen reflected corrected parallel. No mathematical source defect was found. One handoff bound needs a core-versus-whole-tube qualification, described below. The intrinsic homology target remains unproved.

The reviewer authored none of the six targets. All writes were confined to this independent review directory. No target, prerequisite, canonical file, existing evidence, root state or dependency configuration was changed. No new agent, publication or canonical integration was used.

## Exact mathematical content

`SphereThree` is the literal subtype of `ℂ × ℂ` satisfying `‖z‖²+‖w‖²=1`. It is the genuine Euclidean sphere equation, with the accepted `StandardKirbyReference.realCoordinates` ordered `(Re z, Im z, Re w, Im w)`; it is not the native product sup-norm sphere.

For `ε=1` when `negative=false` and `ε=-1` otherwise, the map of the ordinary closed complex unit disk `p=s+it` is

```text
N = 1/2 + t/8 + i ε s t/8,
F(p) = (sqrt(1-|N|²) exp(i(3π/2)s), N).
```

The source proves the uniform normal bound, actual sphere membership, continuity, and literal equality of the boundary restriction to the frozen original core. This is a **disk map**: `spanningDisk_not_injective` proves equality at the distinct interior parameters `p=2/3` and `p=-2/3`. It cannot be used as an embedded Seifert surface.

The parallel is not replaced by a simpler chosen curve. The old original-domain correction, its `-2/+2` exponent, the full normal-disk scaling and actual disk conjugation remain in its definition. `reflected_parameter` derives the polynomial formula from exactly that reflected old parameter. For `q=x+iy` on the actual circle,

```text
ρ = 1+(x²-y²)/200, X=ρx, Y=ρy,
M = 1/2+Y/8+i ε(XY+xy/100)/8,
P(q) = (sqrt(1-|M|²) exp(i(3π/2)X), M).
```

`intersection_iff` proves that equality of the two actual original `ℂ²` values is equivalent to all three equations `t=Y`, `sY=XY+xy/100`, and equality of the longitude phases. Positive height justifies cancellation of the first-coordinate radial factor. Both implications are proved; projected coincidences alone are not substituted for intersection.

The phase theorem gives `s-X=(4/3)m` for an actual integer `m`. For `y≠0`, cancellation of that nonzero coordinate in the height equation and `ρ≥199/200` force `|s-X|≤1/50`, hence `m=0`, then `x=0` and `y=±1`. For `y=0`, the actual disk bound forces the single possible integer `m=-1` at `q=1` and `m=1` at `q=-1`. Each listed pair is separately proved to satisfy the original equations. The actual intersection subtype is defined by those original values before its enumeration, and `intersectionEquiv : Fin 4 ≃ Intersections negative` proves injectivity and exhaustive surjectivity.

| Parallel parameter `q` | Disk parameter `p` | Actual derivative determinant |
|---|---|---|
| `1` | `-197/600` | `ε·81π/2560` |
| `-1` | `197/600` | `ε·81π/2560` |
| `i` | `i·199/200` | `-ε·3π/12800` |
| `-i` | `-i·199/200` | `-ε·3π/12800` |

All four disk parameters are strictly interior. The derivatives in the matrix are proved `HasDerivAt` derivatives of the actual disk and parallel lifts: first the `s` and `t` disk directions, then the positive circle parameter `q=exp(iθ)`. Independent algebra gives the same determinant formula

```text
ε (3π/128) ((X-s)Y' + (x²-y²)/100).
```

All four determinants are nonzero. Thus the sign definition's negative branch is never applied to a zero determinant on the actual intersection type. The Fintype for that whole type comes from the proved bijection, and `actual_intersection_sign_sum_zero` sums over every actual parameter pair. Its values are `+,+,-,-` for `negative=false` and the reversed signs for `true`. This is a symbolic kernel proof, with no diagnostic sampling used.

## Original outward orientation

`ambientChart_original` identifies the cylindrical parameterization with the accepted original real coordinates. The source proves the actual angular and two normal coordinate derivatives of

```text
Φ(α,a,h) = (r cos α, r sin α, a, h), r=sqrt(1-a²-h²).
```

Under `a²+h²<1`, the radius is positive and the matrix whose columns are `(Φ, ∂αΦ, ∂aΦ, ∂hΦ)` has determinant exactly **+1**. The first column is the outward radial unit vector. The listed intersections satisfy the chart bound, and the exhaustive equivalence transfers this to every actual intersection. `intersection_frames_agree` proves exact equality of the disk and parallel ambient frames even when their real angle lifts differ by a full turn. There is no hidden normal or angular-lift reversal in the computed signs.

The compiled statements are coordinate derivative, determinant, chart-bound and frame-agreement statements. They are not a library theorem about oriented fundamental chains, a singular-homology intersection pairing, or a separately instantiated transversality predicate.

## Actual gluing markings and the documentation qualification

The original native sources and complete bodies of `parentComparison_restrictedTube`, `filledToReference`, and `DifferentialGeometry.Topology.adjunctionHomeomorph` were read. `referenceTube_value` gives

```text
(sqrt(1-|w|²) phase(θ), w).
```

At normal zero its core is **`R={(z,0):|z|=1}`**, as also proved by the accepted `mem_range_core_iff`. The region `StandardDottedComplement.carrier ε` removes the first-coordinate slice neighborhood: its deleted standard slice is `z=0`, with boundary **`D={(0,w):|w|=1}`**. These are distinct coordinate circles. Calling `R` the dotted component would change the marked pair. Calling them the meridian/Hopf partner circles is a mathematical interpretation of these explicit coordinates, not a new compiled theorem in 004.

The gluing consumer uses the complete generator disk parameters, not only its center. Its seam equivalence is the actual angular shift together with the unchanged normal coordinate, and its cell map extends that shift over the attached disk. The generic adjunction theorem requires both whole seam equations. Nothing in this intersection calculation supplies a new ambient relative comparison, reparameterization extension, preferred longitude transport or Whitehead recognition. The existing finite/infinite comparison results remain closed results with their stated hypotheses; they are not pending holes discharged by this certificate.

**One handoff wording qualification:** the stated lower bound `Re(w)≥3/8` is proved for the **core curve**. It is false for the whole `correctedCandidate` solid torus. In the raw tube choose `q=-i` and normal parameter `u=1/100,v=0`; its real second coordinate is `299/800<3/8`. Reflection leaves this real parameter unchanged, and the old range theorem places this point in the whole corrected candidate. This counterexample is a direct algebraic reviewer inference from the read formulas, not a newly compiled target theorem. The actual compiled whole-tube lower bound is `Re(w)≥1/3`, which is still greater than `1/4`.

Consequently the proposed separation argument remains valid: the core, and even the whole candidate tube using the weaker bound, lie on one side of `Re(w)=1/4`, while the whole actual reference tube has `Re(w)≤|w|≤1/8`. In the original Euclidean `S³` this level is a round `S²` and separates the two components `R` and the candidate core. The split-pair consequence is a mathematical inference, **not** a compiled ambient-isotopy/split-link theorem in 004. It does not identify the intended pair `(D, candidate core)` with the historical marked Whitehead pair. This documentation qualification does not affect any proved intersection statement.

The primary Freedman page images at printed pp.377,378,380,394,395 were viewed. They distinguish preferred framing from the raw plumbing product, retain marked material through cancellation, and give a pair statement. They do not supply a formal comparison identifying this particular analytic candidate or its parallel. No arbitrary preselected parameterwise smooth isotopy was introduced as an additional necessary hypothesis.

## Intrinsic target and remaining gap

The native definition of `integralSingularHomology` and its induced map was checked: it uses Mathlib's actual integral singular chain complex and homology functor. `ClaspZeroFraming` builds the frozen nonempty parallel into the complement of the actual core in this original `S³`, using the old proved disjointness, and defines

```text
ZeroFraming b := ∀ c : H₁(Circle;ℤ), (parallelInComplement b)₍*₎ c = 0.
```

This is an actual homology-vanishing target, not an integer defined as a linking number, a renamed winding calculation, or a supplied hypothesis. **No theorem proving it occurs in these targets.** The disk map actually meets the parallel at the four displayed points, so it is not a disk into the parallel complement. Passing to oriented chains/intersection duality, identifying the signed count with a functional on the appropriate complement homology, proving it detects this class, and handling link order remain a genuine bridge. An actual bounding integral chain in the core complement would be another route. No such bridge or chain is certified here. Signed sum zero is therefore not counted as an accepted `H₁` class-zero theorem.

## Independent kernel, loader and preservation gate

Official Lean **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, completed session **13633** with exit zero. The independent objects directory was initially absent. All six complete frozen sources compiled into this directory with empty logs: zero warnings and zero errors. No author 004 object or development directory was on the loader.

| Fresh target | All owned declarations |
|---|---:|
| `ClaspSpanningDisk` | 39 |
| `ClaspFourIntersections` | 32 |
| `ClaspIntersectionSigns` | 49 |
| `ClaspAmbientOrientation` | 29 |
| `ClaspZeroFraming` | 11 |
| `Audit004` | 4 |

The five mathematical sources own 160 constants; the supplied command auditor owns four. The separate independent native audit enumerates all **164** by actual owning module with exporting disabled, without a namespace or public-only filter. There are 72 internal declarations and 92 remaining declarations; no target private declarations are present, and the same filter would include them. Recursive `Lean.collectAxioms` permits only `{propext, Classical.choice, Quot.sound}`. Own axioms, unsafe/partial declarations and `implemented_by` are rejected. Exact names, owners, flags, axiom sets and all six fresh object hashes agree with the frozen author evidence. That comparison does not replace the independent compilation.

The actual loader has **6,951 modules**: fresh six, five imported research prerequisites, and 6,940 native modules. Every selected path/hash agrees with the recursively resolved original source headers, including implicit `Init`. The five old research modules are loaded from the independently accepted `periodic_lift/resume-005/objects`; every original source SHA and compiled object SHA matches both that peer's actual loader and the frozen resume-003 author counterpart. The exact peer verification SHA is `1b14dfd9d5d6a7a149c17eed6c18b22c2ed0b94a1fb5048fecbf301246907f92`, with the existing `ROOT_ACCEPTED_BOUNDED_SCOPE` receipt. Different author/peer paths are not treated as different proof contents when their exact hashes agree.

Every reused native source/object pair also matches that accepted peer closure. No additional native dependency was needed. Old libraries and resume-003 were reused read-only, not freshly rebuilt or presented as new nonauthor proof reviews. All **65,937** tracked source, cache-family, compiler, configuration, primary-source and control hashes remain equal before and after the gate. All eleven frozen predecessor artifacts were separately matched to their actual files. The author 004 artifact manifest and old peer/root evidence are pinned. Compiler commands, logs, full ownership census, actual loader, complete source closure, prerequisite provenance and before/after hashes are retained here.

This accepts only the frozen 004 disk-map/four-intersection/derivative-sign/original-outward-frame certificate and its honest target definition. Preferred zero framing, geometric linking identification, the component-recognition theorem, Casson standardness and the original Poincare theorem remain unproved by this batch.
