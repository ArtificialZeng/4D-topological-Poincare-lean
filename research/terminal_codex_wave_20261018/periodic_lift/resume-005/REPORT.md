# Independent review: signed annular clasp candidate

**Recommendation: accept the stated bounded candidate and its proved clauses.** The independent fresh build and declaration census pass. I found no blocking mathematical discrepancy between the five Lean sources and the bounded claims in the handoff. This recommendation does not certify Whitehead recognition, preferred zero-linking framing, Casson standardness, or the original Poincaré theorem. The author explicitly excludes those conclusions; their absence is not a defect in the claimed partial result.

I authored none of the six reviewed target sources. I read the author's `RESUME.md`, `HANDOFF.md`, all five mathematical Lean files, `Audit003.lean`, verification, source hashes, and the relevant native definitions of the ambient sphere/complement, full original torus, disk scaling, phase coordinate, correction twist, and actual finite reference generator.

## 1. Independent kernel and preservation result

All six complete original sources were compiled, unchanged, with official Lean 4.35.0 into this review's initially absent target objects. The exact native path was reused read-only; neither author `objects/` nor `objects-final/`, nor a peer/research target cache, was in `LEAN_PATH`.

| Fresh module | All owned declarations | Internal/private |
|---|---:|---:|
| SignedClaspCurve | 29 | 8 |
| SignedClaspTube | 58 | 19 |
| SignedClaspDiagram | 25 | 9 |
| SignedClaspConsumer | 27 | 8 |
| SignedClaspFraming | 53 | 21 |
| Audit003 | 4 | 3 |
| Total | **196** | **68** |

Every complete target source compiled with zero diagnostics. The independent native census enumerated constants by **owning compiled module**, including the executable author auditor and generated/private names. For every target declaration it checked transitive `Lean.collectAxioms`, `ConstantInfo.isUnsafe`, `ConstantInfo.isPartial`, `Lean.Compiler.getImplementedBy?`, and the axiom-declaration kind. All passed: only `propext`, `Classical.choice`, and `Quot.sound` occur, and none of the four forbidden declaration categories occurs. The source scan also found no `sorry`, `admit`, new `axiom`, `unsafe`, `partial`, or `implemented_by` token.

The actual loader selected all six target modules from the review's own newly compiled objects. All six fresh object hashes also happen to equal the author's certified object hashes; this equality was checked after the independent source builds, not used in place of them.

The native before-loader contains 6,940 modules. The actual target-loader contains exactly those same native modules plus the six freshly built targets, for 6,946 total. Every native selection and object hash agrees before/after. **38,685** source/object/configuration/cache hashes are unchanged. Separately, all **72** tracked frozen author artifacts and **62** earlier reviewer-worker files are unchanged.

The reviewer audit tool initially used an unqualified native API name; that tool-only error is retained in `IndependentAudit005-attempt1.log` and `runs.json`. Qualifying the already inspected API as `Lean.Compiler.getImplementedBy?` fixed the auditor. No author source was altered, and the six successful complete target builds were preserved rather than replaced with snippets.

These are independent checks of the six target modules using accepted native prerequisites. They do not constitute a fresh rebuild or mathematical review of every imported canonical theorem.

## 2. Independent geometry and complete disk

`SignedClaspCurve.lean` defines the center from the actual circle and original complex coordinates. For `q=x+iy`, the second coordinate is

`N_b(q) = 1/2 + y/8 + i εxy/8`, with `ε=1` for false and `ε=-1` for true,

and the first coordinate is `sqrt(1-|N|²) * exp(i(3π/2)x)`. No plumbing comparison, finite-pair image, cap, recognition structure, or desired embedding is an input to this definition or its injection proof.

`value_sphere` is the literal quadratic Euclidean sphere equation. The estimates make the height nonzero, put the curve in `StandardDottedComplement.Space (1/2)`, and allow longitude phase recovery. The injectivity argument treats `y=0` separately: the only possible opposite real endpoints have different actual longitude phases. When `y≠0`, equal normal coordinates recover `x`. Compactness then supplies the stated closed embedding. The range has an explicit witness.

`SignedClaspTube.lean` uses the literal domain `Circle × closedBall (0:ℂ) (1/100)`, including zero and the rim. With `ξ=u+iv`, its raw coordinates are

`X=(1+u)x`, `Y=(1+u)y`, `N=1/2+Y/8+i(εXY+v)/8`, `α=(3π/2)X`.

The proof is not a tubular-neighborhood assumption. It establishes the whole annulus bounds `99/100 ≤ |X+iY| ≤ 101/100`. Equal phase lifts differ by `(4/3)m`; the bounds force `m∈{-1,0,1}`. For a nonzero step, equal normal heights and the actual finite `v` bounds force a small `Y`, incompatible with the annulus. For step zero, the proof recovers the original circle and both disk coordinates. `isClosedEmbedding_tube` therefore concerns the whole displayed closed disk, not only its core or a selected smaller disk. The uniform normal and height bounds are sufficient for the whole map to lie on the actual sphere face.

## 3. Exhaustive crossing data, without a linking inference

`projection` is the actual annular map `(exp(i(3π/2)x), y)`. `all_doublePoints`, together with the explicit `crossingPoint_projection` and `crossingPoint_ne` existence checks, gives exactly the two unordered nontrivial double pairs

`(2/3, +sqrt(5)/3) ↔ (-2/3, +sqrt(5)/3)` and
`(2/3, -sqrt(5)/3) ↔ (-2/3, -sqrt(5)/3)`.

The derivative is proved for the lifted projection along `q=exp(it)`, not simply assigned to a vector name. At a pair ordered right branch first, the projected determinant is `2πy`, the actual normal height difference is `εy/6`, and their product is `ε5π/27`. Thus the reported transversality, nonzero height separation, and equal signs of these two products are exactly supported.

These are self-crossing data of an annular projection of the center curve. They are not, without another geometric bridge, the mixed-component crossing computation of a linking number for the center and its parallel. The source and handoff correctly avoid that inference. No numerical or image diagnostic was used as a proof in this independent review.

## 4. Reflection and literal original parameter correction

The raw local columns are genuine derivatives of the smooth `cylindricalLift` and have determinant `-3π/128` in the listed order `(α, Re N, Im N)`. `diskReflection` is an actual homeomorphism of the entire closed complex disk, not merely an operation on the core. `orientedTube` is the raw tube precomposed by that reflection. Its reflected vertical derivative is proved to be the negative of the raw one, and the reflected determinant is `+3π/128`. The determinant theorem certifies the stated **local coordinate** orientation. It does not by itself identify a preferred zero framing or certify a smooth atlas on the earlier plumbing quotient. Neither stronger assertion is claimed.

The native original domain is exactly `FiniteKinkPorts.OuterTorus 1`: its first sphere has radius `outerRadius 1 = 8`, and its original complex normal disk has radius `GlobalSelfPlumbing.normalRadius = 1/8`. It is not the legacy single-parent outer circle of radius 3 and is not an implicitly normalized unit normal disk.

The native phase maps cancel the intermediate period-one circle homeomorphisms, so the displayed `q = phaseCoordinate (circleCoordinate 1 a.1)` is the actual unit phase of this radius-eight original circle. The disk scaling is literally

`(1/100)/(1/8) = 2/25`.

The reused native one-block correction is `c_b=-2ε`, hence false gives `-2` and true gives `+2`. `correctedParameter_normal`, its norm formula, and `correctedParameter_rim_iff` verify the full original disk rotation/scaling and the exact original rim equivalence. The center formula is additional; it is not substituted for the full-disk formula.

**The reflection must be retained in the raw input:**

`correctedCandidate b a = tube b (q, conj((2/25) • (q^c_b * a.2)))`,

with the disk proof supplied by the already constructed homeomorphisms. Equivalently the raw complex input is `(2/25) • (q^(-c_b) * conj(a.2))`. `correctedParameter_normal` describes the input to **orientedTube**; it must not be used as the unreflected raw input. The author handoff explicitly makes this distinction, consistently with the Lean definitions.

For the displayed parallel, the oriented input is `q^c_b/200`, while the raw input is `q^(-c_b)/200`:

| sign | ε | correction c_b | oriented input | raw input |
|---|---:|---:|---|---|
| false | +1 | -2 | q^-2/200 | q^2/200 |
| true | -1 | +2 | q^2/200 | q^-2/200 |

`halfNormal=1/200` belongs to the **scaled** disk. Under `parameterCoordinates.symm(q,halfNormal)`, the literal original normal coordinate is `(25/2)*(1/200)=1/16`, half of the original radius `1/8`. It is not the original parameter `1/200`. The theorem `parallel_original_parameter` uses exactly this inverse coordinate map and therefore has the correct radius and phase semantics.

The sign-mirror theorems concern the curve and the **raw** tube with the displayed disk reflection. I did not read them as an unproved same-parameter mirror theorem for every corrected/oriented tube.

## 5. Actual generator and nonzero parallel

`actualReferenceGenerator` uses the exact native finite radius `FiniteSingleCancellation.tubeRadius (oneSign b)`. The native `tubeRadius_pos`, `tubeRadius_le`, `restricted_reference_margin`, and `radius_lt_eighth` supply all radius/margin facts. `SingleKinkCancellation.parentComparison_restrictedTube` has this same complete reference tube, with its explicit circle angle shift; the angle shift is a domain homeomorphism and does not change its full range.

The new whole-tube separation compares the candidate second-coordinate real part, at least `1/3`, against the reference disk norm, at most `1/8`. It therefore separates every point of the complete candidate tube from every point of the actual reference generator, including both zero normals and both rims. The specialized theorem has only the Boolean sign as input; there is no separation or recognition premise.

The parallel's normal norm is proved exactly `1/200`, so it never uses the center as a false push-off. Its source circle injection follows from the complete oriented-tube injection and the first parameter coordinate. Its disjointness from the core follows from tube injection and the unequal disk norms `0` and `1/200`. Its disjointness from the actual generator follows from containment in the already separated whole tube. Its explicit range is nonempty. All these claims match their actual declarations.

## 6. Is the proposed next zero-linking theorem well-posed?

**Yes, as a mathematical statement in the explicit standard Euclidean three-sphere.** Let

`S = StandardKirbyReference.Sphere = {(z,w):ℂ×ℂ | |z|²+|w|²=1}`.

The source equations put both the center and this exact parallel in `S`. The proved injections and disjointness give two disjoint embedded circles there. Their parametrizations by `Circle` supply orientations via `exp(it)`, and the standard sphere can be oriented through `StandardKirbyReference.realCoordinates` / `sphereHomeomorph` and the standard ordered real coordinates. Ordinary geometric/homological linking is thus a meaningful next invariant of these fixed curves. Reversing a component or ambient orientation changes the signed integer but not the assertion that it equals zero.

Two typing/scope distinctions are essential:

1. The ambient for this statement is the complete quadratic sphere `S`, not the four-dimensional space `StandardDottedComplement.Space (1/2)` treated as a three-manifold. Its sphere face is an actual subset of `S`.
2. `Metric.sphere (0:ℂ×ℂ) 1` with the native product norm is a **sup-norm** sphere and is not the displayed Euclidean quadratic sphere. The accepted native `sphereHomeomorph` already provides the appropriate genuine Euclidean `EuclideanSpace ℝ (Fin 4)` sphere. No radius/ambient substitution is needed.

There is no new formal `linkingNumber` definition or proved zero-linking theorem in these five files. Thus mathematical well-posedness does not mean that a complete Lean statement or the zero value is already available. The next producer must define/use a genuine geometric linking invariant for these exact sphere maps and prove its value, for example through an actual Seifert surface and intersection calculation, or a proved annular-diagram-to-linking theorem that also tracks the sphere orientation and the reflected normal rotation. Two signed self-crossing products, the integer correction, and polygonal diagnostics do not supply that theorem by themselves.

Even a future proof of this zero-linking statement would not identify the entire marked pair with the historical Whitehead diagram or construct the ambient comparison and full generator seam needed by `adjunctionHomeomorph` in `filledToReference`. Those remain separate, explicitly unclaimed outputs. They are not acceptance conditions silently imposed on this bounded candidate.

## 7. Concrete findings and disposition

- **Blocking defects in the asserted bounded content:** none found.
- **Kernel/source gate:** PASS for all six unchanged complete sources and all 196 target declarations, std3 only, with the extra safety/partial/implemented_by/new-axiom checks.
- **Mathematical scope:** PASS for the independent embedded signed annular candidate, whole disk, exhaustive crossing classification, reflected local derivative orientation, exact actual-generator separation, and explicit embedded nonzero disjoint parallel.
- **Future integration cautions:** retain the conjugated raw normal input; distinguish scaled `1/200` from original `1/16`; use the quadratic Euclidean sphere; prove a geometric linking bridge before claiming zero linking.
- **Preferred zero linking / Whitehead recognition / global Poincaré completion:** not proved by these sources and not represented as proved by this review.

Root retains final acceptance and integration. All review outputs are confined to `periodic_lift/resume-005/`.
