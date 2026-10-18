# Resume 003: independent signed annular clasp model

**Bounded partial deliverable, ready for root's definition review.** A genuinely
independent geometric solid torus and an explicit nonzero parallel have been
constructed and proved embedded in the original
`StandardDottedComplement.Space (1/2)`. Their complete closed disks are
disjoint from the actual finite Casson reference generator. This advances the
first construction requested in `RESUME.md`; **the preferred zero-linking
theorem and identification with the historical marked Whitehead pair have
not been proved**. The requested Whitehead/framing task and the original
Poincare formalization therefore remain incomplete.

All new work is here in `resume-003/`. Earlier completed sources, reports,
verification, and progress were preserved. No agents were spawned. No
dependencies, shared objects, toolchains, or configuration were changed;
there were no external messages or publication. Model metadata:
`gpt-6-astra`, reasoning effort `ultra`.

## Fixed independent formulas

Put `epsilon = 1` for `negative=false`, and `epsilon=-1` for `true`.
The domain is literally

```
Circle × Metric.closedBall (0 : ℂ) (1/100).
```

For `q=x+iy ∈ Circle`, `ξ=u+iv` in this closed disk, set

```
X = (1+u)x,       Y = (1+u)y,
α = (3π/2)X,
N = 1/2 + Y/8 + i (epsilon*X*Y + v)/8,
T_b(q,ξ) = (sqrt(1-|N|²) exp(iα), N).
```

`SignedClaspCurve.curve` is `T_b(q,0)`; `SignedClaspTube.tube` is the whole
displayed disk map. These definitions use only the original standard complex
coordinates and the Boolean sign. They do **not** use `parentComparison`,
`finitePair`, any cap, an image of the desired comparison, a tubular-neighborhood
existence assumption, or a Whitehead-recognition structure.

This is a signed annular clasp *candidate*, not a declaration that this formula
has already been recognized as Freedman's link. Its phase makes opposite
longitudinal excursions, with the two nontrivial annular double points proved
explicitly below. The interpretation relative to the deleted standard disk
and the printed Diagram 2.5 remains a geometric comparison, not a definition.

The actual proof of injectivity is quantitative. Equal longitude phases have
`X-X'=(4/3)m`. The annulus `99/100 ≤ |X+iY| ≤ 101/100` permits only
`m=-1,0,1`. For `m=±1`, equal imaginary normal coordinates and
`|v|,|v'|≤1/100` force `|Y|≤1/8`, incompatible with the same annulus and
the forced bounds on `X`. Thus `m=0`, after which all original disk and circle
parameters are recovered. This is the first substantial new geometric lemma,
not an embedding hypothesis.

Uniform estimates prove `Re N≥1/3`, `|N|≤4/5`, and
`sqrt(1-|N|²)≥1/2`. Hence every point lies on the original sphere face of `K`.
Every whole reference generator disk of radius at most `1/8` is separated
from this entire solid torus, including normal zero and rim.

## Normal orientation and the original complete parameter space

The raw tube's actual derivatives in lifted cylindrical coordinates
`(α, Re N, Im N)`, along the center, are the columns

```
T  = (-3πy/2, x/8, epsilon*(x²-y²)/8),
Nu = ( 3πx/2, y/8, epsilon*x*y/4),
Nv = (0, 0, 1/8).
```

Lean proves these are derivatives, that the cylindrical lift is smooth, and
that their determinant is **`-3π/128`**, not positive. Accordingly the final
model uses the explicitly constructed disk reflection:

```
orientedTube_b(q,ξ) = T_b(q,conj ξ).
```

It has the same complete range and an actual normal derivative `-Nv`. The
reflected determinant is proved to be **`+3π/128`**. This is a local coordinate
frame computation; it is not relabelled as a compatible smooth atlas theorem
for the old plumbing quotient or as a linking calculation.

On the existing `O = FiniteKinkPorts.OuterTorus 1`, let

```
q = FiniteOuterTorusTwist.phaseCoordinate
      (FiniteOuterCoordinates.circleCoordinate 1 a.1),
c_b = FiniteCorrectedOuterMark.correction (fun _ : Fin 1 => b)
    = if b then 2 else -2,
ξ = (2/25) • (q^c_b * a.2).
```

The final independent `correctedCandidate b a` is
`orientedTube b (q,ξ)`. The parameter homeomorphism, the displayed circle and
**entire original normal-disk** formulas, the exact rim equivalence, and the
normal-zero/core formula are proved. Equivalently its raw tube input is
`conj ((2/25) • (q^c_b * a.2))`; the reflection must not be dropped when
integrating. The original normal radius is `1/8`, so scaling gives `1/100`.

The explicit parallel is

```
P_b(q) = orientedTube b (q, q^c_b / 200).
```

Its normal norm is exactly `1/200`. Lean proves that it is embedded, nonempty,
disjoint from the center curve, and disjoint from the actual reference
generator. `parallel_original_parameter` proves it is exactly

```
correctedCandidate b
  (parameterCoordinates.symm (q, halfNormal))
```

with `halfNormal=1/200` in the scaled disk. No zero normal parameter is used
as a false parallel witness. **`P_b` is not yet certified zero-linking.**

## Exact annular crossing certificate

`projection q = (Circle.exp (3π*x/2), y)` has exactly two nontrivial double
points. `all_doublePoints` proves every double pair is one of

```
( 2/3, +sqrt(5)/3)  with  (-2/3, +sqrt(5)/3),
( 2/3, -sqrt(5)/3)  with  (-2/3, -sqrt(5)/3),
```

in either order. These are actual elements of `Circle`, not formal symbols.
The derivative of the lifted projection is `(-3π*y/2,x)`. With the right
branch first, the determinant is `2π*y`, the actual normal height difference
is `epsilon*y/6`, and their product is `epsilon*5π/27`. Both crossings are
therefore transverse, height-separated, and have the same signed product.
The two geometric signs are also related by an exact complex-conjugation
formula on the curve and whole raw tube.

`evidence/independent-annular-diagram.png` renders precisely these formulas,
including an expanded crossing view. It is a review aid, not proof of
Whitehead recognition. `diagnostic.py` and its JSON are explicitly non-proof
numerical checks: the unreflected correction gives a nonzero polygonal
crossing sum, while the reflected candidate gives zero for both signs.
These diagnostics motivated checking the normal convention; **no numerical
result is used by a Lean declaration or substituted for a linking theorem**.

## Concrete existing Casson consumer

`SignedClaspConsumer.actualReferenceGenerator` uses exactly

```
r = FiniteSingleCancellation.tubeRadius (fun _ : Fin 1 => b).
```

It is the whole reference map in
`SingleKinkCancellation.parentComparison_restrictedTube` and
`SingleKinkCancellation.filledToReference`. The new theorem
`correctedCandidate_disjoint_actual_generator` specializes the proved
geometric separation to this actual radius using the accepted radius bounds.
Its only input is `b`; it has no recognition or separation premise.

The next relative comparison is between this fixed independent target and

```
SingleKinkCancellation.parentComparison b
  (GlobalSelfPlumbing.outerMark b
    (FiniteSingleCancellation.outerCoordinates
      (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => b) a))).
```

The existing gluing consumer is still
`DifferentialGeometry.Topology.adjunctionHomeomorph`, as actually used by
`SingleKinkCancellation.filledToReference` (native source line 145). It needs
the full generator seam equation for an ambient comparison and any necessary
extension of its generator reparameterization over the attached handle.
The newly proved independent embedding supplies a concrete target for that
producer; it does **not** by itself supply the ambient comparison.

I do not impose `A_b` fixing the generator pointwise or an arbitrary chosen
outer-coordinate isotopy as necessary conditions. Those were sufficient
interfaces in the frozen decision, not requirements established by the
paper. The accepted finite marked-pair and infinite corrected-quotient
theorems remain unchanged and complete within their own stated scope.

## Precise remaining gap and measurable next producer

The exact requested preferred-framing conclusion was **not constructed**.
The next bounded geometric producer can now be stated on fixed nonempty
objects, without defining a target by a desired image:

**Prove that `curve b` and `parallel b` have geometric linking number zero in
the standard unit three-sphere in `ℂ²`.** Here their inclusion in the sphere,
embedding, disjointness, every coordinate, and both normal orientations are
already proved. A concrete route is to construct the Seifert surface from
the two certified annular crossings and verify its intersection with this
specific parallel; another is to prove the annular diagram-to-linking bridge
and the effect of the explicit disk rotation. The missing bridge must include
the orientation of the sphere chart. A signed crossing product plus an
integer `-2/+2` is **not** that bridge.

Separately, the two-component position relative to the deleted standard
disk must be identified with Freedman's Diagrams 2.4–2.5, with the sign and
retained marking tracked through the cancellation represented by Diagram
2.7. The exact ambiguity is the ambient diagram identification and framing
convention, not the existence or injectivity of an unspecified curve. The
four crossing parameters, over/under heights, and full disk formula above
make this a concrete comparison. No formal theorem identifying those
diagrams has been hidden in the definitions.

The primary-source distinction in the frozen `DECISION.md` remains relevant:
pp.394–395 give a smooth setwise pair statement, with preferred framings;
they do not demand the earlier arbitrary-parameter smooth-isotopy upgrade.
No smooth-atlas overhaul was undertaken. No historical weak chosen tubes
were equated with the corrected model.

## Proof files and verification

All names below are in `Poincare4D.IndependentSignedClasp`.

| Source | Main new checked content |
|---|---|
| `SignedClaspCurve.lean` | Independent circle, sphere-face membership, `isClosedEmbedding_curve`, complete reference-tube separation, nonempty witness. |
| `SignedClaspTube.lean` | Complete closed disk, quantitative `no_period_step` and `injective_tubeValue`, `isClosedEmbedding_tube`, disk reflection, `isClosedEmbedding_orientedTube`, full reflected normal formula. |
| `SignedClaspDiagram.lean` | Exhaustive `all_doublePoints`, explicit crossing points, derivative of projection, `signed_crossing_product`. |
| `SignedClaspConsumer.lean` | Original-domain candidate, complete normal scaling/correction/rim formulas, exact actual-generator disjointness. |
| `SignedClaspFraming.lean` | Smooth cylindrical lift, actual tangent/normal derivatives, reflected positive determinant, sign mirror, explicit embedded nonzero parallel and original-parameter equation. |
| `Audit003.lean` | Native `collectAxioms` for every compiled declaration of all six modules, including itself. |

`python3 verify003.py` passed on the official native Lean **4.35.0**. Every
whole source was rebuilt with explicit `-o` into `objects-final/`, using only
that own object prefix plus the exact recorded native `LEAN_PATH`. All six
compilations had **zero diagnostics**. The native audit checked **196** own
compiled declarations, including **68** internal/private declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` occurred.

`verification.json`, `source-sha256.json`, and `evidence/final/` contain the
exact commands, source/object hashes, actual loader map, declaration-by-
declaration audit, prerequisite hashes, and before/after frozen-author hashes.
Accepted native dependencies were reused read-only; this is not a new audit
or rebuild of all canonical declarations. Failed development attempts remain
in `evidence/runs.json`; only the final fresh clean objects are certified.
