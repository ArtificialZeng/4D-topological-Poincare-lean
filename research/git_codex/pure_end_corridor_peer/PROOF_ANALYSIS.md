# Source-checked mathematical construction

Status: the SINGLE-corridor argument is now implemented and development-compiled with a concrete small-ball calibration; formal gate status is separate. The countable family and original-puncture transport remain source-checked mathematical arguments and implementation plans.

## One original radial center in one original corridor

Let I be unit Euclidean inversion on P. The already proved `Poincare4D.PunctureRaySeedPrimitive.puncturedInversion` is an actual homeomorphism of P, with I²=id. It is not an inversion on a closed ball with an unaccounted boundary. Write e0 for the first coordinate vector of E4 and w=I(q)≠0.

Construct a linear equivalence A:E4≃ₗ[ℝ]E4 with A(e0)=w. Both singleton families indexed by Unit, constant e0 and constant w, are linearly independent by `linearIndependent_unique_iff`. Their `linearCombinationEquiv`s give an isomorphism of their spans. `Submodule.exists_linearEquiv_restrict_eq` extends that isomorphism to E4. Evaluating the restriction equation at the singleton coefficient 1 gives A(e0)=w. Finite dimensionality makes A a continuous linear equivalence. This is the singleton version of the already inspected actual two-vector argument in `LashofPolygonalCorner.exists_linear_pair`; no ambient frame is assumed.

The actual primitive `splitFour : E4 ≃ₜ Model` splits the first Euclidean coordinate from the last three. Put B=A∘splitFour.symm. It is a homeomorphism, B(0)=0, and B(t,0)=t·I(q). These equations follow from the literal coordinate definition; a new linear structure on splitFour is unnecessary.

For the ORIGINAL open O⊆P, define

```text
V = B⁻¹ (val '' (I⁻¹ O)) ⊆ Model.
```

The punctured-subtype inclusion P→E4 is an open embedding because `{0}ᶜ` is open. Therefore V is open in the FULL Model. It omits 0 because B(0)=0. For t≥3/4, t>0 and

```text
I(B(t,0)) = I(t·I(q)) = t⁻¹·q,
0<t⁻¹≤4/3<2.
```

Hence `(t,0)∈V` by the original extended-stem condition. The scalar-inversion formula follows directly from Mathlib's `EuclideanGeometry.inversion` definition, `norm_smul`, positivity of t and nonzeroness of q; the inspected file has no dedicated `inversion_smul` lemma, so this short identity is a real implementation helper, not an existing API claim.

Apply the ACTUAL `CuspInOpenRay.G_properties V hV hzero hray`. It supplies the fixed concrete G with open embedding, proper restriction on the WHOLE closed halfspace, range in V and G(1,0)=(1,0). Set

```text
g : Model→P,  g(x)=⟨B(G(x)), nonzero from range(G)⊆V⟩;
F = I ∘ g;
ray(t) = F(1+t,0), t≥0.
```

The full map B∘G is an open embedding and misses zero. Its codomain restriction g is an open embedding into P: use `IsEmbedding.codRestrict` and the range equality `range g = val⁻¹(range (B∘G))`. Composition with the homeomorphism I proves F open. Its full range is contained in the ORIGINAL O by the definition of V. At `(1,0)`, B(G(1,0))=I(q), so F(1,0)=q exactly.

For whole-half properness, B∘G on that halfspace is proper as the composite of G's actual proper restriction and B's homeomorphism. Codomain restriction to P preserves this property: apply `isProperMap_of_comp_of_inj` to subtype inclusion, using continuity of g and injectivity of subtype val. Finally compose with `puncturedInversion.isProperMap`. This controls transverse escape as well as axis escape. Neither radial-axis properness alone nor boundedness of the transverse output is used as a substitute.

On `(1+t,0)` the cusp height is `3/4 + exp(t)/4`; its transverse coordinate is zero. This yields the exact formula `4/(3+exp t)·q`. For any 0<a≤1, t=log(4/a−3)≥0 gives coefficient a, so ray range is precisely `(0,1]q`. The axis field of `RegularRayChart` is definitional from the chosen ray. The literal closed halfspace in that structure and `RadialCuspProducer.ClosedHalf E3` are both `{x | 0≤x.1}`.

No mathematical obstruction was found in this single-chart argument. The singleton span-extension helper, scalar-inversion identity, open subtype images/codomain restrictions, and assembly of the unchanged RegularRayChart fields are all now present in the actual source. The extra exact axis formula and its range calculation here remain mathematical observations; the public compiled conclusion is original center equality and whole range containment, with actual properHalf and openEmbedding stored in the returned structure.

## Derive the closed disjoint locally finite stems

Use the radial-configuration assumptions in TARGET.md, and S_n=radialStem(q_n).

Closedness in P: the compact segment `K_n={t·q_n | 0≤t≤2}` is closed in E4. Its preimage under val:P→E4 is S_n: the extra t=0 point is absent from P. This proves relative closedness in the correct punctured space, not closedness of `(0,2]q_n` in all E4.

Disjointness: if t·q_i=u·q_j with t,u>0, then q_i=(u/t)·q_j with u/t>0, contradicting hradial. Distinct points on the same positive ray would FAIL this argument and have overlapping stems.

Local finiteness: fix x∈P and take its P-ball of radius ‖x‖/2. A point y in this neighborhood has ‖y‖>‖x‖/2. If y∈S_n then ‖y‖≤2‖q_n‖, so ‖q_n‖>‖x‖/4. Only finitely many such n exist by hfinite with ε=‖x‖/4>0. This supplies an actual neighborhood meeting finitely many whole stems.

Set `W_n={x:P | ‖x‖<3‖q_n‖}`. It is open and contains S_n because q_n≠0 and 2‖q_n‖<3‖q_n‖. P is metrizable, hence Hausdorff and paracompact. The inspected `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings` constructs open O_n containing S_n, with pairwise disjoint closures, `closure(O_n)⊆W_n`, and LocallyFinite O. No corridor family is supplied as a premise of the family target.

Apply the single-chart theorem separately to (q_n,O_n), choosing its existential output. Full ranges are subsets of O_n. Thus pairwise disjointness and local finiteness hold for full ranges, and also for tubes by subset. The exact width is supplied by CX010 after coordinate transport, rather than chosen abstractly.

Since ‖q_n‖<5/16, every O_n is contained in `{‖x‖<15/16}`. This is a common bound, independent of n. No common positive width or pairwise uniform directional separation is needed; directions may accumulate, while the starts tend to the puncture.

## A genuinely infinite, nonvacuous radial configuration

Let e0,e1 be the first two standard vectors and, for n≥0, put

```text
a_n = 2^(-(n+4)),  b_n = 2^(-(n+1)),
q_n = a_n (e0 + b_n e1).
```

The zeroth coordinate is a_n>0, so q_n is a point of P. Its norm is at most `a_n(1+b_n)≤(3/2)a_n≤3/32<5/16`. If q_i=c q_j for c>0, divide coordinate 1 by coordinate 0: b_i=b_j, hence i=j. For every ε>0, the exponential upper bound tends to zero, so only finitely many n satisfy ε≤‖q_n‖. This configuration has infinitely many nonempty, pairwise disjoint original inward radial stems and meets the exact hypotheses. This INFINITE configuration is a mathematical verification, not a newly compiled fixture.

For a single-chart concrete instance, take q=e0/16 and `O={x:P | ‖x‖<3/16}`. Its whole extended stem has norm≤1/8<3/16. This SINGLE-chart instance is implemented as small_ball_calibration: its genuine open chart has proper whole halfspace, is centered at e0/16, and stays entirely in that original small punctured ball.

By contrast, `q_n=2^(-(n+3))e0` is an injective, small, puncture-converging center family that is NOT hradial. This precise example shows why original distinctness cannot be silently renamed radial distinctness. It is not a counterexample to existence of a suitable global family after genuine radialization.

## Transport to the SAME original puncture

Suppose M is Hausdorff, ψ:E4→M is an actual open embedding with ψ(0)=p, and P_M=M\{p}. Let ψP:P→P_M be its codomain restriction. It is open but need not be proper; bare postcomposition would not justify the RegularRayChart properHalf field.

Fix ρ=15/16. Let D=closedBall(0,ρ)⊆E4 and D*=D\{0}, with the actual subtype topologies. The map d:D→M, d(x)=ψ(x), is continuous and injective with compact domain. It is a closed embedding. Its restriction over P_M is a closed embedding `d*:D*→P_M`, since ψ(x)=p iff x=0. This is the exact general-radius version of the inspected primitive private proof `diskIntoPuncture_closedEmbedding`; it needs a new public helper or a local repeated proof, because that existing declaration is private and fixed at radius 1.

The whole range of each F_n lies strictly inside D*. Factor each halfspace map through D*. It remains proper into D*: its composite with the inclusion D*→P is the already proper F_n halfspace map, and `isProperMap_of_comp_of_inj` applies to that continuous injective inclusion. Compose with the closed embedding d* to obtain properness in the WHOLE original puncture P_M. Full-map openness follows separately from the open embedding ψP. The exact original center is ψ(q_n).

The image d*(D*) is closed in P_M. At any point outside it, its open complement misses every chart range. At a point in it, local finiteness comes from the original P family, restricted to D*, then transferred through the homeomorphism onto this closed image; a relative neighborhood lifts to an ambient neighborhood, whose intersection with the image meets only the same finitely many ranges. Therefore the full chart domains are locally finite in P_M, including points outside the end. Pairwise disjointness follows from injectivity. The family lies inside ψ(ball(0,1))\{p}, since ρ<1.

If the original chart is only defined on the open unit ball, the same proof uses its restriction to the compact closed ρ-ball. One must first state its exact domain and centering. No extension of a partial chart across its outer boundary is assumed.

## What remains outside this conditional consumer

For arbitrary original distinct centers, a genuine controlled radialization H is still required: H must be a homeomorphism of the relevant punctured model, send each original center to a positive-radially distinct small configuration with finite thresholds, and have appropriate outer-end support control. Choosing directions pointwise or invoking pairwise distinctness does not construct H. Once supplied by an actual producer, pullback by H⁻¹ transports whole proper charts and restores all ORIGINAL centers. This review neither supplies nor assumes that H as part of the one-chart theorem.

Finite center compression and the enclosing-cell producer are separate assigned work. Fixed whole holes are also a separate boundary: center equality only puts each point inside a newly derived small disc; it does not put a previously prescribed omitted ball inside that disc. No relative fixed-hole conclusion, global smoothing, S2, or original Poincare theorem follows from this review alone.
