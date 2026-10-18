# Actual alpha and the next supported Euclidean consumer

Date: 2026-10-18. This is a bounded source/contract audit, not a new Lean proof or a compilation claim. Only this report was written. Frozen Lean sources, canonical sources and reference sources were read-only.

**Decision.** The next geometric producer can be one explicit planar annulus embedding, iterated three times to produce the actual four-dimensional alpha. The following supported-map producer should start from the original Euclidean embedding, not an assumed torus lift or isotopy. Existing bounded-displacement compactification/Alexander results cover a substantial part of that second producer.

## 1. What the original pages actually require

Primary source: Edwards–Kirby, *Deformations of Spaces of Imbeddings* (1971), the local Powell PDF at `../open_smoothing_source/sources/edwards_kirby_1971_powell.pdf`, SHA256 `d6bf7ed3c7303e838cb7e1f0872290b3be65fdb17d66cfc064755dc881dca003`. Printed pp. 84–87 were checked against the page images, not just OCR; §2 p. 65 and §7 p. 81 fix the notation. [Original PDF](https://www.maths.gla.ac.uk/~mpowell/Edwards%20Kirby.pdf).

| Printed page | Exact requirement relevant here |
| --- | --- |
| 65 | `B^n=[-1,1]^n` is a **cube**. The circle identifies the endpoints of `[-4,4]`, so its period is eight. A small cube is identified with its image under the product quotient map. |
| 81 | `R^q` means the initial-coordinate plane `R^q × 0`; the induced subtorus has its remaining circle coordinates zero. |
| 84 | Lemma 8.1 produces, for embeddings sufficiently close to inclusion, a continuously chosen torus homeomorphism agreeing with the original embedding on the central `2B^n`; inclusion and the stated relative invariance are preserved. This is the first-half replacement in Lemma 4.1, not the whole deformation theorem. |
| 85 | The actual input geometry is an embedding `alpha_n : (-6,6) × T^(n-1) → R^n`, with `alpha_n((-6,6) × T^q) ⊂ R^(q+1)`. After adjustment it is identity on the central `2B^n` and its **image is contained in** `int(4B^n)`. The text does **not** assert that its image equals that cube. The construction described is inductive rotation about an axis. |
| 85 | For sufficiently small original `h`, `h(alpha([-4,5] × T^(n-1)))` lies in the actual image of alpha. Only there is `h1=alpha^{-1} h alpha` defined. Alpha inverse is an inverse on its image, not a global inverse `R^n → (-6,6) × T^(n-1)`. |
| 85–86 | The stretch and paste produce a map on `[-4,4] × T^(n-1)` whose two entire endpoint faces have exactly the period-eight compatibility. The diagram descends that map through the original circle covering. The inverse in the conjugated branch is the inverse of the actual restricted embedding. |
| 87 | The basic initial-coordinate invariance is retained. The stronger remark about **every** coordinate subcollection is obtained by `n` successive factorizations with changing boxes; it is not automatically supplied by one alpha and one factorization. |

In particular, do not replace the cube by the Euclidean unit ball, impose `IsProperMap` on alpha, or ask alpha to be a diffeomorphism. The paper's p. 64 notion of “proper imbedding” is boundary compatibility, not properness of a map between noncompact spaces.

### Correctly typed central identity, and a useful margin

Use `E4 := Fin 4 → ℝ`, `T3 := Fin 3 → AddCircle (8 : ℝ)`, `I6 := Set.Ioo (-6 : ℝ) 6`, and `cube a := {x : E4 | ∀ i, |x i| ≤ a}`. The native norm on `E4` is the sup norm, so these really are the paper's cubes. Define the central inclusion

`j_a(x) = (x_0, (class8(x_1), class8(x_2), class8(x_3)))`

for `x ∈ cube a`, `a<4`, with the first coordinate packaged in `I6`. “Alpha is identity on `2B`” means `alpha (j_2 x)=x`, not `EqOn alpha id` between two unrelated ambient types.

For the actual downstream pointwise agreement, construct alpha identity on **`3B`**. The paper only displays `2B`, but a strict margin is useful: alpha identity on exactly `2B` alone does not imply `alpha^{-1}(h x)=h x` for `x∈2B`, since `h x` may lie just outside `2B`. The explicit construction below supplies `3B` without assuming a new extension theorem. Then smallness of `h` gives `h(2B)⊂int(3B)`.

## 2. The bounded library search and what is actually reusable

Search scope was the current E–K periodization directory; canonical `stable435/formal/Poincare4D` torus, tube, collar, polar and radial files; reference `DifferentialGeometry/Topology/{Homeomorph,LoopSpace,ClosedBall,Covering,Manifold,Quotient}`; the named flat-torus files in `Geometry/Exponential/Flat` and `Geometry/Thurston`; and native Mathlib AddCircle, circle, radial-equivalence and manifold files. This was not an exhaustive claim about every theorem in the repository. The following candidate statements/bodies were read sufficiently to distinguish their actual outputs from the required alpha.

| Existing actual API | Reuse and limitation |
| --- | --- |
| `AddCircle.homeomorphCircle (hT : T ≠ 0) : AddCircle T ≃ₜ Circle` (`Mathlib/Analysis/SpecialFunctions/Complex/Circle.lean:435`) | Gives the genuine period-eight circle and its existing manifold charts. It does not embed a three-torus in `R4`. |
| `DifferentialGeometry.Topology.sphereProdIccHomeomorphAnnulus (a b : ℝ) (ha : 0<a) : (sphere (0:E) 1 × Icc a b) ≃ₜ {x:E | ‖x‖∈Icc a b}` (`Topology/ClosedBall/AnnulusHomeomorph.lean:16`) | A genuine radial annulus homeomorphism. It does not preserve a whole rectangular central chart pointwise. |
| `Homeomorph.exists_homeomorph_jordan_annulus` (`Topology/Homeomorph/JordanAnnulus.lean:45`) | Produces `(unitInterval × loopCircle) ≃ₜ (closure (inside D) \ inside C)` from nested Jordan curves, with the two boundary **ranges** specified. Its proof uses actual planar region moves. The range specification alone does not supply the required interior central-square identity or the phase-zero axis formula. |
| `DifferentialGeometry.Topology.polarAnnulusCoordinates` (`Topology/LoopSpace/PolarAnnulus.lean:42`) and `radialHomeomorph` (`Topology/LoopSpace/RadialHomeomorphism/Plane.lean:11`) | Explicit polar data/angular extensions; the latter preserves radius. Neither is the adjusted cube chart needed here. |
| Canonical `StandardKirbyReference.complementCoordinates : Complement ≃ₜ (ball (0:ℂ) 1 × Circle)` (`StandardKirbyReference.lean:116`), and `CassonTorusPair.sphereProductChart : C(ball (0:Plane) 1 × Circle, sphere (0:E4) 1)` | Real one-circle solid-torus charts in a three-sphere. Their dimension, image and marking do not give `I6 × T3 ↪ R4` with central-cube identity. |
| Reference flat-torus/lattice quotient results (`Exponential/Flat/TorusType`, `EuclideanTorusQuotient`, `Thurston/FlatTorusCoords`) | Identify quotient/flat manifold structures. A torus quotient equivalence is not a codimension-one Euclidean torus embedding or its adjusted collar. |
| Canonical `CompactCollaring.exists_compact_collar` | Requires real local collar input for an already given closed subset. It cannot create the required embedded `T3` or its central coordinates. |
| `DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding` (`Topology/Homeomorph/CompactSupportExtension.lean:82`) | Takes a genuine open embedding `j`, a genuine self-homeomorphism of its domain, and a compact support there. It extends that already constructed supported homeomorphism. It is not an arbitrary germ-to-global extension that would adjust a raw torus embedding for free. |
| `DifferentialGeometry.Topology.isOpenMap_of_continuous_injective` (the actual API used in `CylinderInteriorOpen.lean:49`) | Equal-dimensional manifold invariance of domain supplies open image after the concrete alpha map is continuous and injective. It avoids a separate assumed collar/openness certificate. |

No checked statement supplies the adjusted alpha directly. The new mathematical obligation is its **actual adjusted parametrization**, not just the abstract existence of some torus collar.

## 3. Target 1: a concrete plane map, then the actual alpha4

The narrow planar output can be stated without any geometric input:

```text
∃ A : C(I6 × AddCircle (8:ℝ), ℝ × ℝ),
  IsOpenEmbedding A ∧
  (∀ p, |(A p).1| < 4 ∧ |(A p).2| < 4) ∧
  (∀ |t|≤3, ∀ |s|≤3, A(t, class8 s) = (t,s)) ∧
  (∀ t:I6, A(t,0) = (beta t,0)).
```

This is a proposed theorem, not existing compiled Lean syntax. The last formula exposes the real axis needed by the initial-coordinate flags. It is not a desired embedding hidden as an input.

### Explicit nonempty construction to prove

For `-6<t<6`, set

```text
beta(t) = (t-6)/3       if t≤-3,
          t            if -3≤t≤3,
          (t+15)/6      if t≥3;
R(t)    = 15/4 - t/24;
H(t)    = 7/2  - t/12.
```

The formulas agree at the breakpoints. Beta is strictly increasing, `R` and `H` are strictly decreasing, and

```text
-4 < beta(t) < R(t) < 4,     3 < H(t) < 4.
```

For example, when `t≥3`, `R(t)-beta(t)=5(6-t)/24>0`; when `t≤3`, beta is at most `3` and `R>7/2`. Thus the rectangles

`Q_t = [beta(t),R(t)] × [-H(t),H(t)]`

are strictly nested: `t<t'` gives `Q_t' ⊂ int Q_t`. Their limiting outer rectangle is `[-4,4]^2`; their limiting inner set is the vertical segment `{7/2}×[-3,3]`. **The inner limiting set need not be a point.**

Parametrize `∂Q_t` using the original interval `[-4,4]`:

- For `-3≤s≤3`, use `(beta(t),s)` exactly.
- For `s∈[3,10/3]`, travel up the left edge from `(beta(t),3)` to `(beta(t),H(t))`.
- For `s∈[10/3,11/3]`, travel along the top edge to `(R(t),H(t))`.
- For `s∈[11/3,4]`, travel down the right edge to `(R(t),0)`.
- For negative remaining phases reflect the positive formula in the second coordinate.

All three positive-phase edge lengths are strictly positive. The endpoint values at `s=-4` and `s=4` are the same right-edge midpoint; there are no other phase identifications. This is piecewise linear **in the phase for each fixed t**; the joint formula need only be continuous, not jointly PL or smooth.

The first proof obligation is elementary but real: paste the finite formulas, descend through the native period-eight quotient, prove injectivity using disjoint rectangle boundaries plus their individual phase parametrizations, and apply planar invariance of domain. One can also identify the image as the open outer square minus the closed inner segment, but that image equality is not required by the consumer. The existing `CylinderQuotient.shortProjection_eq_iff`/quotient-lift pattern provides a native endpoint-gluing template; no custom kernel relation or assumed final homeomorphism is necessary.

### Three insertions give alpha4

Start with `A(t,theta1)`. To insert the next circle, apply the same `A` to the current **first** real coordinate and the new phase, retain the old other coordinates, and put the new second output coordinate last:

```text
(x0,...,x_(n-1), theta_new)
    ↦ ( A(x0,theta_new).1, x1,...,x_(n-1), A(x0,theta_new).2 ).
```

All prior coordinates lie in `(-4,4)⊂(-6,6)`, so the next application is genuinely defined. Products, restrictions and coordinate permutations of the actual open embedding supply the next open embedding. Three copies produce

```text
alpha4 : C(I6 × T3, E4)
IsOpenEmbedding alpha4
∀ p i, |alpha4 p i| < 4
∀ x∈cube 3, alpha4(j_3 x)=x.
```

Setting the later circle phases to zero and using `A(t,0)=(beta(t),0)` proves each required initial-coordinate **image inclusion**. It does not say that the entire inverse image of a coordinate plane consists of that subtorus: the opposite rectangle midpoint also has second coordinate zero. For relative invariance one must keep the actual chosen component/local inverse, using compactness of the relevant finite flag pieces and smallness of `h`; do not silently strengthen the displayed flag inclusion to a global inverse-image equality.

This is faithful to the basic §8 requirements and gives the extra central margin. No smooth/normal framing, Schoenflies adjustment, arbitrary chart extension, or torus isotopy is an input.

## 4. Target 2: actual supported Euclidean extension, using the same original h

After Target 1, the next useful producer is the `k=0,n=4` supported-map step of printed pp. 69–70, with §8 supplying its torus map. Its proposed output is:

```text
Emb4 := { h : C(cube 4, E4) // IsEmbedding h }

∃ P:Set Emb4, IsOpen P ∧ inclusion∈P ∧
∃ G:P→(E4≃ₜE4),
  Continuous ((h,x) ↦ G(h)(x)) ∧
  Continuous ((h,x) ↦ G(h).symm(x)) ∧
  (∀ h x∈cube 1, G(h)(x)=h(x)) ∧
  (∀ h x∉interior(cube 3), G(h)(x)=x) ∧
  G(inclusion)=Homeomorph.refl E4.
```

Again this is a target, not a proved declaration. Input is the original small Euclidean embedding; `P` and `G` are produced. No desired lift, support certificate, final homeomorphism or isotopy is supplied as a hypothesis.

The proof has the following coupled geometric content:

1. `C=[-4,5]×T3` is compact. Alpha has open image and `alpha(C)⊂int(cube 4)`. Compactness gives an actual compact-open neighbourhood `P` of inclusion on which `h(alpha(C))` remains in `range alpha`. Use alpha's **image inverse** to construct a jointly continuous, fibrewise injective `h1=alpha^{-1} h alpha`. Shrink `P` to obtain the fixed height bound, for example `delta=1/100<1/72`, on the entire `C`; this is derived, not an input range/height certificate.
2. Feed this same family to `EdwardsKirbyPeriodization.cylinderTorusHomeomorph` in `CylinderTorusHomeomorph.lean`, with `m=3`. Its original input is `h : C(P × Cylinder (TorusBase 3), ℝ × TorusBase 3)`, fibre injectivity, `0<delta≤1/72`, and the uniform height bound. It derives interior openness, onto and joint inverse, rather than assuming them. This source was read here; its batch's final acceptance belongs to its own gate/review, not this report.
3. Prove central agreement from the actual paste, not just its height estimate. On original source heights `[-2,2]`, `h1` has height at least `-2-delta`; `barOmega` is therefore identity. The shifted image has height at most `-3+delta`, so those points lie outside that image and the paste is exactly `h1`. With alpha identity on `3B` and `h(2B)⊂int(3B)`, the resulting torus map literally agrees with the period-eight projection of `h` on `2B`. This also records the required inverse-domain margin.
4. The resulting torus family is jointly continuous and equals identity at inclusion. Compactness of the whole torus permits a further **open** shrink of `P` so that every torus displacement lies in a small central quotient chart. In each coordinate take its unique small real representative. If this representative vector is `d_h(z)`, define the actual bounded lift
   `F_h(x)=x+d_h(e x)`.
   Its explicit inverse is `y ↦ y-d_h(H_h^{-1}(e y))`. Check both inverse identities using `e(F_h x)=H_h(e x)`. This gives period-eight equivariance, a uniform displacement bound, actual whole-space homeomorphisms and joint inverses. On `cube 2`, both `F_h(x)` and `h(x)` are the same lift close to `x`; uniqueness of the small period-eight representative gives their literal equality. The proved **height-only** `3delta` bound is not a bound in the whole product metric; the whole-torus compactness/continuity argument is what supplies the latter small quotient chart.
5. Compactify the bounded lift and apply the actual Alexander construction. Reference `Homeomorph.radialCompactification` takes a genuine `f:E≃ₜE` and `∀x,‖f x-x‖≤C`; it produces a whole-space homeomorphism fixed off `ball 0 2`. `radialCompactification_apply_of_norm_le` retains `f(x)` when **both** `‖x‖≤1` and `‖f x‖≤1`. Conjugating by scale `3/2` gives support in `int(cube 3)` and retention whenever both arguments have norm at most `3/2`. The small original `h` sends `cube 1` inside that margin. Do not drop the second norm hypothesis. Joint parameter continuity at the compactification seam still needs its proof, using the **uniform** displacement bound; the existing pointwise estimate `norm_radialCompression_conjugate_sub_le` is suitable.

The last step reuses the actual reference declarations in `Topology/Homeomorph/RadialCompactification.lean:222–310`, including

```text
exists_supported_isotopy_agreeing_of_bounded_displacement
  (f : E ≃ₜ E) (hf : ∀ x, ‖f x-x‖≤C)
```

and `Homeomorph.alexander_trick` in `Topology/Homeomorph/Alexander.lean:110`. The latter produces forward/inverse continuous isotopies for a genuinely supported homeomorphism. Their current statements are for a fixed `f`; preserving joint dependence on original `h` requires the indicated uniform-parameter consumer, not a discontinuous selection of separate isotopies.

Once `G` and its parameter continuity are actually proved, the explicit rescaling `G_(h,s)(x)=s•G(h)(s⁻¹•x)` for `s>0`, identity for `s=0`, gives the local deformation by `G_(h,s)^{-1}∘h`. Time zero is the original embedding and time one fixes `cube 1`; a sufficiently small original family is fixed on a genuine source outer collar because its image there misses `cube 3`. This is the **local** supported deformation step. The parameter-block/relative handle induction and the arbitrary-`U,C,Q` statement `Poincare4D.OpenImmersion.EuclideanEmbeddingDeformationInput` are not thereby automatically proved.

## Scope of this checkpoint

The explicit annulus construction is an actionable proposed proof, not an accepted theorem. The existing cylinder paste/descent has not been relabelled as the missing alpha or as a supported Euclidean deformation. The two next targets above retain the actual original embedding and have nonempty inclusion parameters. Nothing here adds an axiom, changes canonical Lean, proves the full Edwards–Kirby theorem, or advances Casson/DET/recognition by assertion.
