# Explicit boundary-twist local model: verified mathematics and finite Lean contract

2026-10-22. Source-level mathematical verification and next-task specification only. No Lean source was modified or compiled. Root supplied the explicit formula; this note checks it rather than attributes the formula to the literature.

## Verdict

The candidate is valid as an explicit **local strip model**. It is globally injective and immersive, has exactly one transverse interior intersection with the designated fixed sheet in the unit strip, and has boundary normal-to-sheet winding minus one. This permits an immediate finite proof task without waiting for a new abstract architecture.

It does **not** yet supply a compactly supported boundary twist of the original Whitney disk or prove a change in its canonical Whitney framing integer. The top edge is not preserved. The vertical edges agree with a curved baseline only in value, not as smooth germs. Those limitations are concrete output facts, not hidden success assumptions.

## Formula and checked identities

Use ordered real coordinates `(x1,x2,x3,x4)` and the fixed sheet `A = {(x1,x2,0,0)}`. Put `theta = 2*pi*u`, `s = sin theta`, `c = cos theta` and

```
f(u,v) = (u, v*s, v*c, v^2 - v*s/2).
f0(u,v) = (u, 0, v, v^2).
N(x1,x2,x3,x4) = (x3,x4).
```

1. **Global injectivity.** Equality of f-values gives equality of u from the first coordinate. The remaining parameter is recovered exactly by
   `v = s * (f(u,v)).x2 + c * (f(u,v)).x3`, since `s^2+c^2=1`. No angle inversion or restriction to a fundamental interval is needed.
2. **Actual differential, everywhere.** For `(a,b) in R^2`,
   ```
   Df(u,v)(a,b) =
     (a,
      2*pi*v*c*a + s*b,
      -2*pi*v*s*a + c*b,
      -pi*v*c*a + (2*v-s/2)*b).
   ```
   If this is zero, the first coordinate gives a=0; the second and third give s*b=c*b=0, hence b=0. This proves immersion globally, including v=0 and all vertical edges.
3. **Exact sheet incidence on the closed unit square.**
   ```
   0<=u<=1 and 0<=v<=1  ==>  f(u,v) in A iff
      v=0 or (u=1/4 and v=1/2).
   ```
   For v>0, c=0 forces u=1/4 or 3/4. The fourth coordinate then forces v=s/2; positivity excludes u=3/4. The only new point has image `(1/4,1/2,0,0)`. The whole bottom edge is already in A and remains fixed pointwise.
4. **Transversality at the new intersection.** With p=(1/4,1/2),
   ```
   D(N o f)(p)(a,b) = (-pi*a, b/2),
   det D(N o f)(p) = -pi/2 != 0.
   ```
   In particular the normal derivative is bijective. This is exactly transversality to the actual fixed sheet, not just a nonzero derivative of f. Equivalently, `range Df(p) + span(e1,e2) = R4`.
5. **Boundary normal-to-sheet derivative.**
   ```
   D(N o f)(u,0)(0,1) = (cos(2*pi*u), -sin(2*pi*u)/2).
   ```
   This is nonzero for every u, is `(1,0)` at u=0,1, and traces the clockwise ellipse once.
6. **Exact existing winding API.** On the complex unit circle define
   `ellipse(z) = Re(z) - I*Im(z)/2` (a value in the punctured complex plane).
   The homotopy
   `H(t,z) = Re(z) - I*((1+t)/2)*Im(z)`, `0<=t<=1`,
   is nonzero because its imaginary scaling stays positive. Its endpoint is conjugation on the unit circle, hence `standardTwist (-1)`. Apply existing `integerWinding_homotopy` and `negative_standard_twist` to obtain `integerWinding ellipse = -1`. Do not reprove winding additivity or covering-space infrastructure.
7. **Boundary limitations.** f(u,0)=(u,0,0,0), f(0,v)=f0(0,v), f(1,v)=f0(1,v). But `partial_u f2(0,v)=partial_u f2(1,v)=2*pi*v`, whereas this derivative of f0 is zero. The top edge v=1 differs from f0. Value agreement at the vertical sides is insufficient for smooth pasting.

## Exact optional straightening — useful original-chart consumer

The globally invertible smooth map

```
Psi(x1,x2,x3,x4) = (x1,x2,x3,x4 - x3^2)
PsiInv(x1,x2,x3,x4) = (x1,x2,x3,x4 + x3^2)
```

fixes every point of A and sends f0 to the straight baseline `(u,0,v,0)`. Its actual composite is

```
g(u,v) = Psi(f(u,v))
       = (u, v*s, v*c, (v*s)^2 - (v*s)/2).
```

Thus g has the same injectivity, rank and incidence conclusions. The two normal-derivative calculations at v=0 and p are unchanged: the correction term has derivative zero there. This is an explicit same-sheet conversion, not an assumed adapted chart. It still does not repair the vertical-germ or outer-edge problem.

Reflecting the fourth coordinate of g gives the opposite local model: its boundary ellipse has winding +1 and its intersection normal determinant is +pi/2. The fixed sheet and straight baseline are preserved by this reflection. This gives both directions after the minus-one model is established, with no new geometric existence argument.

## Finite raw target to freeze in the author's scope

Suggested imports: calculus/trigonometry and the already compiled `WindingTwists`. Use a product normed space or `Fin 4 -> R`; no native-manifold bundle package is necessary for this first leaf. The following is a precise mathematical Lean-shaped contract; it has not itself been elaborated in this documentation-only audit.

```
def stripModel (p : R x R) : Fin 4 -> R :=
  ![p.1, p.2 * sin (2*pi*p.1), p.2 * cos (2*pi*p.1),
    p.2^2 - p.2 * sin (2*pi*p.1)/2]
def sheet : Set (Fin 4 -> R) := {x | x 2=0 and x 3=0}
def normalModel (p : R x R) := ((stripModel p) 2, (stripModel p) 3)
def pCross : R x R := (1/4,1/2)
```

The first raw target is the conjunction of:

- `ContDiff R infinity stripModel`;
- `Function.Injective stripModel`;
- `forall p, Function.Injective (fderiv R stripModel p)`;
- the full four-coordinate differential equation above, for every p and direction;
- the exact closed-unit-square sheet-incidence iff above;
- the exact value at pCross and exact normal differential formula there;
- `Function.Bijective (fderiv R normalModel pCross)`;
- the exact boundary values, vertical end values and boundary normal derivative formula.

A second finite target adds the explicitly constructed `ellipse : C(Circle,Punctured)`, its parameter formula at `circleParameter ((u : R) : Turns)`, the explicit nonzero homotopy to `standardTwist (-1)`, and `integerWinding ellipse = -1`. Reuse namespace `Poincare4D.ActualIntegerFramingObstruction`; its relevant declarations are pinned below.

Optional straightening and reflection corollaries are genuine immediate consumers of the same proved map. They should not delay the first geometric target and receipt. Do not claim a compact support target, any same-original-disk modification, or canonical framing change in this packet.

## Original Whitney consumer: exact obligations still open

1. **Localize the explicit strip.** Replace the linear angle by an explicit smooth angle with plateaus, and construct the outer-edge modification so that the new map agrees with the old collar on an OPEN gluing band. A mere cutoff of f-f0 is not known to preserve rank, injectivity or the exact single intersection; all three must be reproved for the localized formula. The fixed first-coordinate/injectivity recovery of this model is useful but does not certify such a cutoff.
2. **Original adapted room.** Produce an actual chart of the SAME beta collar and SAME selected original sheet, with their pointwise parameters and all domain inclusions, away from the original corners and all protected other geometry. The straightened model g has the correct local sheet/baseline shape to consume that chart. No clean-disc/embedding/DET success is an input.
3. **Modified original disk and collar.** Glue the localized model, prove native rank and preserve original boundary values. Record the new disk–sheet intersection by actual source and sheet parameters. The old `ProtectedGenericDisk.eq_open` cannot survive unchanged where the boundary derivative changes; construct a NEW collar germ, retaining the old corner rooms and original arcs.
4. **True prescribed section.** Retain the complete actual old representative `actualFrontierLift B eps`, not merely an arbitrary `WholeBoundarySection`. For the new disk produce the prescribed section from its actual new collar, with full corner homotopy data. The existing weak section record specifies only middle intervals, so selecting a different corner section to force integer zero would be invalid progress.
5. **Relative integer comparison.** The ellipse above lives in the normal plane to the fixed SHEET. The existing integer is the prescribed section in the normal quotient of the WHITNEY DISK. These are different objects. Prove the geometric comparison (with orientation convention and actual new quotient bundle) before asserting that one local operation changes the existing integer by one. A freely chosen scalar twist of sigma does not discharge this obligation.
6. **Finite correction with intersections.** Only then iterate twists to make the actual integer zero and apply `WholeBoundaryIntegerData.whole_extension_iff`. Keep the introduced intersections for the tower/DET stage. This does not give a clean disk, a Whitney move without new intersections, geometric handle cancellation, or the final product.

## Source pins and literature correspondence

- C3 `actual_integer_framing_obstruction/source/WindingTwists.lean:50`: `integerWinding_homotopy`.
- Same file :57,69,81: `standardTwist`, `integerWinding_standardTwist`, `negative_standard_twist`.
- CD `actual_winding_twist_additivity`, author `2bc9ab853d2844664597a6d8ed23ff085cd5911f`: the existing scalar coordinate manipulation remains distinct from this geometry.
- C3 `actual_whole_whitney_boundary_section/source/WholeBoundarySectionFinal.lean:168`: the complete `actualFrontierLift` to preserve in the original consumer.
- C1 `same_rich_collar_generic_disk/source/SameRichTarget.lean:68`: actual original disk record and its complete-boundary germ equality.
- Published local move: Schneiderman, *Introduction to Whitney Towers*, section 2.2, Fig. 28, pp. 25–26, https://people.mpim-bonn.mpg.de/teichner/Math/ewExternalFiles/Intro-to-Whitney-towers-Notes.pdf . The checked formula is a root-provided local realization of the intended incidence phenomenon, not a formula quoted from that source. Its full equivalence with the canonical Whitney framing operation is precisely obligation 5 above.
