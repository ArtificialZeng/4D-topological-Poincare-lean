# Polynomial normal-germ derivatives and graph/core frames

This batch is two frozen sources with 31 public declarations (14 + 17). It proves actual real derivatives, exact determinants, and genuine transversality of the specified polynomial normal graph. It does not assume a local index or a framing value.

The exact formulas are

```
polynomial z = (z^2 + 9/4) / 9
normalGraph negative w z = w * planeTwist (!negative) (polynomial z)
zeroPoint true = (3/2) * I
zeroPoint false = -(3/2) * I
```

`NormalPolynomialDerivative.lean` derives the real derivative of the polynomial by differentiating its actual multiplication/addition formula, then composes actual real-linear complex multiplication and the existing actual `planeTwist`. `det_complexMul` computes the real two-by-two multiplication matrix and proves its determinant is `‖w‖²`. The complex coefficient `2*z/9` at the two actual points has squared norm `1/9`. Consequently, for every complex `w`,

```
det (normalDerivative negative w (zeroPoint b)) =
  if negative then ‖w‖^2/9 else -(‖w‖^2/9).
```

The two points really are zeros of this polynomial and this normal graph, as separately proved by `polynomial_zeroPoint` and `normalGraph_zeroPoint`. The result does not restrict `w` to a real or positive real displacement.

`NormalGraphCoreFrame.lean` defines the actual graph `(z, normalGraph negative w z)` and proves its real derivative. `graphCoreFrame` is literally the coproduct of that derivative and the derivative of the actual original horizontal core parametrization `(v,0)`, in that order. It is not a definition returning a desired sign.

The determinant calculation first treats any real-linear `D : ℂ →L[ℝ] ℂ`: the ordered frame `(a,b) ↦ (a+b,D a)` factors as the swap of two real two-planes followed by an actual block upper-triangular map. The existing independently checked real plane-swap determinant is `+1`; the triangular map's actual block matrix has determinant `det D`. Thus the graph/core frame determinant is exactly `det D`.

At the actual intersections `graphMap ... (zeroPoint b) = leftBranch (zeroPoint b)`, `det_intersectionFrame` gives the same exact signed magnitude above. If `w ≠ 0`, that magnitude is positive, its determinant is nonzero, and `bijective_intersectionFrame` derives an actual linear isomorphism/bijective derivative frame. No transversality premise is supplied.

## Scope and actual-section bridge

This is a proof about the **literal polynomial germ**. It is not a replacement of the actual cutoff section by an unspecified polynomial. It does not claim that the global cutoff normal field equals this polynomial everywhere. The actual cutoff construction and its eventual equality near the two points are separate frozen modules; the root agent owns the consumer which transfers these proved derivatives along those genuine eventual equalities.

No global orientation, signed relative intersection invariant, total self-intersection number, preferred longitude, or zero-framing theorem is established here. Even though the local signs are opposite to the corresponding local plumbing crossings, their global interpretation requires the independently verified actual chart germs and orientation compatibility.

## Reproduction

From the repository root:

```
python3 research/normal_section_local_indices/verify.py
```

The verifier uses official Lean 4.35.0, freshly compiles both complete frozen sources into its own objects, queries all 31 public declarations, resolves the actual source-header import closure, hashes all resolved sources and configurations before and after, and rejects unresolved imports or proof placeholders. `evidence/verification.json` contains commands, result, exact hashes, and all-public axiom accounting. An author gate is not an independent peer review. No canonical or reference source was edited.
