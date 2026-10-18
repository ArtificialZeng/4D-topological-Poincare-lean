# Explicit finite corrected normal section

Namespace: `Poincare4D.FiniteCorrectedSection`.
All four proof sources are frozen; exact hashes and the 87 public queries
are recorded in `source-freeze.json` and `evidence/declarations.json`.
There are no raw research dependencies: imports are canonical and Mathlib.

| Source in build order | Public declarations | SHA-256 |
| --- | ---: | --- |
| `FiniteCorrectedField.lean` | 40 | `17a3ac6f8fe047925b0dcbe01f5e7bbff1abc82d1b08a7d61e0d18056e4d1353` |
| `FiniteCorrectedZeros.lean` | 18 | `9a8e7fd0a507f3b55004533c9ebf012494c995e36d20e9307f5ec3fe9a354e3b` |
| `FiniteCorrectedDerivatives.lean` | 19 | `4a897f748ca82667fc3c19292d40b1e0e3e4354ef4617857c84cb287d6812ea2` |
| `FiniteCorrectedIndex.lean` | 10 | `16691128430130ccf5e71c23aaf17f19b8917c6204b21f96215203305c8ba19c` |

## Concrete field

For every `sign : Fin n → Bool`, the field is defined on the entire complex
plane, using the actual finite port centers `4k ± 1`. For a finite port
label `a`, set

```text
beta_a(z) = min 1 (max 0 (4 - 8 * dist(z, center a))),
eta(z) = sum_a beta_a(z),
q_k(z) = ((z - 4k)^2 + 9/4) / 9,
G_k(z) = (1 - eta(z)) * q_k(z) + eta(z),
F(z) = product_k planeTwist(!sign k)(G_k(z)),
B(z) = F(z) / max(1, norm F(z)),
normalField sign w z = w * B(z).
```

The denominator in the formula is the positive real number embedded into
the complex plane. It is at least one everywhere. The entire field is
continuous and `norm_normalField_le` proves the global bound
`norm (normalField sign w z) ≤ norm w` for every complex `w`.
For an actual `w : GlobalPlumbingPushOff.NormalDisk`, `normalSection`
is an actual continuous map from the finite source disk to that normal disk.

All actual centers are at distance at least 2 from distinct centers, so the
radius-1/2 cutoff supports are disjoint. Consequently `0 ≤ eta ≤ 1`.
`normalField_hole` proves, on **every entire closed radius-3/8 neighborhood
of every port center**, `normalField sign w z = w`. This neighborhood is
strictly larger than the closed radius-1/4 source hole. Every factor becomes
one there, including factors belonging to the other kinks.

## Exact zeros and regularity

If `eta(z) ≠ 0`, then `abs(Im z) < 1/2`, because every finite port center
is real. In this strip each `q_k` has strictly positive real part, since

```text
Re(q_k(z)) = ((Re z - 4k)^2 - (Im z)^2 + 9/4) / 9 > 0.
```

Thus the interpolation to one cannot introduce a zero. The exact zero
classification is proved on the **whole complex plane**:

```text
normalField sign w z = 0
  iff exists a : Fin n × Bool, z = zeroPoint a       (w != 0),
zeroPoint(k,b) = 4k + (if b then 1.5i else -1.5i).
```

`zeroPoint_injective` proves these are `2*n` distinct points, and
`zeroPoint_mem_interior` proves every one lies in the interior of the actual
source disk, whose radius is `4*(n+1)`. The native zero set equals their
actual range, is finite, has cardinality `2*n`, and the whole outer boundary
is nonzero. None of these facts is an input hypothesis.

Near every actual zero the cutoff vanishes, since its imaginary absolute
coordinate is `3/2`. Continuity of the actual product, with value zero at
that point, gives a neighborhood with `norm F < 1`; on that neighborhood
the final normalizer is exactly one. The theorem
`normalField_eventuallyEq_polynomialProduct` therefore proves an actual
germ equality between the bounded field and the finite product of the
signed quadratic factors.

Splitting off the unique vanishing factor yields the actual derivative
of `normalField` at `zeroPoint(k,b)`. Its coefficient is

```text
w * product_(j != k) polynomialFactor sign j (zeroPoint(k,b)).
```

Every factor of this coefficient is nonzero by the exact zero classification
and injectivity of the labelled zero points. In the product rule, derivatives
of the remaining factors are multiplied by the vanishing selected factor
and disappear. Thus `hasFDerivAt_normalField_zero` transfers the genuine
single signed-quadratic derivative through the proved germ equality.
The actual real determinant is

```text
if sign k then norm(coefficient)^2/9 else -norm(coefficient)^2/9.
```

For `w != 0` it is nonzero. Its integer sign is `+1` for `sign k = true`
and `-1` for `sign k = false`, for each of the two actual zeros. No smoothness
of the global max/min cutoff is assumed; differentiability at the actual
zeros is derived from the polynomial germs.

## Genuine normal index

`zeroSetEquiv` is a proved bijection between the finite labels and the
**actual** native zero-set subtype. Transporting the native `finsum` along
this bijection and reading every summand's actual derivative sign proves

```text
normalIndex_eq_signed_sum sign w hw :
  ComplexNormalIndex.normalIndex (FiniteKinkPorts.outerRadius n)
      (normalField sign w)
    = (-2 : Int) * sum_k (if sign k then -1 else 1).
```

`normalIndex_normalDisk` is the actual normal-disk version. The hypotheses
are the given finite sign function and `w != 0`; no expected index equality,
zero-set hypothesis, or regularity field is supplied.

For `n=0`, the actual product is empty and equals one. Accordingly
`normalField_zero_kinks` proves the entire field equals `w`. For nonzero `w`
its zero set is empty and `normalIndex_zero_kinks` proves index zero. No
positive-count assumption is used anywhere.

## Official verification

From the workspace root:

```text
python3 research/finite_corrected_section/check.py \
  FiniteCorrectedField FiniteCorrectedZeros \
  FiniteCorrectedDerivatives FiniteCorrectedIndex
python3 research/finite_corrected_section/verify.py
```

The completed author gate is **PASS**, using official Lean 4.35.0,
commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All four complete
sources were freshly rebuilt into this batch's `objects/`, with empty
diagnostic logs. All **87** public declarations report only `propext`,
`Classical.choice`, and `Quot.sound`. The **5009** actual header-import
sources and **5045** total tracked source/configuration/checker records
have unchanged before/after hashes. Forbidden-token and unresolved-import
checks are empty. Evidence is `evidence/verification.json`, the complete
source and axiom logs, environment, and hash manifests. Independent peer
review is a separate gate.

## Scope

This constructs a genuine model normal section and computes its native
finite regular-zero index. It supplies the opposite contribution to the
finite signed kink crossing sum. It does not by itself assert preferred
framing, an ambient relative intersection invariant, ambient isotopy,
Casson-handle standardness, or the original four-dimensional recognition
theorem. Canonical modules, frozen proof sources, reference sources, and
project configuration were not modified.
