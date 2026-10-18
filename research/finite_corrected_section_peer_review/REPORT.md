# Independent review of the finite corrected section

**FINAL PASS.** All four fresh complete-source checks have empty diagnostics;
all 87 public queries use only `Classical.choice`, `Quot.sound`, and
`propext`. All 5,009 actual import-header sources and 5,048 tracked hashes
remain unchanged. Forbidden tokens and unresolved imports are absent, and
all four frozen proof hashes match.

All four final proof sources were read in full, including their actual
polynomial-derivative and port-coordinate references. No author, canonical,
reference or configuration file was edited. The frozen sources are:

| Source | Public declarations | SHA256 |
| --- | ---: | --- |
| `FiniteCorrectedField` | 40 | `17a3ac6f8fe047925b0dcbe01f5e7bbff1abc82d1b08a7d61e0d18056e4d1353` |
| `FiniteCorrectedZeros` | 18 | `9a8e7fd0a507f3b55004533c9ebf012494c995e36d20e9307f5ec3fe9a354e3b` |
| `FiniteCorrectedDerivatives` | 19 | `4a897f748ca82667fc3c19292d40b1e0e3e4354ef4617857c84cb287d6812ea2` |
| `FiniteCorrectedIndex` | 10 | `16691128430130ccf5e71c23aaf17f19b8917c6204b21f96215203305c8ba19c` |

## Mathematical checks

* The field is explicitly constructed for every finite kink count and
  independent sign family. It uses one common sum of hole cutoffs, then the
  entire finite product, followed by division by `max 1 (norm product)`.
  Actual port-center separation proves that at most one hole cutoff is
  nonzero, so the common weight lies in `[0,1]`.
* On every whole closed radius-`3/8` hole neighborhood, the common weight is
  one. Every factor is therefore one there, including factors belonging to
  other kinks. The whole product, its normalization, and the normal field
  genuinely equal the prescribed normal value. The field's norm is globally
  at most its normal parameter's norm, so a normal-disk parameter gives an
  actual bounded continuous section on the source disk.
* Where the common weight is nonzero, the imaginary coordinate has magnitude
  less than `1/2`. Every translated quadratic then has strictly positive real
  part, as does its blend with one. Thus the cutoff cannot introduce an
  extra zero through complex cancellation. Where the weight is zero, the
  factors are the actual signed quadratics.
* The exact zero set on the whole plane is `4*k ± (3/2)*I`, not merely a
  collection of known zeros. Twists are invertible and the normalizing
  denominator is always positive. For nonzero normal parameter these are all
  field zeros. Real coordinates distinguish kink indices, and the two
  imaginary coordinates distinguish the two roots in one kink. All lie
  strictly inside the actual source disk, which also proves outer-boundary
  nonvanishing and the exact finite zero-set subtype description.
* The nonsmooth global cutoff and norm/max normalization are not assumed
  differentiable. At each actual zero, the imaginary margin makes the
  common weight identically zero on a genuine neighborhood. Continuity of
  the actual entire product, whose value there is zero, makes its norm less
  than one on another genuine neighborhood. The actual normal field is
  therefore eventually equal to the polynomial product with no
  normalization. This is the source of its actual derivative.
* In the product rule at such a root, the derivative term involving the
  other factors is multiplied by the vanishing factor. The remaining
  derivative has coefficient equal to the prescribed normal value times
  the actual product of all other signed factors at that root. No other
  factor can vanish there: the exact root classification and root injection
  would force its kink index to be the excluded index. Hence the coefficient
  is genuinely nonzero.
* The real derivative is explicitly transported through the signed twist
  and complex multiplication. Its determinant is the nonzero coefficient
  norm squared divided by nine, with the sign opposite to that kink's raw
  crossing sign. The coefficient accounts for the full product; a
  one-factor derivative is not substituted without those factors.
* `zeroSetEquiv` is an actual two-sided equivalence from `Fin n × Bool` to
  the literal normal-field zero subtype. The index is reindexed through it
  and summed from the proved determinant signs. Finiteness and regularity
  are derived, not input hypotheses selecting the desired index.
* For `n=0`, the product is the actual empty product one, the normal field
  is constant, its zero set is empty when the parameter is nonzero, and the
  actual index and sign sum are zero. No nonempty-label assumption or
  infinite-support `finsum` convention is used to obtain this case.

No mathematical repair is requested. This batch constructs the bounded
regular field and computes its actual normal index. It does not itself
claim a preferred longitude, ambient intersection invariance, or a Casson
handle standardness result; subsequent actual push-off/count consumers must
use the stated field and geometric interfaces.

## Independent verification

The peer checker uses official Lean 4.35.0, rebuilds the four complete sources
in dependency order into new peer-owned objects, and queries all 87 public
declarations. There are no external raw dependencies in this batch. The
actual import-header closure, configs, provenance and frozen source hashes
are compared before and after. Author objects are not reused for the four
checked sources. Exact commands and the terminal result are retained in
`evidence/verification.json`, and every query is recorded in
`evidence/AxiomAudit.lean`.
