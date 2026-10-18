# Exact zeros of the actual normal section

This research batch has two proof sources and 29 public declarations. It uses the frozen actual cutoff field and bounded normal section in `../normal_section_construction/NormalSectionConstruction.lean`; it does not reconstruct their cutoffs or assume their zero set.

- `ZeroPositions.lean` defines `NormalSectionZeros.zeroPoint b` (`true` is `+(3/2)i`, `false` is `-(3/2)i`) and the actual source-disk points `zeroSource b`. It proves the quadratic has exactly these two distinct roots. Each is in the actual source interior and outside piece, has distance at least `3/2` from both hole centers, and has norm `3/2 < 2`, before the retained outer collar. The whole radius-`1/8` ball is also in the outside piece and before that collar.
- `SectionZeros.lean` proves that the imported actual field has exactly these zeros on the whole complex plane. The hole-cutoff region has strictly positive real part; a zero of the remaining radially truncated polynomial must have norm at most `3/2` and hence lies where its radial cutoff is zero. Thus no interpolation zero is assumed or omitted.
- `field_near_zeroPoint` proves the actual field is exactly `(z^2+9/4)/9` on each open radius-`1/8` ball. `field_eventuallyEq_polynomial`, `normalField_eventuallyEq_polynomial` and `normalSection_eventuallyEq_polynomial` provide the corresponding actual germs.
- `normalSection_eq_zero_iff negative w hw x` proves the literal bounded normal section has precisely `zeroSource false` and `zeroSource true` when the normal parameter `w` is nonzero. `normalSection_near_zeroPoint` is its exact local formula, including the actual sign-dependent `planeTwist (!negative)`.

The frozen source hashes are in `source-freeze.json`. `verify.py` freshly compiles the construction dependency, both own sources and every own public axiom query, and checks the complete import-header source/configuration hashes. The actual terminal result is in `evidence/verification.json`; independent review is a separate gate.

No local derivative index, total signed-intersection invariant, preferred longitude, parent peripheral reference, or zero-framing conclusion is claimed by this batch. In particular the exact two zeros are additional outside intersections only after composing with, and using the classification theorem for, the actual displaced-core map.
