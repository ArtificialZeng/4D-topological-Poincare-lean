# Scope and proof of the radial coordinate bridge

## Exact global statement

For the actual fixed `portRadius=1/4`, the subset `{z : Complex | Re(z)<1 and portRadius<norm(1-z)}` is open and homeomorphic to `Real × Ioi portRadius` by the formulas in README. The homeomorphism is total on this source, not restricted to a small germ.

## Decisive algebra and topology

The source inequality gives `a=1-Re(z)>0`. The actual complex norm satisfies `rho^2=a^2+Y^2`; hence positivity and `D^2=1+(Y/a)^2` imply `rho=a*D`. Conversely, the explicit reconstructed complex point has squared distance to 1 equal to `rho^2`; its norm equals positive `rho`. These establish the complete source/slope/radius inverse identities. Division is continuous because the domain itself proves the denominators nonzero.

For each real slope `y`, `D>=1>R`. Therefore `rho -> R+(1-R)*(rho-R)/(D-R)` is an affine homeomorphism of `(R,infinity)` to itself, whose inverse is explicitly `L -> R+(L-R)/(1-R)*(D-R)`. The coefficients vary continuously with `y`, so this yields an actual product homeomorphism, composed with the preceding one.

Substituting `rho=a*D` proves the exact rational collar-time identity. The final lemma applies canonical `CutPlaneRoof.halfInverse_time`, including its actual half-outside base and port labels, and proves equality with the same actual absorbed long length. The additional `abs(slope)<=3` is precisely the cut-plane roof condition; it is not imposed on the global radial homeomorphism.

## Remaining seam obligations

This batch does not assert that the whole original tube near its end already equals a chosen three-dimensional extension. The exact original tube time/phase readings, a short circle-phase chart, compact exclusion of other tube portions and the exact actual union-membership predicate still need consumers. No ambient local-flatness or Kirby/preferred-framing assertion is made.

## Evidence

The single proof source is locked by `source-freeze.json`. Initial whole-source compilation is in `direct-check.log`; the full fresh author source/public-axiom/hash gate is in `evidence/verification.json`. All 31 public declarations, including the type abbreviation and both intermediate homeomorphisms, are queried. The author gate is not an independent referee verdict.
