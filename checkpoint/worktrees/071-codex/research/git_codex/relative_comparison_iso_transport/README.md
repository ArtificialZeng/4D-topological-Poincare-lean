# Strict relative-comparison transport

`import RelativeComparisonIsoTransport`
Namespace: `LashofRelativeComparisonIsoTransport`.

## Terminal

`transport p q d1 d2 p' q' d1' d2' a1 a2 b1 b2 sqP sqQ sqD1 sqD2 comparison'`

All four isos point from original objects to primed objects. The four given
squares are p≫a2.hom=a1.hom≫p', q≫b2.hom=b1.hom≫q',
d1≫b1.hom=a1.hom≫d1', d2≫b2.hom=a2.hom≫d2'.
`StrictRelativeComparison` is the literal original arbitrary-K contract:
for each f2, phi1 and chosen h2, produce f1 with f1≫p=f2 and h1 with
h1.h≫q=h2.h. It does not weaken the conclusion to equality of homotopy classes.

## Mathematical implementation

Push input maps through a2.hom and b1.hom. Push the actual h2 map through
b2.hom and prove its two endpoints using the supplied forward squares.
Apply the primed proved comparison once. Return f1'≫a1.inv and the actual
homotopy map h1'.h≫b1.inv. The inverse squares are proved from the forward
squares and actual iso laws. The final whole-homotopy equation cancels the
literal b2.hom≫b2.inv. No Kan, fibration or extra equivalence assumptions.

This is an abstract transport lemma, not a new model-handle theorem. Root
instantiates its primed hypothesis with the existing actual original index2
and index3 model comparisons in chart_handle_comparison. That hypothesis is
not counted as discharged geometry within this helper alone.

## Verification

Official Lean 4.35.0, exact receipts RelativeComparisonContract-001 and
RelativeComparisonIsoTransport-002, exit0/zero warnings. The two theorem
queries use only propext, Classical.choice, Quot.sound. The typed contract
was compiled first. Failed development run -001 is retained and excluded
from acceptance; its endpoint definitional wrapper was exposed explicitly.
No existing source or bank changed; no public push or full Poincare claim.
