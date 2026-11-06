# Original sphere-safe open chart for one Whitney piping arc

Task CX-NATIVE-WHITNEY-PIPING-SPHERE-SAFE-WINDOW-20261107, author `/root/corner_germs`.

## Exact result

`nativeWhitneyPipingSphereSafeAmbientWindowTarget_holds` proves the frozen raw
target in `NativeWhitneyPipingSphereSafeWindowCore`.
`nativeWhitneyPipingSphereSafeAmbientWindow_literal` supplies its complete literal
form in `NativeWhitneyPipingSphereSafeWindowMain`. Both declarations live in
`Poincare4D.ActualNativeWhitneyPipingSphereSafeWindow`.

The proof consumes the actual same final `β`, original `g` and `D.Δ`, corrected
data `C`, the original cell family `P`, and the selected mixed source pair.
The joint final-lens certificate excludes a sphere hit at the start. The existing
sphere-arc theorem then returns one actual `γ` and its same-chart shrunken closed
cells `P′`, with all its old reads retained. Both cap feet lie in the original
open disk, have unique full closed-disk fibers, and are distinct.

The only possible contacts of the physical arc with the closed cap are its two
endpoints. Uniqueness and interiority of those endpoints exclude the cap rim
and old cap double images. Together with the actual sphere and shrunken-cell
avoidance this proves that the physical arc misses the compact union

```text
Qsafe = (union of closed P′ cells) ∪ (g-image of cap rim ∪ old cap double images) ∪ range S.
```

The existing whole-tube construction supplies a physical tube in the original
ambient space. Composing with the fixed `arcSplit` and restricting its target
to the open complement of `Qsafe` preserves both literal maps, the exact
source/target intersection formulas, the entire original axis with its inverse,
and its pointwise open germs. Every point of the resulting open target avoids
`Qsafe`.

## Provenance and next consumer

The raw contract and complete literal are frozen at proof `003250f748bd515907aa845d94510addb7853a9b`
and source integration `28fb654f7119b94c1ccbf9854c1172f29cb43c06`. The actual sphere arc
is supplied by integration `6c7a1a65d`, and the native whole tube by `2126def01`.
The original joint framed family supplying the raw inputs is integrated at
`9a841a99d`.

The next proof can use the same `γ`, `P′`, physical window and the two original
cap feet in the actual endpoint/source strip, matched physical strip, simultaneous
windows, and compact cap-finger clearance. The cap finger, complete mixed
clearance, embedded Whitney disk, DET, Casson standardness, and the original
Poincaré theorem remain proof obligations.

## Verification

The bounded Lean 4.35 compiler accepted Target002, Literal001, Core002,
Main001, and Audit001 with zero warnings. Audit checked 10 owned declarations
(1 private, 5 generated), 58,131 declarations in the actual dependency closure,
6 supplier declarations, and both exact supplier types for the one raw theorem
and its full literal. The permitted axioms are `propext`, `Classical.choice`,
and `Quot.sound`.

Target001 failed on namespace resolution. Core001 failed on the composite-map
germ coercion. Both source snapshots and logs are retained. Neither failure
hit the resource guard. `verification_binder.py` binds the accepted objects
to their exact source snapshots, upstream suppliers, and frozen raw commits.
See `VERIFICATION.json` and `build/` for the receipts. This is author
compilation and a source-bound gate.
