# Movable original coincidences for a finite fixed-sheet family

The exact frozen targets are movableFixedSheetRetainingTarget and
movableFiniteFixedSheetsPreparationTarget, in Poincare4D.ActualMovableFiniteSheets.
Both retain the complete original native manifold / smooth disk / S,C,U,A / rank /
interiority / self-transversality / self-no-triples / A-clean hypotheses and conclusions
of the corresponding 60e00ac7f targets, but no longer require C contained in U.

Instead the one-step target assumes only every actual ORIGINAL coincidence with the
NEW fixed sphere map has its disk parameter in U; the old finite-sheet transversality
conditions are kept. The final finite-family target assumes that original coincidence
movability for every fixed g_i; it has no old mixed transversality, finite hit list,
successful replacement or future-capture input.

## Actual proof and same-witness behavior

MovableFixedSheetRetainingCore adapts the committed root retaining proof at 60e00ac7f:
the original cover supplier only uses movability at actual coincidences. Its input is
now directly supplied by hmove rather than the stronger C subset U. The same actual
charts, bumps, masterFamily, boundary-clean ball and old-sheet common ball are used.
One selected parameter gives the new mixed transversality and retains all old sheets.

MovableFiniteSheetsCore proves two genuine missing transport facts. First, the compact
support of RelativeReplacement d beta U lies in U, so at any z outside U its actual
source germ yields beta z=d z. Second, a beta/g coincidence outside U would therefore
be an ORIGINAL d/g coincidence outside U, contradicting original movability. This proves
the next step's gate for the current beta, instead of assuming it. Finite induction
retains one final beta, the same original S/C/U/A and the SAME RelativeReplacement from
the original d; composition over U union U simplifies to U. Empty finite families use
the original d and its actual identity homotopy. No Nonempty family premise is added.

## Consumers and precise limitations

Import MovableFiniteSheetsCore; call
Poincare4D.ActualMovableFiniteSheets.movableFiniteFixedSheetsPreparationTarget_holds.
The one-step module is MovableFixedSheetRetainingCore, theorem
movableFixedSheetRetainingTarget_holds. Root owns the planned original target-curve /
protected residual consumer and the remaining hcross assembly.

This theorem concerns the ENTIRE image of each fixed sphere map g_i. The earlier sphere
cover K subset range q does not identify its exact range: it is invalid to infer this
movability gate merely from movability against e(K) if e(q(S2)) overshoots e(K). No such
adapter is claimed. An exact-range parameterization or explicit movability for the whole
auxiliary sphere is still required in that application. This package does not expand scope
to construct one.

A-cleanliness is not pointwise fixing A; RelativeReplacement fixes outside U and gives
endpoint source germs outside a compact subset of U. Its homotopy is continuous, not a
proved regular homotopy or ambient isotopy. Full original collar control, hcross/mixed
no_triples, embedded Whitney disks, DET, infinite Casson and the original theorem remain
separate. All initial geometry assumptions remain visible and are not declared discharged.

## Provenance and validation

The retaining/common-ball machinery and finite induction layout are adapted from root's
committed 60e00ac7f package, with original supplier source pins in SOURCE_PINS.json. New
Codex work is the weakened original-movability interface and its actual relative-germ
transport through finite induction. Old scopes are unchanged. No supplier rebuild.

Target001 was actually compiled before the frozen SHA was recorded and before Core was
written. Final raw types are expanded verbatim; the all-owned audit checks transitive
standard axioms and forbidden declarations. VERIFICATION.json is produced only after
all final actual receipts succeed and source/snapshot/log/object binding is checked.

Final acceptance: all five actual modules Target001/RetainingCore001/Core001/Raw001/Audit001
exit 0 with zero warnings, ALL 10 / PRIVATE 0 / GENERATED 2. Exact frozen raw, elaborated
type equality, transitive std3/safety and source-bound verification all PASS. No failed
Lean build occurred in this task; no supplier was rebuilt. This is author validation,
not independent mathematical acceptance or completion of the original theorem.
