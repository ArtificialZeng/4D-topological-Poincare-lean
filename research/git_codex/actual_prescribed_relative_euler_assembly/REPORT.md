# Actual prescribed relative Euler comparison

The exact existing `Poincare4D.ActualPrescribedFramingConsumerSpec.prescribedRelativeEulerTarget` is proved by `Poincare4D.ActualPrescribedRelativeEulerAssembly.prescribedRelativeEulerTarget_holds`. `PrescribedEulerConsumer.lean` repeats its full original telescope and conclusion. Official Lean 4.35, final all-owned gate ALL6/4 mathematical modules, 2 generated/internal, 0 private, zero current warnings, standard three axioms only. No owned axiom/unsafe/partial/implementedBy. One failed consumer elaboration (ambiguous complexLens namespace) is preserved and fixed by full qualification, without changing the target type.

## Actual theorem, not a framing-zero claim

For the original protected immersed disk B, actual inserted disk B', actual prescribed whole-boundary section theta, RelativeTwistGeometry G, the original source homeomorphism e with BoundaryComparison, and actual old/new disk normal coordinates agreeing on the entire unchanged complement, the proof constructs the actual continuous GL(2,R) transition L and proves

`integerWinding D'.loop = integerWinding D.integer.loop - orientationSign (L center) * modelIndex sg`.

No desired winding equality, degree, nullhomotopy, successful extension or chosen transition sign is an input. NativeReading is the real new normal quotient reading of the original scaled chart vector. The original source orientation reversal supplies the minus sign; `loopQuotient` means NEW divided by OLD throughout.

## Dependency chain and reuse

1. C4 actual native derivative/transition and boundary-index supplier (2a63d37d) constructs L and its boundary loop, with index orientationSign(L)*modelIndex.
2. C4 actual open-patch derivative and original boundary ratio traces (39f3b87e) supply the pointwise new/old ratio on the same rectangle and original circle. These are proved producers, discharged in PrescribedEulerMain, not remaining function parameters.
3. Root original scalar excision a5f39ba43 proves the orientation-reversing relation between the actual original circle and rectangle boundary.
4. Root native old-baseline zero winding fccb08cff comes from its actual nonvanishing extension over the contractible rectangle (678be839 old reading). It removes the OLD denominator without assuming a nullhomotopy.
5. DeepSeek literal quotient winding (4fe45cc35) converts new/old quotient winding to the exact integer difference. No reconstruction or duplicate proof was commissioned.

`AssemblyCore` is the explicitly conditional adapter. `PrescribedEulerMain` discharges both its native inputs using C4's proved theorems. The source/object/receipt and source-commit bindings are recorded in SUPPLIER_PINS.json. Environment receipts preserve the configurations actually used, including historical descriptive metadata inherited from the baseline environment; the actual compiler source/output paths and Lean search path are explicit, and current metadata now names this scope correctly.

## Remaining original geometry and milestone boundary

G and actual relative coordinate agreement are the original raw target's geometric data. C1 matching c8804b426 produces the latter for a supplied G. The first attempted original G assembler incorrectly forced its uncut-patch neighborhood to equal the much larger negative-cutoff support neighborhood V; C1 refuted THAT assembler in ae630ccb5. Neither G itself nor the present Euler theorem is that refuted proposition. The source-faithful continuation keeps original V/D and produces a distinct open Vg = D intersect {q | -eta/2 < q.2}; the unchanged G type is used on Vg. C1's actual construction remains pending as of this report.

Two-sign transition orientation coherence, finite iteration on genuine changed collars, prescribed integer zero, smooth representative/relative framing, embedded/disjoint Whitney disks, Casson standardness, DET, actual handle cancellation and full Poincare remain separate obligations. A new WholeCollar is not the old normal-only OpenWholeCollar. This packet must not be reported as an original framed Whitney disk or as an embedded disk.

Bounded semantic milestone review lives separately in actual_prescribed_relative_euler_review; its result is not presumed by the author gate. No full-repository recompile or public push was performed.
