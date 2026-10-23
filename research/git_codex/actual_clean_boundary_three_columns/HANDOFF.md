# Clean boundary three-column independence

Task CX-ACTUAL-CLEAN-BOUNDARY-THREE-COLUMNS, contract 7589cda9c.
Proof and source-bound evidence commit: `d3d6db5569f82ebce89633e1d83af3ceca40b408`.

## Real output

`Poincare4D.ActualCleanBoundaryThreeColumns.cleanBoundaryThreeColumnsTarget_holds` proves the frozen generic exact theorem: injective A,B : C ->L[R] E, A(1)=B(1), and A.range intersect B.range = span R {A(1)} imply independence of [A(1),A(i),B(i)]. The raw `actual_clean_boundary_three_columns` repeats the complete target type.

`boundaryColumns_linearIndependent` directly supplies the existing WhitneyBoundaryRealization.boundaryColumns definition. `threeColumns_injective_coordinate_transport` transports the same actual triple under an injective target coordinate map using Mathlib's existing map theorem.

## Actual validation

Official Lean 4.35.0 Target001/Core002/Consumer002/Raw001/Audit001: exit 0, zero warnings. Receipt: `build/AuditCleanBoundaryThreeColumns-001.json`. ALL 5 / PRIVATE 0 / GENERATED 0; exact raw/main/target, std3 and safety PASS. Three explicit #print axioms queries also show only the standard three. All attempts preserved and source-bound evidence in VERIFICATION.json/MANIFEST.json. Author verification only, no new independent semantic review claimed.

## Remaining original consumer

Root is separately producing the original globalHalfDisk/radial/source-chart derivative ranges and shared-axis derivative. The present theorem has no conclusion-equivalent LI input, but it does retain ordinary rank, common-column and exact intersection hypotheses. It does not claim those actual geometric premises already proved, nor supply adapted D0, full BoundaryData, prescribed framing, embedded disks, DET or actual cancellation.

No foreign source edited, no supplier rebuilt, no extra model or UI activity, nothing pushed.
