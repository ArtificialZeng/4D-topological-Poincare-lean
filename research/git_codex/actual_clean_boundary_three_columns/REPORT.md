# Clean boundary three-column independence

Task CX-ACTUAL-CLEAN-BOUNDARY-THREE-COLUMNS, integration contract 7589cda9c. Author proof, not independent review.

## Exact existing-helper check

Read the actual MovingBoundaryChart.lean: boundaryColumns is exactly the three derivative columns [Ddelta(1), Ddelta(i), Dchi(i)], and the moving-chart theorem assumes their linear independence. It does not derive this from the intersection of two injective planes.

Read actual_open_edge_whitney_class/source/EdgeTangentAlgebra.lean: actual_edge_tangent_intersection computes D.range intersect N.ker from explicit normal derivative values; quotient_sheet_image_finrank computes the quotient image rank. Neither states the present three-column theorem. The new core reuses Mathlib Fintype.linearIndependent_iff and Submodule.mem_span_singleton; the coordinate consumer reuses Mathlib LinearIndependent.map'. No existing geometric producer is rewritten.

## Actual statement and proof

For any real normed vector space E, injective real continuous linear maps A,B from C, equality A(1)=B(1), and the exact equality A.range intersect B.range = span R {A(1)} imply linear independence of [A(1),A(i),B(i)]. There is no supplied independent triple and no finite-dimensional or four-dimensional target assumption.

For a relation with coefficients a,b,c, the vector c*B(i) is in both image planes. The common-line description writes it as k*A(1)=k*B(1). Injectivity of B gives c*i=k*1, whose imaginary part forces c=0. Injectivity of A applied to a*1+b*i then gives a=b=0. This supplies the native finite-sum criterion for independence.

## Actual consumer

boundaryColumns_linearIndependent directly specializes to the existing boundaryColumns delta chi t definition, without modifying any columns or choosing a favorable frame. threeColumns_injective_coordinate_transport preserves the actual triple under an injective real continuous linear coordinate map.

The original geometric caller must still supply actual derivative injectivity, the common first derivative (from a genuine open shared-axis identity), and the real intersection-line equality. This algebra packet does not claim these geometric inputs are discharged for the original Whitney disk/sheet. It is the necessary linear algebra consumer for the adapted stationary chart; it is not that chart, full BoundaryData, a prescribed Whitney frame, an embedded disk, DET, actual handle cancellation, arbitrary Casson standardness or original Poincare.

## Validation discipline

Official Lean 4.35.0; frozen Target001 compiled before Core. Only owned sources are compiled; old suppliers are reused, not rebuilt. Exact Raw repeats the frozen generic target. The owned gate checks raw/main/target type equality, all owned public/private/generated declarations, transitive standard-three axioms, and forbids owned axioms, unsafe, partial and implementedBy replacements. Failed build attempts are preserved; final receipts are documented in VERIFICATION.json after completion.

## Actual final acceptance

Target001/Core002/Consumer002/Raw001/Audit001 all exited 0 with zero warnings. ALL 5 / PRIVATE 0 / GENERATED 0, exact generic target/main/raw agreement, standard-three-axiom and safety PASS. All accepted current sources, historical source snapshots, logs, environment snapshots, wrapper and objects match their bound receipts. Early failures were a sum association/coercion normalization and Mathlib map kernel API mismatch; all attempts are preserved.
