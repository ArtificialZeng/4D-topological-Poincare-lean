# Original H3 Whitney corner quadrants

Author base `38c8e8213a759a21cc8f2260eb536ec7a38fa0f9`. The private source packet is
`4766ab8a7681ac1169ea78a26a7bc967bb76785f`. ACK and all work are in this scope.

## Earned results

- `original_source_corners` supplies all four native source germs directly from
  the given `BPairCertificate`. The smoothness of each coordinate curve follows
  from the exact native smooth arc and its chart-coordinate identity.
  Injectivity of the native derivative gives nonzero coordinate velocity.
  At a terminal endpoint the outward velocity is minus the derivative at one.
  The source map uses the entire reparametrized arc on its real axis and the
  rotated outward velocity as its imaginary direction. The two-dimensional
  inverse function theorem gives a native partial diffeomorphism at each
  endpoint, including both nonlinear terminal germs.
- `actualCornerTarget_holds` and `original_corners_literal` give the two
  four-dimensional charts when the actual `SheetGerms` are supplied in the
  chosen interior charts of `T.Nsmooth i 7`. The local map is the sum of the
  exact reparametrized sheet reads minus their common center. Its inverse
  gives the two sheet axes. The plane of the two real coordinates restricts
  to a smooth injective quadrant. The boundary reads are the actual
  `D(s), A(1-t)` and `D(1-s), A(t)` at the respective corners. The result
  retains both dependent hit events and the same embedded physical circle.
- `CornerChart.quadrant_derivative` computes the derivative in the specified
  original level chart. `normalCoordinates L` is the derivative of the
  unused-coordinate projection of the inverse branch-sum chart. Its kernel
  consists exactly of the image of the real tangent plane under `L`.
  `ActualCorner.original_normal_jets` sends the quotient classes of the
  two actual unused native sheet derivatives to `(1,0)` and `(0,1)`.
  `sourceFrame_positive` gives the positive determinant of the outward
  source frame, and `diskComplement_swap` verifies the single swap between
  sheet block order and disk tangent/complement order.
- `ActualCorner.selected_sheets` shrinks the chart using the original sheet
  embeddings and both native source charts. In this neighborhood the two
  full selected sheets are detected exactly by vanishing of the opposite
  complex coordinate. `ActualCorner.third_sheet_room` gives a further
  avoidance neighborhood from genuine absence of all third hits.
- `nativeGerms_of_orientedSheets` takes R2 `OrientedSheets` on the same
  literal maps. Given exact local coordinate changes from the R2 source
  charts and a common R2 ambient chart to the specified original level
  reads, it supplies the original-chart `SheetGerms` with the requested
  chart equality. R2 transition maps give smoothness on open read domains.
  Its transverse determinant gives invertibility of the original combined
  derivative by the chain rule.

## Residual

The old `SignedSheets.transverse` data supply a topological chart and setwise
sheet equations. Differential compatibility of the actual sheet maps with
the chosen original level atlas, including complementary derivatives at both
hits, remains geometric input. The R2 bridge discharges those derivative and
smoothness conditions when actual R2 sheets and the stated coordinate
compatibilities are available. The supplied packet also leaves third-sheet
exclusion at the two hits and agreement of the old labels with geometric
orientation signs open. The local quotient basis supplies local coordinates.
Comparison to a globally prescribed Whitney framing, the Whitney disk, and
DET remain separate obligations. The full original theorem remains unproved.

## Verification

The private input binding checks the source and official receipts of the
sheet-pair packet against the pinned integration commit and the author base.
It checks their live objects against the committed verification manifest.
The check also binds the frozen H3 and R2 objects and the remaining inherited
suppliers. The compiler resolved the expected private objects. The final
[verification record](VERIFICATION.json) binds the 12
local modules and checks 12,272 imports for conflicting objects.

Official Lean 4.35.0 compiled the exact source and two-corner targets, the
literal consumer, the R2 adapter and the closure audit under the
240 s, 8 GiB and 8,000,000-heartbeat guards. `H3CornerSafety-002` passed in
200.1 s at 4.93 GiB peak RSS. It checked 231 owned
mathematical declarations and 62,182 constants in their type and proof
closure, including inductive constructors. The source and corner proofs,
literal consumer, R2 adapter and auxiliary results use only `propext`,
`Classical.choice` and `Quot.sound`.
