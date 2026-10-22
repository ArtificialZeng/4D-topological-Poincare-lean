# Actual prescribed whole-boundary relative Euler: next consumer specification

**SPECIFICATION ONLY, NOT A PROOF.** The final `PrescribedRelativeEulerTarget-005` actually compiles on official Lean4.35, exit0, zero warnings. Both frozen propositions have only the standard three axioms. Neither has a theorem proving it in this packet. All unsuccessful attempts are retained. Stage1's accepted TYPE CHECK alone was superseded after the concrete collar-type mismatch below; it is not accepted as a faithful final consumer.

## Decisive existing-container mismatch

`IntervalBridgeRibbon.normal_eq/base_eq` (lines162-163) force a middle ribbon to have inverse-tube coordinates `(a+sigma*n(t), gammaL(t))`. `OpenWholeCollar.lower_middle` retains that exact full normal-only formula on an open source patch. The true inserted twist instead has inward derivative containing `sin(theta)*canonical sphere transverse vector`. The sphere base therefore changes in the inward direction. It cannot be certified as a new `ProtectedGenericDisk` over another collar in that SAME normal-only middle-ribbon container merely by changing n(t). Requiring that would risk an empty premise, not solve global insertion.

The final specification uses `InsertedDisk`: the actual new globally smooth d', native rank/interiority on the SAME complexLens, and no successful collar field. This lives ONLY in this specification scope; no old library structure is changed. A broader genuinely prescribed twisted collar and its complete frontier correspondence remain explicit missing geometry.

## Exact compiled interfaces

Namespace `Poincare4D.ActualPrescribedFramingConsumerSpec`; source `source/PrescribedRelativeEulerTarget.lean`.

- `sourcePoint tau eps q = planeCoordinates.symm (oldSource tau eps q)` is the SAME existing actual source. No new disk parameterization is chosen.
- `RelativeTwistGeometry B B' theta room tau eps sg U V` names the genuine insertion OUTPUT requirements: same local fitted patch on OPEN V; same old open germ outside the relative patch; unchanged full physical boundary; canonical old literal actualFrontierLift; new quotient continuity/nonvanishing of that EXACT transported native lift; canonical bottom e1/native-vector equality INCLUDING theta.sign; and the exact original incidence ledger. It assumes no winding, extension or desired Euler integer.
- `transportedPrescribedLift` transports the OLD fixed native theta vector to the new base. `insertedSigma` takes its actual quotient class and the SAME circleFrontier parameterization. This is a typed actual normal section, never selected from a free frame. Identifying it with the full new geometric Whitney prescription, using a correct new collar, is a separate unresolved source-correspondence leaf.
- `RelativeCoordinateAgreement` requires actual old/new REAL-linear disk coordinates to agree on every original ambient vector class on the genuinely unchanged complement, including the three gluing sides. Independent integer-framing outputs do not satisfy this by definition.
- `relativeCoordinateMatchingTarget` is the first explicit missing producer: from the geometric data and old integer coordinates, PRODUCE new `ActualIntegerFramingData` having that relative agreement. No matched frame or integer value is a hypothesis of that producer.
- `prescribedRelativeEulerTarget` is the actual topological/analytic consumer once the relative coordinates are produced. It must CONSTRUCT a continuous invertible transition from the explicit whole-patch reading to the genuine new native quotient coordinates, and prove the old/new integerWinding difference. It takes relative agreement explicitly, never hides it or assumes the desired degree. Its normal-orientation factor is read from the actual transition at the zero.

The positive whole model reading is explicitly `-conj composed with globalReading composed with T`, not the rational local reading where aCoeff can vanish. The target keeps its true original derivative-range quotient via the native chart derivative and eps scaling.

## Exact sign obligations

1. Arbitrary old/new global normal coordinates may reverse orientation independently. An unconditional signed difference between their arbitrary integers is false. The target retains both actual relative frame agreement and the determinant sign of the constructed local comparison.
2. `circleTime(z)=(Re z+1)/2`; `BoundaryComparison` sends the upper unit semicircle to the physical LOWER lens edge. Standard CCW Circle consequently runs that edge right-to-left. The original circleFrontier is opposite to usual physical CCW orientation; the existing sourcePoint fitting has positive local Jacobian. The target's extra MINUS is an explicit yet-unproved source-orientation/excision obligation. Its genuine necessary API is source-loop reversal. Existing target conjugation `u -> conj(c u)` does not prove source reversal `u -> c(u inverse)`.
3. The +/- local models have the SAME q2/q3 sheet reading because T flips only e1. Their opposite local normal-Euler indices do NOT imply opposite native disk-sheet intersection signs. A native oriented ledger needs the actual determinant/ambient orientation comparison. The frozen ledger therefore records the genuine actual coordinate reading, not an invented sign sum.

## Minimal remaining DAG / ownership boundaries

A. **Existing ongoing suppliers, do not duplicate**: C2 actual native room, C4 finite fitting and global insertion, C1 canonical bottom prescribed lower-section comparison. They must deliver the SAME old room/source/field, not arbitrary favorable data.

B. **Global insertion and isolation**: produce the changed smooth immersion on the same complexLens, the open outside germ, boundary values, and generic self-pair preservation. Local patch injectivity alone does not prove separation from the untouched disk.

C. **Correct new collar and actual prescribed lift**: broaden the native geometric collar representation as truly needed, and prove the entire prescribed native field equals the literal transported old one at ALL frontier points, including both old corners and upper edge. Reusing the old normal-only collar or old eq_open after the inward derivative changes is invalid. Current `insertedSigma` is exact old-field transport, not a claim that this geometric obligation is already closed.

D. **Finite incidence ledger**: actual selfPairs remain unchanged; lower-sheet interior incidences equal the old set plus the ONE sourcePoint(tau,eps,(tau,1/2)), which is not an old incidence. Old B proves finite SELF pairs, not finite lower-sheet intersections. Do not infer the latter. The set equation propagates finiteness only if an independent old incidence-finiteness premise/producer is actually available. No upper-sheet avoidance was silently assumed.

E. **Relative linear coordinates**: prove relativeCoordinateMatchingTarget by an actual three-side relative normal-frame extension. Free global normal-bundle triviality does not alone prove this prescribed matching.

F. **Relative Euler excision**: construct the actual transition; use existing +/- isolated-zero and whole-patch/rectangle index; prove the three-side old/new boundary gluing with the true source-orientation sign. This is the root's genuine remaining Euler proof, not a loop reparametrization wrapper. DS211 is a bounded independent source-reversal leaf only; it is NOT this whole excision argument.

Only after B-C-E-F are closed may the corresponding unchanged original prescribed whole-boundary integer be reported as changing by +/-1. Zero framing, repeated correction, corrected Casson attaching maps, Whitney moves, DET and Freedman/Poincare remain outside this packet.

## Source correspondence and accepted evidence

Bounded named reads: corrected-mark diagnosis5d136c5d; wholePatchAllTauTarget668426a; positiveBoundaryTwistTarget8024c1; actual WholeBoundaryIntegerData and original frontier parameter; literal actualFrontierLift; actual normal-only IntervalBridgeRibbon and retained open identities; current native-room/fitting/lower-section target signatures. `SOURCE_PINS.json` identifies selected bytes, and marks live-target reference status. No projectwide absence audit, foreign edit, dependency rebuild, model dispatch, or global progress adjustment occurred.

Classical correspondence: Freedman1982 printedp437 prescribed theta/relative obstruction; Schneiderman Introduction to Whitney Towers section2.2 boundary twisting. The explicit patch and this proposed assembly are project implementations. The final source type and official receipt are frozen in TARGET_FREEZE.json; old failed/superseded attempts remain under build/.
