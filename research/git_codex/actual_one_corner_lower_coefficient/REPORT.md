# Actual one-corner lower coefficient — proved

The frozen original-geometry target `Poincare4D.ActualOneCornerLowerCoefficient.actualOneCornerLowerCoefficientTarget` is proved by `actualOneCornerLowerCoefficientTarget_holds`. The proof preserves the SAME original `A`, selected sphere lifts `γL, γR`, matching data `E`, whole collar `W`, and canonical native sphere normal from the sealed canonical77 supplier. On the actual physical interval

```
0 < t < 1,    1 - t < E.edges.F.width / 8,
```

the original one-corner prescribed column 1 and the canonical lower class are nonzero in the SAME native quotient by the derivative range of `W.collar.map` at `diam t`. There is a unique nonzero real coefficient relating them. No normal field, desired frame, comparison coefficient, sign, or successful corner comparison is a raw input.

The coefficient is also produced by an explicit determinant ratio, is continuous on this entire physical interval, and has a proved sign relation with the ORIGINAL FORWARD arc. Positivity itself is not asserted.

## Frozen contract and exact geometry

`OneCornerLowerTarget.lean:35` defines the original class at the one-corner point `(1-t,0)`, using exactly the two reversed original curves `σ ↦ A.arcs.leftExtension (1-σ)` and `σ ↦ A.arcs.rightExtension (1-σ)`. The chosen vector is literal `actualNormalVector ... 1` from `E.edges.F.C₁.patch`. The definition explicitly transports its tangent fibre to `W.collar.map (diam t)` and then applies the actual derivative-range quotient. The raw target at line 51 was compiled and frozen before the proof modules; `TARGET_FREEZE.json` records the exact bytes and chronology, which the verifier checks.

The interval comes from the original positive `F.width`, its one-corner width bound, and the actual C₁ patch radius. It is not an independently chosen cutoff. `actual_one_corner_time_window_nonempty` in `OneCornerLowerConsumer.lean:34` proves that the interval is nonempty from the same inherited width positivity. Original arc rank is used only at `t ∈ Icc 0 1`.

The proof establishes the geometric details before the quotient comparison:

- `OneCornerReflectedReadings.lean:27` proves the actual reflected native velocity equals minus the original forward native velocity. Its tangent cast uses the true equality `1-(1-t)=t`. Line 54 proves that the original forward velocity's second normal reading is minus the actual reflected coordinate velocity. This sign is retained in every later formula.
- `OneCornerLowerGeometry.lean:39` proves `C₁.map (1-t,0) = A.arcs.leftExtension t = normalSlice O T a (γL t) = W.collar.map (diam t)` from the actual first-edge formula, inherited lift identity, and whole-collar edge identity. These are literal equalities of native tangent basepoints.
- At line 55, the actual column's first normal coordinate vanishes, so it lies in the SAME original first-sheet tangent plane. Its second normal coordinate is the quarter turn of the actual reflected first-arc coordinate velocity. These are obtained from the generic paired-normal chart readings proved by the lower supplier, applied to the actual one-corner data; no zero-corner coefficient proof is reused as a one-corner proof.
- At line 81, nonzero reflected coordinate velocity follows from the original curve's rank at `t`, the actual reflection derivative, the true paired-normal chart, and the original open curve-source interval.
- At line 99, if the column's quotient class vanished, the vector would belong to the actual disk tangent range and original sheet plane. The already proved whole open-edge intersection theorem, supplied with the actual proved four corner germs, makes this intersection exactly the original forward arc line. Its second normal reading would then be a multiple of minus the reflected coordinate velocity, contradicting the strictly positive determinant of that velocity and its quarter turn. This checks the genuine whole disk range; it does not infer its derivative from equality of edge values alone.
- `OneCornerLowerFinal.lean:26` places both nonzero classes in the actual one-dimensional image of the SAME first sheet in the SAME disk quotient. Its actual dimension-one theorem yields the unique scalar, and nonvanishing of the canonical class forces that scalar to be nonzero. Line 51 closes the frozen target.

The fully expanded raw consumer is `OneCornerLowerConsumer.lean:23`. The A-only consumer at line 47 internally invokes `originalOpenEdgeGeometryTarget_holds` and retains its selected E/W and both original lift identities. No newly selected collar or curve is substituted.

## Explicit determinant and genuine continuity

Write `a(t)` for `oneCornerVelocity E t`, the actual second paired-normal coordinate velocity of the reversed first arc at `1-t`. Write `w(t)` for `canonicalSecondNormalReading E t`, the derivative of the original second tube normal coordinate evaluated on the actual pushed canonical sphere field. These vectors live in the fixed original normal coordinate plane E2. Define `J` to be the original `normalQuarterTurn`.

`OneCornerLowerDeterminant.lean:32` defines the coefficient without a choice or successful-comparison input:

```
c(t) = normalDet (a(t)) (w(t)) / normalDet (a(t)) (J(a(t))).
```

At line 53, every actual quotient comparison coefficient is proved equal to this formula. The proof takes the difference of the two representatives, proves that it lies simultaneously in the actual disk range and first-sheet tangent plane, applies the actual intersection-line identity, and applies the second normal derivative to that line equality. Thus the determinant equation is an actual quotient calculation, not a presumed fibre coordinate identification. The denominator is strictly positive by the actual nonzero velocity and quarter-turn determinant theorem. Line 96 proves this explicit formula is itself nonzero and gives the required quotient comparison.

`OneCornerLowerContinuity.lean:26` proves continuity of `w(t)` through the REAL native total tangent section and `tangentMap (ambientNormal Q S)`. The latter is continuous at each relevant vector because the original one-corner open source places the basepoint in Q, where the actual ambient normal coordinate is smooth. The global identity between the inherited lift and original arc identifies the basepoints. This proof never assumes that arbitrary native tangent coordinates in E4 vary continuously. At line 57, continuity of `a(t)` follows from the actual paired-normal coordinate curve on its true open chart interval and source reflection. Lines 77 and 93 then prove continuity of the determinant ratio at every physical time and on the complete interval.

Finally `actual_one_corner_ratio_forward_sign` at line 101 proves the exact relation

```
0 < c(t)  ↔  normalDet (NS(original forward arc velocity)) (NS(canonical lower vector)) < 0.
```

The minus sign is caused by the actual one-corner source reflection. Rank proves a positive denominator and a nonzero coefficient; it does not select the sign of the numerator.

## Source interpretation and remaining geometric obligation

The local source text `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`, lines 3322–3354, printed p.437, was read. In the Appendix's Whitney framing discussion, the first-sheet contribution is an oriented normal to the boundary curve in that sheet; the second-sheet contribution is an oriented complement of the disk-plus-sheet tangent three-plane. The opposite signs of the paired intersections are what make those prescriptions a section around the boundary. Extension as a nonzero section is a further framing condition.

The actual `TubeArcData` source at `whole_whitney_collar/source/WholeCollarTarget.lean:40` was also checked: it has actual endpoint intersections, transversality, arc endpoints, and sheet membership, but NO opposite-intersection-sign field or globally compatible orientation data. Therefore this proof does not derive a missing sign hypothesis from transversality. The equivalence between the forward determinant above and a consistently oriented global intersection sign remains UNPROVED here. A genuine orientation bridge must specify consistent ambient and sheet orientations, compare the actual canonical sphere orientation and paired-normal coordinate maps with them, and then consume an honest opposite-sign condition at the two original endpoints. The root's separate local intersection coefficient infrastructure is not silently treated as that global bridge.

No zero/one corner coherence, full boundary θ, zero framing obstruction, framed embedded Whitney disk, DET, or full Freedman theorem is claimed. The local source reading is not human semantic certification of the entire original theorem. Independent peer review has not been performed by this proof author.

## Compiler and provenance evidence

Official Lean 4.35.0 compiled all eight accepted own builds with zero warnings: Target001, ReflectedReadings002, Geometry002, Final001, Consumer001, Determinant004, Continuity002, and Audit001. Their full names, source/object/log hashes, snapshots, environment, and build-wrapper bindings are in `VERIFICATION.json`.

The actual audit is **ALL43 / 7 mathematical modules**, including **1 private** and **16 other generated/internal declarations**. It checks every owned declaration with exports disabled, requires the axiom closure to be contained in `{propext, Classical.choice, Quot.sound}`, and rejects new axioms, unsafe, partial, and `implementedBy`. It also compares the full parameterized theorem type to the unchanged frozen raw target. Every module contributes declarations. The expanded raw consumer and original A-only consumer both compile from this proof.

`SUPPLIER_PINS.json` verifies 22 selected accepted supplier builds with source/object/receipt/log binding: lower42, canonical77, RawIntervalCornerFinal004, and ActualPatchNormalFrame009. It also rechecks the lower supplier's 64 selected inherited pins. No inherited source or object bank was rebuilt or rehashed. RawIntervalCornerFinal004's historical log contains two unused-section-variable warnings; these are recorded accurately and do not affect the zero-warning claim for the eight NEW accepted builds. The inherited canonical77 caveat remains: its older CanonicalCellSphere004 ancestor lacked a contemporaneous object hash, although the selected current bytes are pinned; this scope does not retroactively certify that missing historical field.

Six failed Lean attempts, their source snapshots, and logs are retained. A failed administrative verifier attempt is retained in `build/VERIFY-001.*`: it initially imposed the NEW zero-warning requirement on an older supplier, then was corrected to record that supplier's two existing warnings. No mathematics or old supplier was changed for this repair.

All writes are confined to this new scope. The sealed canonical77 and lower42 scopes remain untouched. No Git operation, foreign write, additional model, or dependency rebuild occurred.
