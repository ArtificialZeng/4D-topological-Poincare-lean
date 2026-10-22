# Actual all-integer signed sheet crossings: exact next producer

Status: **raw targets frozen and elaborated; neither new target proved in this packet.**
Official Lean 4.35.0 `IntegerSignedCrossingTarget-001` exited 0 with zero warnings;
its two target definitions print only `propext`, `Classical.choice`, `Quot.sound`.
The actual C2 predecessor is `75828bf146e30335cbc7e2ab1e931bf0b96ba00a`.
No author source, task queue, progress percentage or architecture was changed.

## Main finding

The existing actual crossing producer is genuinely native, but **unoriented**.
`ActualIntegerPostInsertionLedger.nativeIntegerSheetCrossingTarget_holds`
(`IntegerNativeCrossings.lean:42`) retains the original source
`z = sourceMap τ ε q` and original sphere point
`p = room.sphere.chart (time τ ε q, ε/2)`, with an actual meeting and complementary
native derivative ranges. It has no signed coefficient conclusion.

Its proof uses the sphere derivative **range** (`original_sheet_range`) and the
surjectivity of `inverseSource`'s derivative, thereby discarding both changes of
oriented bases. Its conclusion cannot by itself certify the signed ledger.

The next missing producer can avoid an ambient global orientation entirely:
use the ORIGINAL given tube's ordered E2 normal coordinates as coorientation,
and the original complex disk coordinates `(1,I)` as source orientation.
This is a real geometric incidence coefficient, not the auxiliary model
Jacobian, and not the unrelated quotient-frame orientation sign used by Euler.

## Exact frozen native targets

Import `IntegerSignedCrossingTarget`; namespace
`Poincare4D.ActualIntegerSignedCrossing`.

- `nativeNormalReading O T β z` is literally
  `mfderiv ambientNormal (β z) ∘L mfderiv β z`.
- `nativeCoorientedDet` is `normalDet (reading 1) (reading I)`.
- `nativeCoorientedSign` is its integer sign.
- `actualAddedPair room τ ε q` retains **both original parameters**, not merely
  the ambient image point.
- `nativeSignedIntegerSheetCrossingTarget` quantifies the same `room`, `Ui`,
  `τ ε η`, integer `m`, and `V D Vg`; its only geometric premises are the already
  produced `multiFittingLaws` and `multiInsertionLaws` for those exact witnesses.
  It outputs original unoriented crossings, injectivity of the actual pair map,
  actual tube membership and meeting, original normal coordinate `a`, the full
  native first-jet formula below, the exact determinant, and sign `-sign(m)`.
- `nativeSignedIntegerLedgerTarget` outputs the actual finite added signed sum
  `-card(addedSource m) * sign(m)` and explicitly proves no two new crossings
  have opposite coefficients. It does not ask for an impossible cancellation
  involution or assume the desired sign.

Writing `h = flatTime`, `t = time τ ε q`, `n = E.edges.F.P.normal t`,
`J = normalQuarterTurn`, and `β = multiReplacement ... m`, the frozen equality is

```
nativeNormalReading O T β (sourceMap τ ε q) (d(sourceMap)_q w)
  = ε*(-π*m*h'(q.1)*w.1) • n
    + ε*(π*m*h'(q.1)*w.1/2 + w.2/2) • J n.

nativeCoorientedDet O T β (sourceMap τ ε q)
  = (-π*m*h'(q.1)/(2*edgeScale t)) * normalDet n (J n).
```

These formulas use the actual inserted disk, original ambient tube, original
source orientation and original sphere, at EVERY added point and EVERY integer.
The epsilon factors cancel because the actual source determinant is
`ε²*edgeScale t > 0`, already proved by DS-212. The two remaining factors
`h'(q.1)` and `normalDet n (J n)` are positive; hence the coefficient is `-sign(m)`.

## Why no cancel-pair target

At every added point the model normal matrix is

```
[ -π*m*h'       0   ]
[  π*m*h'/2     1/2 ]
```

with determinant `-π*m*h'/2`. All points for one fixed nonzero m have the same
model sign, and the actual source and normal-frame changes have positive
determinant. Thus the frozen native target predicts **same-sign** added points.
Boundary framing correction has a genuine intersection cost. Choosing m to
kill the framing integer does not make the disk disjoint from the sheet or
supply the DET algebraic hypotheses.

The finite sum target deliberately leaves the point count as `Finset.card`.
The sharper cardinality `|m|` and resulting sum `-m` are plausible separate
counting leaves via strict monotonicity/IVT, but are not needed for this native
sign producer and were not found among the inspected supplied declarations.
The `m=0` family has empty addedSource by the existing `added_source_zero`;
this is the legitimate empty case, not a weakened nonzero-m theorem.

## Small proof DAG for the assigned writer

1. **Existing:** `NativeRoom.formula` is the exact original T coordinate formula;
   `ambientNormal_wholeTube` reads the original normal coordinate. Combine them
   on the genuinely open `room.chart.source` to prove an eventual equality
   `ambientNormal (room.chart x) = a + x₂*n(x₀) + x₃*J(n(x₀))`.
2. **New native leaf:** differentiate that original equality at the added point
   `affine τ ε (multiPatch m q) = [time τ ε q, ε/2, 0, 0]`.
   Terms differentiating n vanish because x₂=x₃=0. `normal_smooth` and
   `normal_ne_zero` are fields of the actual `E.edges.F.P` ribbon.
3. **Existing + composition:** use `multi_plateau_derivative`, its actual
   rectangle plateau, and the exact inverse-source identities. Retain the full
   source derivative rather than replacing it by its range. Insert the already
   proved `integerFrequencyIncidenceTarget_holds` first derivative. This gives
   the native full-jet clause; do not redo the model differentiation.
4. **Existing DS-212 + determinant algebra:**
   `ActualSourceOrientation.actualSourceOrientationTarget_holds` proves the
   original `oldSource` derivative and determinant `ε²*edgeScale t`.
   `planeCoordinates = Complex.equivRealProdCLM` sends 1,I to (1,0),(0,1).
   Relate determinants via that true source coordinate map. Positivity comes
   from `edge_scale_pos`, `E.edges.F.P.normal_ne_zero`, and
   `normal_quarter_turn_det_pos` — no sign premise is allowed.
5. Reuse the actual C2 `nativeIntegerSheetCrossingTarget_holds` and actual
   sourceHomeomorph injectivity. Conclude the exact raw native target, then the
   finite signed sum and absence of opposite-sign new pairs. Expanded raw
   consumer and owned std3/safety gate finish the packet.

## Scope of the result and remaining consumers

| Interface | Current evidence | Status |
| --- | --- | --- |
| All added original source/sphere points and actual tangent complementarity | C2 `75828bf14`, original immutable declarations | PASS (unoriented) |
| Positive determinant of original disk source coordinates | DS-212 `actualSourceOrientationTarget_holds` | PASS |
| Native original tube coorientation coefficient and signed finite added ledger | This exact compiled target only | MISSING; executable next task |
| Automatic opposite-sign pairing of this added family | Same-sign derivative computation conflicts with such a claim | Not a valid target |
| Identification with an independently chosen ambient/sphere orientation convention | Requires the specific positive normal/sphere/ambient orientation comparison | MISSING if that convention is required |
| π₁/group-ring labelled intersection ledger and algebraic dual-sphere/tower operations | Not supplied by these local signs or the arbitrary sign map in SignedFamilyGeometry | OPEN downstream |
| Embedded framed Whitney disk / DET / 2–3 cancellation | Not implied by any item above | OPEN downstream |

`ActualEndpointIntersectionCoefficients` already has native endpoint
orientation-factor identities; `ActualSphereCoorientationIndex` already proves
positive sphere-frame change. Reuse those only if adding the *separate*
ambient-oriented comparison. Do not make such a comparison an unexplained
premise of the cooriented coefficient theorem, and do not equate the Euler
normal-coordinate `orientationSign` with this disk-versus-sheet coefficient.

The actual consumer is the same zero-selected inserted disk's post-insertion
ledger. It records what later Whitney-tower / algebraic-dual-sphere operations
must remove; it does not prematurely declare that their hypotheses hold.
