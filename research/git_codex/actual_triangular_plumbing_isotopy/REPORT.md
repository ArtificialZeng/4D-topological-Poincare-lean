# Actual signed triangular plumbing isotopy

Reported dispatch `87f0005f22d7ef839d2b3e7d29765c4692a96edd`; exact task snapshot,
start time and bounded deadline are in `environment/task.json`. Writes are
confined to this new scope. All 109 entries of the sealed adapted-move predecessor
were rehashed and remain unchanged. No Git/models/subagents/foreign writes/push
were used, and C1's collision/quotient work was untouched.

Both frozen raw contracts are proved for EVERY original C1 `TriangularChange`.
There is no sign flag, GL-connectedness/path/isotopy premise, or positive-only
restriction. `normalDet C` is literally the real determinant of
`C.B.toLinearEquiv.toLinearMap`; `reflection C` is identity for positive
determinant and actual complex conjugation otherwise. Its determinant is proved
nonzero and reflection is self-inverse.

The raw normalization producer constructs `L t : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)` with
forward AND inverse jointly globally real `C∞`. It equals the ORIGINAL
`C.Lambda` at every `t ≤ 0`, is stationary for `t ≥ 1`, fixes `(u,0)` pointwise
for every real time and original `u`, and ends exactly at
`L 1 (u,w) = (u,reflection C w)`. At all times the exact triangular formula is

```text
L t (u,w) = (u + (1 - smoothTransition t) • C.A w, N t w),
```

where `N t` is an actual invertible real normal factor. Its forward and inverse
families are jointly real smooth; before zero it equals original `C.B`, and
after one it equals the actual sign-selected reflection. No reparametrization
of the original source axis occurs.

## Actual determinant, QR and inverse construction

`ActualDeterminant.lean` computes the COMPLETE ordered `(1,I)` real `Fin 2`
determinant:

```text
det B = Re(B 1) * Im(B I) - Re(B I) * Im(B 1).
```

`ActualQR.lean` uses `a = ‖B 1‖ > 0`, the actual constant angle `arg(B 1)`,
`r = exp(arg(B 1) * I)` and `q = B I / r`, with `s = Re q`, `τ = Im q`.
It proves the actual column identities `B 1 = r*a`, `B I = r*q`, unit norm of
`r`, and **`normalDet C = a*τ`**. Thus `τ` is nonzero, with positivity and
negativity equivalent to the corresponding ORIGINAL determinant signs. The
reflection choice is consequently tied to `B`, not an unrelated orientation label.

`NormalPath.lean` uses the existing scalar cutoff `χ = Real.smoothTransition`:

```text
a_t = (1-χ)*a + χ
s_t = (1-χ)*s
τ_t = (1-χ)*τ + χ*ε,   ε = if actual det B > 0 then 1 else -1
r_t = exp(((1-χ)*arg(B 1))*I).
```

It proves `a_t > 0`, `τ_t ≠ 0` using the genuine sign identity, and `r_t ≠ 0`
for ALL real times. `NormalPlaneEquiv.lean` constructs the actual normal map

```text
w ↦ r_t * ((a_t*Re w+s_t*Im w) + (τ_t*Im w)*I)
```

and its explicit two-sided inverse, writing `z' = z/r_t`:

```text
y = Im(z')/τ_t,    x = (Re(z')-s_t*y)/a_t,    inverse(z) = x+y*I.
```

The real linearity, BOTH inverse identities and joint real smoothness are
proved. The original angle is constant for a fixed original `C`; no false
global smoothness claim about the argument function as `C` varies is made.
`TriangularPath.lean` adds the decaying ORIGINAL shear and its explicit inverse,
then proves the full frozen normalization target.

## Exact actual plumbing consumer

`SignedPlumbingTransition.lean` internally obtains both actual paths for original
`left` and `right` and defines

```text
T_t = right_t.symm ∘ swap ∘ left_t.
```

It proves forward and inverse joint real smoothness, exact equality to ORIGINAL
`plumbingTransition left right` for all `t ≤ 0`, terminal stationarity, and the
literal signed endpoint

```text
T_1 (u,w) = (reflection left w, reflection right u).
```

The use of `reflection right`, rather than an unchecked inverse/sign convention,
is justified by the proved self-inverse property.
`ActualGPairConsumer.lean` literally specializes ALL of these path properties
and transition equations to `(G.jets.left i).change` and
`(G.jets.right i).change` for the SAME actual `P`, `CompatiblePlumbingData G`
and representative `i`. It does not choose unrelated triangular changes or
alter any H, jet, chart, representative, collision or quotient data.

Public namespace: `Poincare4D.ActualTriangularPlumbingIsotopy`.

| Import | Entry point |
| --- | --- |
| `TriangularNormalizationConsumers` | `triangularNormalizationFinal` |
| `SignedPlumbingConsumers` | `signedPlumbingTransitionFinal` |
| `ActualGPairConsumer` | `rawActualGPairSignedTransitionConsumer` |

The two `Raw*Consumer.lean` files literally repeat their frozen raw Targets.
The actual-G consumer fully expands the same properties; its substitution of
the two original G jet changes was text-checked against the frozen generic type.

## Compiled evidence

| Checkpoint | All-owned declarations | Receipt |
| --- | ---: | --- |
| Actual Fin 2 determinant and QR sign identity | 28 | `CP1_ACTUAL_FIN2_DETERMINANT_AND_QR.json` |
| Actual signed normal path and smooth inverse | 69 | `CP2_ACTUAL_SIGNED_NORMAL_PATH.json` |
| Full raw triangular normalization | 89 | `CP3_FULL_RAW_TRIANGULAR_NORMALIZATION.json` |
| Full raw transition and SAME actual G-pair | 93 | `CP4_FULL_RAW_AND_ACTUAL_G_SIGNED_TRANSITION.json` |

The final gate covers all 12 owned proof modules, including private/generated
declarations, and all four declaration-free gate modules. Each owned
declaration's transitive axioms are contained in
`{propext, Classical.choice, Quot.sound}`; owned axioms, unsafe/partial
declarations and implementation substitutions are rejected. The raw Target
compiled before every Core and remains byte-identical to its original freeze.

Official Lean 4.35.0 Release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` was queried
and its executable hashed. All 23 attempts have exact source snapshots, full
logs, archived environments and source-bound JSON receipts; 16 succeeded and
seven failed. Failures include determinant simplification/reflection rewrites,
a missing ordered-field lemma name, three real/complex smooth-inverse
elaboration attempts, endpoint function extensionality, and one genuine
8-million-heartbeat timeout in the full triangular joint-smoothness proof.
That timeout was resolved by typed intermediate compositions, without increasing
the heartbeat limit. No wall-clock/RSS watchdog kill occurred. The 240-second,
5-GiB and 8-million-heartbeat per-build guards remain in force. All failures and
their exact failing source versions are retained.

Three named C1 source/object/success-receipt suppliers are pinned and snapshotted,
including the actual jet producer API. First resolution was checked and the
supplier bytes reverified. No whole dependency bank was rebuilt or hashed.
`environment/verify.py` checks these pins, every build history, current successful
objects, the Target freeze and Core ordering, both literal raw types, exact
G-pair substitution, all-owned gate coverage and all 109 predecessor entries.
`RECEIPTS.json` indexes all evidence; `MANIFEST.json` hashes every packet file
except itself.

## Honest remaining DAG

The assigned linear signed normalization, full real transition family, and
requested SAME-G consumer are complete. They are GLOBAL LINEAR isotopies of
coordinates; they do **not** supply compact support or an extension through
original outer/port collars.

```text
actual TriangularChange / SAME G jet changes [GIVEN ORIGINAL DATA]
  → actual determinant-selected, source-axis-fixed signed isotopies [PROVED]
  → same actual plumbing transition to canonical signed swap [PROVED]
  → original collar/port-compatible supported realization and marking equations
    [NOT PRODUCED]
  → identification with the finite signed kinky-handle Space and outerMark
    [NOT PRODUCED]
```

C1 owns collision classification and quotient embedding; this packet makes no
claim about either. No finite standard Space/outerMark identification follows
without the missing collar equations. No prescribed Whitney framing-zero theorem,
embedded DET core, geometric cancellation, same-W product or original 4D
topological Poincare theorem completion is supplied.
