# DS-210 — Rectangle Gauge

Status: `AUTHOR_COMPILED_EXACT_STD3_SAFETY`.  The frozen target and the frozen
expanded consumer are proved from the unchanged DS209 definitions, `finalize.py`
PASSes, and the manifest has 30 files (limit 64).  This is **not** a proof of the
full rectangle radial excision and is not a claim about the original Poincaré
conjecture.

## Frozen inputs

- Frozen target: `RectangleGaugeTarget.lean`, sha256
  `a11ebb309a8eae9e958a501a8b7228f6b2fa7c89aa6baf959294ed0786706370`.
- Frozen target receipt: `build/RectangleGaugeTarget-001.json`, sha256
  `beb86e75b99a7f9624ab1fccaed80bf9764c9a826deda5fa99e26d77da8d3d6c`;
  official Lean 4.35 exit code 0, peak RSS 4090626048 bytes.
- Frozen environment: `environment.json`, sha256
  `7a6c01a791f995a07ea720270a55b10c254d7600512f65fdd80e7f1085e3d00c`.
- The frozen consumer `RectangleGaugeConsumers.lean`, the frozen audit
  `AuditRectangleGauge.lean`, the frozen wrapper `build.py`/`finalize.py`, the
  target/freeze/pins/preparation files and the tracked `.gitignore` were not
  edited.
- All named DS209 supplier bytes in `SUPPLIER_PINS.json` re-hash to their pinned
  values: `RectangleRadialTarget.lean` and its source snapshot
  `3319c8602ae744ab4f7b8e63fac83868291c9c7ec000dd45eff0792e992548a3`, its
  receipt `13a0e0f1…`, its log `61f119c1…`, and its object
  `d6808afa1637450a95d7340d998a1b6cd022eebad01f6006d87bd00e6703eacb`.
  The DS209 definitions were imported, not copied or shadowed.

## What was proved

`RectangleGaugeCore.lean` imports `RectangleGaugeTarget` and constructs

```lean
theorem rectangleGaugeTarget_holds : rectangleGaugeTarget
```

for the literal frozen three-clause proposition:

1. **Strict positivity of the gauge.**  For `z : Circle` write
   `x = (z : ℂ).re`, `y = (z : ℂ).im`, and note `0 < τ` and `0 < 1 - τ`.
   If `gauge τ z ≤ 0`, the two nested `max` bounds give
   `x/(1−τ) ≤ 0`, `−x/τ ≤ 0`, `(4/7)y ≤ 0`, `−4y ≤ 0`.
   `div_le_iff₀` with the positive denominators gives `x ≤ 0` and `−x ≤ 0`,
   hence `x = 0`; the numerical bounds give `y ≤ 0` and `y ≥ 0`, hence `y = 0`.
   `Complex.ext` then gives `(z : ℂ) = 0`, contradicting `Circle.coe_ne_zero z`.
   Axis directions need no separate case.
2. **Continuity of the reciprocal gauge.**  `Complex.continuous_re` and
   `Complex.continuous_im` composed with `continuous_subtype_val` give the real
   and imaginary coordinate functions.  Division by the fixed positive numbers
   `τ`, `1−τ` and multiplication by the constants `4/7`, `−4` are continuous;
   the two nested maxima are continuous by `Continuous.max`, and the reciprocal
   is continuous by `Continuous.inv₀` using the everywhere-positive gauge just
   proved.  No total-map smoothing or manifold theorem is used.
3. **The radial rectangle membership equivalence.**  The complex point is
   expanded once to `Re = τ + s·x`, `Im = 1/4 + s·y`; membership in
   `[0,1] × [0,2]` is exactly the four scalar inequalities.  For `s = 0` both
   sides are true, using only `0 < τ < 1` and the explicit center.  For `s > 0`,
   `s * gauge ≤ 1` is rewritten as `gauge ≤ 1/s` with `le_div_iff₀`, the two
   nested maxima are expanded with `max_le_iff`, and the positive denominators
   `τ` and `1−τ` are cleared with `div_le_iff₀`/`le_div_iff₀`.  The forward
   direction yields `−s·x ≤ τ`, `s·x ≤ 1−τ`, `−s·y ≤ 1/4`, `s·y ≤ 7/4`; the
   reverse direction recovers each of the four ratios `≤ 1/s` and hence
   `s * gauge ≤ 1`.  The constants are the top distance `2 − 1/4 = 7/4` and the
   bottom distance `1/4`; `4/7` and `−4` are therefore essential.

Only elementary real arithmetic and the APIs already checked by the frozen
target log are used.  There is no `sorry`, `admit`, `sorryAx`, new axiom,
`unsafe`, `partial`, `implementedBy`, or added assumption.

### Literal third-clause note

In the frozen telescope the third clause elaborates as
`∀ z s, ((0 ≤ s → center τ + s·z ∈ rectangle) ↔ s * gauge τ z ≤ 1)` — the
`→` binds inside the left side of the `↔`.  This is the literal frozen type
checked by the frozen gate, and the proof above establishes it.  Because the
first clause gives `0 < gauge τ z`, for `s < 0` the right side is true and the
left side is vacuous, so the literal frozen clause is equivalent (in the
presence of the frozen positivity clause) to the intended
`0 ≤ s → (membership ↔ s * gauge ≤ 1)`.  The proof treats `s < 0` by vacuity
plus positivity, `s = 0` explicitly, and `s > 0` by the max/division argument.
The frozen consumer `rectangleGaugeTarget_expanded` has the same literal shape
and type-checks against the main theorem.

## Exact compile and audit outputs

Commands run in order, with the frozen wrapper:

| module | receipt | exit | raw exit | watchdog | peak RSS (bytes) | warnings |
|---|---|---:|---:|---|---:|---:|
| `RectangleGaugeCore` | `build/RectangleGaugeCore-001.json` | 0 | 0 | none | 4129570816 | 0 |
| `RectangleGaugeConsumers` | `build/RectangleGaugeConsumers-001.json` | 0 | 0 | none | 4086841344 | 0 |
| `AuditRectangleGauge` | `build/AuditRectangleGauge-001.json` | 0 | 0 | none | 4409491456 | 0 |

Compiled source/object hashes:

- `RectangleGaugeCore.lean`:
  `1f3b0127bbae8c3a7a52f861b249fc690f8763aedd47727f8295f4074869078e`;
  `objects/RectangleGaugeCore.olean`:
  `bc9cc30d3354871de249a076c48e50351708c378c689b059ef6d212739745016`;
  receipt sha256 `742d5efbd0eafdf7659bc345b548ac3da910078c66e0a356cfb0abcbbfef51e2`.
- `RectangleGaugeConsumers.lean`:
  `95eff9714101e769e1355ddc3a7c438ed0d00369a9e5171ab662bc3c8a0ef74d`;
  `objects/RectangleGaugeConsumers.olean`:
  `e289e4531ff7fbacad22452ece5d9af7550b2bcfa709e5c4f55f2c928bab4b04`;
  receipt sha256 `a71e5ead70e906ad40a5d9ad125d3590963462b069fc94def3711e68495a89ca`.
- `AuditRectangleGauge.lean`:
  `e348d54ab1d2b54dad66c6a23f087a9730ab095874a77ff782e70cd8fe2274e9`;
  `objects/AuditRectangleGauge.olean`:
  `12b9af1542444dd20d75c1242a476191da8312ac5d8839f27fbcaa80c04a856d`;
  receipt sha256 `4ec336986fa154860d5159dd973541d03c257befe2be674df17745f06b4d9b12`.

Audit log `build/AuditRectangleGauge-001.log` reports:

```
MODULE	RectangleGaugeTarget	1
MODULE	RectangleGaugeCore	4
MODULE	RectangleGaugeConsumers	1
COUNT	6
EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS
UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS
AUDIT_ZERO_DECLARATIONS
```

The six owned declarations are `rectangleGaugeTarget`, the main
`rectangleGaugeTarget_holds`, the frozen expanded
`rectangleGaugeTarget_expanded`, and the three generated definitional
equation lemmas for `rectangle`, `center` and `gauge` that the Core proof
forces into the Core module.  Every one of them depends only on
`[propext, Classical.choice, Quot.sound]`; none is an axiom, unsafe, partial or
`implementedBy`.  Both the main and literal expanded theorem types are
definitionally equal to the unchanged frozen target, and the audit adds zero
declarations.

## Manifest, limits and residuals

- `finalize.py` PASS: 30 manifest files, limit 64.  No failed compile attempt
  was produced or deleted; all four accepted receipts are current and
  successful.  Compiled objects are local-only and excluded by `finalize.py`.
- Exactly the four expected Lean sources exist in scope:
  `RectangleGaugeTarget.lean`, `RectangleGaugeCore.lean`,
  `RectangleGaugeConsumers.lean`, `AuditRectangleGauge.lean`.  There is no
  scratch Lean file.
- This task proves only the three displayed scalar gauge clauses.  It does not
  prove the DS209 frontier homeomorphism, the boundary-circle homeomorphism,
  the positive radial homotopy, winding equality, the C1 whole-patch quotient,
  native insertion, a global Whitney integer correction, Casson standardness,
  DET or the original Poincaré conjecture.
- `formal_original_poincare_complete = false`; human semantic review is
  `NOT_REVIEWED`.  The host commits the exact `READY_FOR_COMMIT.json` manifest
  after this handoff.
