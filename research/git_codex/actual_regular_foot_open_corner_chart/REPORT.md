# Actual original regular-foot OPEN corner chart

Status: AUTHOR_VERIFIED, frozen mathematics. No independent semantic acceptance, whole-library audit or original-theorem completion claimed. Only this exclusive scope was written; no Git/index/Engine or other-source edit, no unchanged dependency rebuild, no extra model/worker launch or full-library hash.

## Exact actual producer

```lean
Poincare4D.ActualRegularFootOpenCornerChart.exists_original_regular_foot_open_corner_chart
  (R : OriginalRealization U) (n : ℕ) (p : P)
  (hp : R.bottom_function p = R.inputs.level n) :
  Nonempty (OriginalFootOpenCornerData R n p)
```

Only SAME original R,n,p,hp and the original ambient topology/manifold assumptions occur as final inputs. The record internally produces a genuine

```lean
OpenPartialHomeomorph (CappedCylinder (U:Set P))
  ((ℝ × EuclideanSpace ℝ (Fin 3)) × Set.Ici (0:ℝ))
```

whose **open source contains original `bottom U p`**, with actual open target, continuous forward/inverse maps and both partial inverse laws. This is an actual open halfspace coordinate producer; a compact closed embedding is not substituted for an open chart. No chart, MorseChart, tube, desired map/inverse, local-flatness or neighborhood certificate is a final input. The original regular product coordinates are consumed from frozen ed9's already-compiled `exists_original_regular_foot_coordinates`; no IFT is re-proved or reference object rebuilt.

## Exact source, target, readout and inverse

Write a=R.inputs.level n, χ=the internally produced base chart, and τ(w)=the literal original native time `(w.val.2:ℝ)`. The produced chart C has these proved laws:

```lean
w∈C.source ↔ w∈R.data.bottom_neighborhood ∧
  w.val.1∈χ.source ∧ τ(w)<1/2

q∈C.target ↔ (a+q.1.1-(q.2:ℝ),q.1.2)∈χ.target ∧
  (q.2:ℝ)<1/2 ∧ C.symm q∈R.data.bottom_neighborhood
```

On the **entire actual source**,

```lean
C w = ((R.function w-a,(χ w.val.1).2), ⟨τ(w),native_nonneg⟩)
```

The first scalar is the SAME original function height deviation, and the last coordinate is the SAME actual native time. The record additionally proves `w∈range(bottom U) ↔ ((C w).2:ℝ)=0`; the original foot maps to `((0,(χ p).2),0)`.

The total inverse extension is literally

```lean
C.symm q = bottomHalfspaceInverse U
  (χ.symm (a+q.1.1-(q.2:ℝ),q.1.2),q.2)
```

where `bottomHalfspaceInverse` uses native time `min (q.2:ℝ) (1/2)` to have a continuous total extension into the SAME W. On every actual target point the clamp is inactive: `inverse_normal` proves `(C.symm q).nativeTime=(q.2:ℝ)`, and target membership explicitly gives `(q.2:ℝ)<1/2`. The inverse base is the original χ.symm at `(a+σ-τ,z)`. Actual partial inverse laws come from the OpenPartialHomeomorph itself, rather than being desired premises.

## Why the open-chart proof is genuine

`NativeBottomHalfspaceChart` first constructs an actual native open partial homeomorphism between W and `P × Ici 0`, both source and target being native time `<1/2`. Its inverse clamps only outside its target and always belongs to literal W because its time is ≤1/2<1. It is continuous globally. The native boundary iff follows by actual subtype coordinates.

`regularFootOpenChart` then composes this genuine native chart with `χ × identity`, the whole-halfspace affine homeomorphism `((h,z),τ) ↦ ((h-a+τ,z),τ)`, and finally uses actual `restrOpen` on the original open bottom germ. Thus source **and target openness** are produced by existing open-partial-homeomorphism constructions, including inverse-neighborhood control. The actual original bottom normal form `g=f₀+τ` proves the readout on the real source. No implicit boundaryless-W assumption is used; boundaryless IFT was applied only on original P by the existing producer.

## SAME closed halfcorner compatibility, not a replacement object

The scope also proves, for **any SAME ed9-produced** `D : OriginalFootHalfcornerData R n p`:

```lean
halfcorner_map_mem_open_chart D q :
  D.map q ∈ (regularFootOpenChart R n D.chart).source

halfcorner_open_chart_readout D q :
  regularFootOpenChart R n D.chart (D.map q) =
    halfcornerCoordinatePoint D q
```

Here `halfcornerCoordinatePoint D ((η,z),t)` is exactly `((η,z), D.thickness*t/2)`. The original D.chart, D.radius, D.thickness and D.map are retained without rescaling, changing sphere/arc choices, or choosing another closed box. Native germ inclusion and base-source membership are consumed from D; `D.thickness<1` gives the strict native time bound `<1/2`. The original height law and chart right inverse give the full coordinate diagram on the **whole** closed box.

The second R-alone terminal

```lean
exists_original_open_chart_compatible_with_halfcorner R n p hp
```

internally calls frozen ed9's complete closed-halfcorner producer **once**, returns that D and the actual C=`regularFootOpenChart R n D.chart`, and proves original-foot source membership, whole D.map source containment and the exact coordinate diagram. This is a real shared-object compatibility consumer, not an assumption that a desired open chart straightens the old map.

## Actual official kernel and all-owned audit

Pinned executable: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`; existing official tool record `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. Commands, source-stable hashes, UTC times and exact stdout/stderr/object bindings are in the raw receipts:

- `build/NativeBottomHalfspaceChart-002.json`: exit0; UTC `2026-10-20T13:50:40.920665+00:00` to `2026-10-20T13:50:53.136508+00:00`; source SHA256 `89bd68f83f8568bcb510d1ccb099203c1a6f24374d43385fd50b70caa1b82091`; log SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
- `build/ActualRegularFootOpenCornerChart-004.json`: exit0; UTC `2026-10-20T13:55:45.493645+00:00` to `2026-10-20T13:55:52.931315+00:00`; source SHA256 `83746beffa6187fcce886d07a55787e78b380fbf0a595ba28bc1a48e806259aa`; log SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
- `build/Audit-001.json`: exit0; UTC `2026-10-20T13:56:23.959996+00:00` to `2026-10-20T13:56:34.951136+00:00`; source SHA256 `dabf5f0dfb5c1eaa8407c2463216491ba75064e25a5249cbd0b4c4fc120dffab`; log SHA256 `09b0beeedf2750d5e6e5d23114d62fccff10df5a2da7b37aa8edf00b5fe4e7d9`.

Both final mathematical logs are **empty**. First ALL-owned Audit001 discovers all **67** owned declarations: NativeBottomHalfspaceChart 23, ActualRegularFootOpenCornerChart 44. Private/generated definitions, partial-homeomorphism proof fields, the returned record and all generated record machinery are included. All transitive axioms are subsets of only `propext`, `Classical.choice`, `Quot.sound`. The audit rejects owned axioms and unsafe/partial/implementedBy declarations.

All three successful final source/environment/log/object bindings were checked against the current files. Historical failed native inverse elaboration and record normal-zero constructor elaboration attempts remain accurately preserved. Actual main003 was a successful earlier chart checkpoint; main004 adds the final SAME-box compatibility and is the primary final-source receipt. None of the historical source hashes is falsely represented as current final-source verification. There was no auxiliary Probe or repeated unchanged build.

## Residual scope

This produces actual topological halfspace corner coordinates and a genuine coordinate diagram for the old whole closed box. It does **not** add a canonical C∞ partial diffeomorphism/manifold-with-corners structure on the complete closed-box subtype, or formally assert a separately defined global locally-flat embedding predicate without its required interface. Those smooth/canonical structure refinements remain explicit.

No retained-set/frontier preimage theorem is re-proved or assumed: DS125 owns that disjoint consumer. No connecting embedded arc, global 4D arc tube, two-foot global gluing, full relative index1 (5,4) handle exchange, same-stage π₀ injection, Whitney/DET/cancellation/product or complete Poincare result is claimed.

The next real geometry is global tube/foot-collar compatibility along a connecting arc and the genuine relative-pair carrier/attachment construction. The actual open foot chart and SAME-box diagram are now available rather than assumed.
