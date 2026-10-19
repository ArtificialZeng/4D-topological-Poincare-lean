# Bounded semantic review: literal common-cut initial comparison

**Decision: PASS for the full raw model comparison stated below.**

Reviewed proof: `23583b59` (full SHA recorded in `verification.json`), handoff
`f1eb72e0`. Previous source checkpoints: `295bbf4e`, `4bedaee8`.
Direct independent gauge producer: `c4e2d93a`. Target family: `14a2801c`.

Reviewer: Codex `/root/boundary_consumer_packet`, distinct from the author
`/root/actual_common_end_cut`. Human semantic confirmation: **false**.
This is a bounded machine semantic review, not a human expert certification
of the complete Freedman theorem or the full downstream HC construction.

## 1. Exact endpoint and hypotheses

`Poincare4D.EndRoundingSameCut.originalCutInitialHomeomorph` has the actual
source

```
lowerCone hk c d.δ ∪ range (fun q : Cell k (n-k) =>
  (modelHandleMap hk d.E d.R (parameters d q).1,
   d.e * ((parameters d q).2 : ℝ) / 2))
```

and target

```
{z : MorseModel n × ℝ | 0 ≤ z.2 ∧
  EndLocalRounding.endFamily hk c d.δ r δ R₀ R₁ 0 z ≤ 0}.
```

The scalar hypotheses are `k≤n`, the original `CutData`, `0<d.R`, `0<r`,
`0<δ<r²`, `R₀<R₁`, `0≤R₀`, and `2*(r²+2*d.δ+δ)≤R₀²`.
The depth parameter `D` may be arbitrary for this homeomorphism; positivity
and depth thresholds are added explicitly only to the deep-fixed theorem.
No desired homeomorphism/equivalence, extension, smoothability, or entire
pair-comparison premise is present.

The cut in the lower inequality and in `endFamily` is the same `d.δ`. The
separate scalar `δ` is the cap smoothing width. `original_parameters_boxCap`
retains `modelHandleMap`, `parameters`, and the original physical time scale:
the resulting rectangular radii are `d.R*d.s` and `d.e*d.s/2`.
`range_original_parameters` proves surjectivity onto that literal rectangle;
it does not replace the original rectangular cap by a half-ellipsoid.

## 2. Actual mathematical construction checked

1. **Lower collar.** `lowerNormalCollar` normalizes the negative component,
   uses the unchanged positive component and nonnegative physical time, and
   records depth `‖neg‖²−2ε−‖pos‖²−2t`. The negative norm is strictly positive
   on the lower set because `ε>0`. The explicit square-root inverse recovers
   the original point; no zero of the negative component is divided by.
2. **Depth extension.** `depthCoordinateHomeomorph` applies the actual
   positive-cone isotopy at `1-smoothTransition(depth/D)`, retaining negative
   direction and depth. It constructs both continuous directions. Depth
   zero gives time one; with `D>0`, depth at least `D` gives the identity.
3. **Filled cap.** `filledCapHomeomorph` uses the complete negative disk and
   full positive cone. Its normalization radius is strictly positive from
   `ε>0`. `capTransport` retains the normalized negative disk and applies the
   same independent cone map to the positive coordinates.
4. **Full attaching face.** `OriginalFace` is the literal cap/lower
   intersection. `capFrom_lower_iff` identifies that intersection with
   normalized negative norm one; `boundary_representation` covers every
   point of it. Thus `original_attaching_comparison` is an equation on the
   entire actual intersection, not merely on sampled points or a selected
   family of rays. `comparisonCell_lower_iff` also excludes unwanted new
   intersections with the lower set.
5. **Quotient realization.** The two actual union realizations provide the
   compact cap, closed lower set, continuous injective cap map, full
   intersection coverage and attaching equality required by
   `adjunctionHomeomorphUnionImage`. The intervening
   `adjunctionHomeoOfLowerEquiv` uses the explicitly constructed lower map.
   Its inverse orientation and the resulting lower/cell formulas in
   `ModelEndPairRelative` agree with the intended maps.
6. **Initial rounder.** `lower_union_halfEllipsoid` identifies the resulting
   union with `sharpCone`. `coneRoundingHomeomorph` has an explicit reciprocal
   radial inverse and scales physical time by the same positive squared
   radial factor. `endFamily_zero_iff` proves the exact entire initial
   sublevel, including the outer cutoff; it does not discard that cutoff
   by assuming every point lies in its inner region.

The gauge's `forward_one_mem_iff` gives exactly rectangle-to-positive-energy
ball at time one. Its formulas, endpoint proofs and `gaugeHomeomorph` were
read; the pre-existing continuity proof and owned audit are reused, not
recompiled or represented as independently reconstructed here.

## 3. Extremes and relative claims

The endpoint is uniformly quantified over `k≤n`; it does not assume
`0<k` or `k<n`. At `k=0`, the negative unit sphere and lower region are both
empty for `ε>0`, while the negative disk remains a point and the full cap
construction survives. At `k=n`, the positive Euclidean factor is zero
dimensional but the nonnegative physical-time factor remains. No artificial
nonempty sphere witness is chosen. The fresh audit instantiates both
`(k,n)=(0,4)` and `(4,4)` using an explicit valid `CutData`.

`modelInitial_end_iff` proves preservation **and reflection** of time zero.
It combines the actual lower/cell formulas and the positive time multipliers;
it does not assert pointwise identity of the entire end. For deep fixedness,
`modelInitial_deep_fixed` explicitly requires `0<D`, `D≤2η`,
`r²+δ≤2η`, and the original inequality `N(y)+t≤c−ε−η`.
The unchanged-point `setCongr` at the final original-range step preserves
these relative assertions. The whole closed lower set is not claimed fixed;
the separately proved `LowerFixedObstruction` explains why that stronger
auxiliary request was invalid.

## 4. Validation and scope of independence

I read all 14 mathematical modules listed by the author's frozen
`verification.json`, the actual `OriginalCutInitialComparison` endpoint,
its REPORT and handoff, and the relevant original CutData/parameters,
`EndModelFamily`, gauge formulas/endpoints and adjunction signatures.
The scoped `git diff 23583b59 -- <scope>/*.lean` was empty at review time.
There was no whole-repository census or dependency rebuild.

Author evidence reused: `build/Audit-004.json/.log`, exit 0, 236 owned
declarations including private/generated names, standard-three-axiom allowlist
and unsafe/partial/implementedBy rejection. Historical Audit-001 is expressly
not used. The other author receipts record 14 zero-warning module builds.

Independent new evidence: `TerminalAudit.lean` was compiled once under the
same official Lean 4.35.0 environment, exit 0, zero warnings. Its explicit
type check unfolds the source and target above, and concrete extreme-index
instances use cut `1` and smoothing width `1/2` to keep them distinct.
Six terminal axiom queries report only `propext`, `Classical.choice`, and
`Quot.sound`. This fresh test imports existing objects; it is not a claim
that I recompiled the 14 source modules or their entire closure.

I did not author the 14 reviewed modules or the raw gauge at `c4e2d93a`.
I did author neighboring native-Icc adapters, finite correction-patch lemmas,
and the **separate** new one-dimensional compact radial collar. Those are
not mathematical dependencies of this endpoint. This related project
participation is disclosed rather than described as total organizational
independence.

## 5. Exact remaining consumer obligations

The raw positive-cone gauge is not compactly supported. The depth cutoff alone
does not localize its positive-coordinate motion, and the composition does
not yet preserve an arbitrary physical upper ceiling. The separate
`coneRound_ceiling_iff` controls only the last rounding stage under its own
bound; it cannot be promoted to a ceiling result for the preceding raw gauge.

Next: supply the bounded positive-cone family, agreeing with the raw endpoint
on the entire source rectangle, retaining the end and identity start, and
becoming identity outside the chosen radial collar. Then reuse the actual
attaching equation and union realization, prove the support fits the original
native chart/physical box, and perform the finite disjoint-box patch. These
are genuine remaining proofs. This review does **not** accept a native actual
`W` whole-upper comparison, a proper product theorem, or the original
four-dimensional Poincaré theorem.
