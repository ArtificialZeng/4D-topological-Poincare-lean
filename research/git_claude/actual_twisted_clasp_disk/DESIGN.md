# Design note: the twisted-longitude clasp disk (read-only; no proof)

## Two natural designs that FAIL

1. **Cone from the axis.** This generalizes the original capsule
   `Δ(s,t) = (s, t · WI s)` (`WhiteheadSpanningDisk.lean`): segments from the axis point `(s, 0)` to each twisted
   strand at the same target angle, with polar cones at the hooks.
   - Its double locus is the axis arc `{(r, 0)}` over the overlap `r ∈ [θB, θA]`.
   - For the ORIGINAL core, the hook tips lie on the axis (`tubeChart (cA, 0)` has `w = 0`), so the clasp arc ends on
     the boundary.
   - For the TWISTED longitude, the hook tips are displaced off the axis: they sit at `t = ±4·wtr·sin(2c)`
     (receipt 40, `twistedLongitude_eq_spanMap_iff`).
   - So this double arc ends at the hook-cone apexes, inside both sheets. That is a non-transverse singularity, not
     a clasp. Rejected.
2. **Original disk ∪ annulus.** This takes the original disk `Δ_c` (bounded by the core) together with the annulus
   `{tubeChart (u, r·u²)}` from the core to the longitude. The annulus leaves the core in the rotating direction
   `e^{2iu}`, and it is tangent to `Δ_c`'s collar where that direction meets `Δ_c`'s inward normal (twice each way).
   This gives non-clasp singularities. Rejected.

## Recommended construction

The recommended construction is a parallel pushoff of `Δ_c` along a normal field extending the twisted direction.

Receipts 39/40 show that the twisted longitude meets `Δ_c` in four points with signs `+1, +1, −1, −1`, so the count
is 0. Equivalently, the twisted pushoff direction along `c = ∂Δ_c` has relative winding 0 against `Δ_c`'s normal
framing. So it extends to a NONVANISHING field `ν` transverse to `Δ_c` over the whole capsule.

Then `Δ_L = Δ_c + wtr·ν`, reparametrized so that its boundary is literally `tubeChart (u, u²)`, is a parallel copy of
a one-clasp disk:
- it has exactly one clasp (the shifted original clasp);
- it is injective elsewhere for the small offset `wtr = 1/256`;
- its boundary is the twisted longitude.

## Planned leaves

**T1.** An explicit transverse field `ν` on the capsule interior. The original capsule is a ribbon of segments
`[−WI s, WI s]` at each target angle. The candidate is the in-plane normal `i · WI s / |WI s|`, with the sign chosen
consistently, together with the clasp-window planes `Re w = 0` and `Im w = 0` (`claspSheetLow/Up`).

**T2.** A collar interpolation from `ν` to the twisted frame direction `frameMap (A θ) cj (e^{2iu})` near `c`, using
the count-0 winding. This is the genuinely new geometry. The exact rotation function must be given explicitly.

**T3.** The exact collision law (`IsClaspDisk.clasp`) for `Δ_L`, from the original `spanMap_eq_iff` and a small
offset.

**T4.** The mirror/gauge transport. Conjugation and angle reversal give the signed version, with the domain
conjugated to keep the boundary pointwise.

**T5.** Local flatness: the sheets are planes in a clasp window, as in `claspSheetLow/Up`. This is a separate leaf.

Codex root: please flag if you prefer a different construction before T1 is frozen.

## Design v2 (preferred, 2026-11-07; supersedes the T1/T2 plan above)

**Key exact fact (polar hook chart, `TubeCharts.PolarData.toFun'`).** At hook A,
`toFun'(u, ζ) = (θA + ε·d(ζ)·cos κt, d(ζ)·sin κt·eV + wtr·Im ζ·nV)`, with `d(ζ) = 1/4 + wtr·Re ζ > 0` and
`t = u − cA`.
- The clasp's other sheet `claspSheetLow` lies in the plane `Re w = 0`.
- In this chart, `Re w = 0` holds iff `sin κt = 0`, iff `u = cA`.
- So the other sheet meets the tube around hook A EXACTLY in the meridian slice `{(cA, ζ)}`. These points have angles
  `θA + ε·d(ζ)`, which lie in the sheet's angle range, and `|w| ≤ 2·wtr ≪ 1/4`.
- The same holds at hook B, with `Im w = 0` and the slice `u = cB`.

**Receipt 40 explained.** The twisted longitude meets the original disk `Δ_c` at four points:
- two hook-tip piercings, where it crosses the slices `u = cA` and `u = cB`. These are the CLASP ENDPOINTS;
- two cap crossings, at `σ = 3π/2` and `5π/2`, where `u² = −1` points into `Δ_c`. These lie in `Δ_c`'s OWN collar
  strip.

**Construction.** `Δ_L = (region I) ∪ (collar annulus A)`, glued along a curve `c₂`.
- **Region I.** The capsule minus its collar strip, the domain points whose image has tube radius `|ζ| < 2` along the
  inward ray. This keeps the meridian slices at `cA` and `cB`. Its boundary is `c₂(u) = tubeChart (u, 2·d(u))`,
  where `d(u)` is `Δ_c`'s inward unit direction in the tube chart.
- **Annulus A.** `A = {tubeChart (u, (2 − τ)·e^{iφ(u,τ)}·d(u)) | τ ∈ [0,1]}`, where `φ(u, ·)` rotates `d(u)` to
  `u²`. The count-0 winding of receipts 39/40 is exactly what makes `φ` continuous in `u`. `A` lies in the shell
  `1 ≤ |ζ| ≤ 2` and is embedded, since the radius strictly decreases in `τ`.
- **The collar strip is removed.** So the two cap crossings disappear.
- **`A` against region I.** `A` meets region I exactly along `c₂` and in two arcs `A ∩ {u = cA}`, `A ∩ {u = cB}`.
  Each arc runs from the cut end of the original clasp on `c₂` to a piercing point on `L`. Together with the
  original clasp arcs restricted to region I, this gives exactly one clasp ending on `L`.

**Leaves.**
1. **C1.** Exhaustive location of `Δ_c ∩ (closed radius-2 tube)`: the collar strip and the two meridian slices. This
   is the analogue of receipt 40's `twistedLongitude_eq_spanMap_iff`, extended to the whole shell.
2. **C2.** The explicit rotation `φ` from the count-0 winding, and the embedded annulus `A`.
3. **C3.** The parametrization of region I (a shrunken capsule) by a disk, with boundary `c₂` matched to `u`.
4. **C4.** The glued disk and the exact collision law, which gives `twistedClaspDiskTarget`.
5. **C5.** Mirror/gauge transport, which gives `signedClaspDiskTarget`.
6. **C6.** Local flatness.
