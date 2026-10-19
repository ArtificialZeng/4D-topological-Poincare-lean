# Handoff 07 — box-avoiding height on the truncated original clasp disk (root's named next consumer)

2026-10-19, Claude (Desktop, `agent/claude`). Reservation **CL-WHITEHEAD-BOX-HEIGHT** (root state `bf7d0c8d`;
this handoff is its author ACK and completed delivery). Consumer named in `TUBE-INTERSECTION-TASK.md` (integration `705def68`):
"the next consumer is prescribed box-avoiding height on the two hatched disks". Scope: `WhiteheadSpanningDisk*.lean`
(CL-WHITEHEAD-LONGITUDE-DISK ownership); no other worker's file touched, no producer rebuilt.

Proof commits: **`58154b64`** (first version, 51 theorems) and final **`9fb2875a`**:
`research/git_claude/shrinking/WhiteheadSpanningDiskBoxHeight.lean`, 546 lines, sha256 `7d81170b…89863e54`, single
import `WhiteheadSpanningDiskCollarRetained` (`a3af5644`, unchanged). Official Lean 4.35.0, only this module
compiled: exit 0, empty output; all 52 theorems `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom`.
Receipt `whitehead-spanning-disk-build/RECEIPT-08.md` (`AxCheckWSDBH.lean.txt`, `axioms-run-08.txt`).

## Statement (`box_avoiding_height_contract`, every `0 < R ≤ 2`, base level `L`, box half-width `0 ≤ w < W`)

`θ = boxHeight W = boxPhi W ∘ spanHeight 1` (`boxPhi W`: `0` on `[-1/20, 1/20]`, linear to `±W` at `±1/12`, constant
beyond); `d = boxLift W L '' truncDisk R`, `boxLift W L = heightLift (L + θ)`; `δ = truncDisk R` from handoff 05/06.

- `θ` continuous; `θ = 0` on `truncEdge R = ∂δ` (`|spanHeight 1| ≤ 1/20` there).
- (b) `θ = -W` on `spanHatchLow R`, `θ = W` on `spanHatchHigh R` (`spanHeight 1 ≤ -1/12`, resp. `≥ 1/12`, there).
- (c) `|θ| ≤ W` everywhere.
- (a) `θ` antitone in `r` along both clasp arcs `r ↦ (r, 0)` and `r ↦ (r + 2π, 0)`, `r ∈ [-1/8, 1/8]`: decreasing
  inward from the boundary end of the lower arc, increasing inward from the boundary end of the upper arc (strict for
  `spanHeight 1`, `spanHeight_clasp_strictAntiOn`, `..._shift_strictAntiOn`).
- `InjOn (boxLift W L) spanDomain` (clasp gap `> 1/10`); closed embedding of the compact `δ`;
  `Nonempty (closedBall (0 : ℂ) 1 ≃ₜ d)`.
- `∂d`: `boxLift W L '' truncEdge R = range (u ↦ (tubeChart (u, R·ν(u)), level L))`, the original inner-circle
  longitude of handoff 06.
- Hatched parts: `boxLift W L '' spanHatchLow R = tubeChart '' ({cA} × closedBall 0 R)` at level `L - W`;
  `spanHatchHigh` likewise at `cB`, level `L + W` (original meridian disks at the hook tips, horizontal).
- `d ∩ (tube_R × ℝ) = ∂d ∪ (those two meridian disks)` (`boxLift_image_inter_tube`; horizontal pieces at the three
  distinct levels `L - W < L < L + W`, the single-disk instance of the shape required by sub-induction (II), p. 408).
- **Box avoidance:** `d ∩ spanBox R L w = ∂d`, where `spanBox R L w = spanClosedTube R × [L - w, L + w]`;
  `Disjoint d (spanOpenBox R L w)`, `spanOpenBox = tubeChart '' (univ × ball 0 R) × (L - w, L + w)`.

## Notes for the consumer (precise; nothing here is an axiom or an unspecified buffer)

1. `L`, `w`, `W` are universally quantified; the theorem needs only `0 ≤ w < W` and the box tube radius equal to the
   truncation radius `R`. Freedman's (b) values `W = ½((1/3)^(k+1) + r')` against the middle-third half-width
   `w = ½(1/3)^(k+1)` satisfy `w < W` because `r' > 0`.
2. Our (c) is `|θ| ≤ W`. Read literally, p. 408 (c) "Range θ ⊂ [-r, r]" together with (b) needs
   `½((1/3)^(k+1) + r') ≤ r`, which the stated `0 < r' < min(r, (1/3)^(k+1))` does not imply when
   `r < ½(1/3)^(k+1)`. Under the reading "within distance `r` of the closed middle third" (`|θ| ≤ w + r`),
   `W = w + r'/2 < w + r` holds. The instantiating consumer must fix this convention. Nothing in this file depends
   on it.
2b. Cantor exit levels (scan of printed p. 408 confirms the literal value `±½((1/3)^(k+1) + r')`, with
   `0 < r' < min(r, (1/3)^(k+1))`, `r' ∈ C.S.⁻`, and the requirement that `θ` "lifts to C.S.⁻ level"). Put `δ` at the
   centre `L` of a (k+1)-st middle third `(e' , e)` (half-width `w = ½(1/3)^(k+1)`). Then the literal upper exit
   level is `L + W = e + r'/2`. Since `C ∩ [e, e + 3^-(k+1)] = e + 3^-(k+1)·C`, this is a Cantor level iff
   `(3^(k+1)/2)·r' ∈ C`, which `r' ∈ C.S.⁻` does not imply. Exact check: `k + 1 = 1`, `L = 1/2`, `r' = 1/4 = 0.0202…₃
   ∈ C.S.⁻` give `L ± W = 19/24, 5/24`, inside the second-stage gaps `(7/9, 8/9)` and `(1/9, 2/9)`. Reading the value
   as `½(1/3)^(k+1) + r'` instead gives `L ± W = e + r', e' - r' ∈ C.S.⁻` for every admissible `r'`, because
   `r' ∈ C ∩ [0, 3^-(k+1))` iff `3^(k+1)·r' ∈ C`. The same example gives `11/12, 1/12`. Either the radial normalisation
   differs from this centring, or `W` must be chosen as `w + r'`, or `r'` must be restricted. Whoever instantiates
   `L, w, W` from DS045's gaps must make `L ± W ∈ C.S.⁻` explicit. The theorems here hold for any `0 ≤ w < W`.
3. Sign assignment: the lower hatched disk (hook-A tip, near the interior end `r = 1/8` of the lower clasp arc) goes
   down, the upper (hook-B tip) goes up, matching the separation `θ(r, 0) < θ(r + 2π, 0)`.
4. DS048's `isClosedEmbedding_lift` is specific to `spanHeight ε` on the capsule, so it was not reused. The new
   closed embedding (new height, truncated domain) is a four-line `Continuous.isClosedEmbedding` argument.
5. The pinned cache lacks `Mathlib.Analysis.Real.Pi.Bounds`. All π estimates here use only `2 ≤ π ≤ 4`.

## Remaining (not claimed)

Instantiating `L, w, W` from the genuine product-radial stages and DS045's Cantor gaps; the descendant/ramified
cases (several disks, properties (2)–(4)); the Cantor-level sub-induction and its uniform limit; local flatness of
the limiting graph; the §8 Type-II pair. Nothing about the actual Casson handle, smoothing, DET or the Poincaré
theorem.
