# Independent semantic review — DS012

The complete committed 1012-line `AmbientRadial.lean` at `9bc4a2b391bd41b812c7fffc122c6ac1150c4e89` was reviewed. Its first 605 lines are byte-identical to the earlier four-conclusion snapshot reviewed in `ds012_consumer_review`; all later calibrations, positive scaling, the arbitrary-positive-bound producer and the output package were additionally read. The reviewer did not author this DeepSeek source. This is an internal Codex nonauthor review, not an opposite-engineer Claude acceptance.

## Exact conclusion

On the original subtype `P0 = ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))`, for any countable index type, an injective locally finite original point family `q`, and `∀ i, ‖q i‖ < R` with `0 < R`, `exists_ambient_radialization_gen` (line 868) constructs one homeomorphism `H : P0 ≃ₜ P0` satisfying all four statements:

1. `H x = x` whenever `R ≤ ‖x‖`.
2. `‖H (q i)‖ < R` for every original index.
3. The entire positive rays through distinct `H (q i)` are disjoint.
4. For every positive `ε`, the original-index set `{i | ε ≤ ‖H (q i)‖}` is finite.

The fixed-bound theorem `exists_ambient_radialization_core` (line 484) uses `R = 5/16`. `AmbientRadialization` (line 966) packages its actual outputs; `exists_ambient_radialization` (line 979) constructs that package and takes no `H`, ideal neighborhood system, moves, or desired ray configuration as an input.

## Producer checks

- Lines 51–134 obtain separated, locally finite closed neighborhoods of the original points using the existing DS003 producer, then genuine small Euclidean balls avoiding zero and lying within those neighborhoods and the original bound.
- Lines 136–181 inject the countable index into `ℕ`. The auxiliary choices at unused natural numbers are discarded. Only `q' (e i)` is selected or moved for original indices; injectivity identifies the chosen preimage exactly. There is no dummy original center, and finite and empty index types are allowed.
- Lines 184–249 restrict actual ambient Euclidean moves to the same punctured subtype. Their balls avoid zero, so the accepted bounded move fixes zero; the proof explicitly restricts both inverse maps and continuity. No alteration of the source topology is used.
- Lines 300–450 construct the global forward and inverse maps by pasting the local homeomorphisms on disjoint closed supports and using the identity outside their closed union. Support preservation proves the two inverse identities. The neighborhood arguments prove continuity at support boundaries as well as their interiors. These helpers take local maps as inputs, but the final core theorem actually produces every such input.
- In the core theorem, the same constructed `H` sends `q i` to the selected point `b i`. The fourth conclusion (lines 551–579) comes from local finiteness of the selected singleton family and compact puncture-avoiding closed annuli. It is not an extra hypothesis or a substituted family.
- Lines 831–961 conjugate by positive scalar multiplication on `P0`, with `c = (5/16)/R`. Positivity is proved from `R > 0`. The result is `S⁻¹ ∘ H' ∘ S` on the original `P0`. The support bound, all original images, the full rays and every positive superlevel are transported explicitly. There is no claim at `R ≤ 0`.

## Genuine calibrations

`calibration_fin2` (line 668) uses two distinct collinear original points and proves the four outputs together with failure of fixing both, so its homeomorphism cannot be the identity. `calibration_infinite` (line 776) uses the explicit infinite collinear family `qInf n = e₀/(16(n+1))`, proves its original local finiteness in `P0`, and proves the four outputs plus failure of fixing every center. `calibration_general` (line 989) applies the arbitrary-bound producer to that same actual infinite family with `R = 1/2`. The independent reader additionally applies the public package producer to `Fin 0`; no nonempty-index premise is hidden.

No semantic defect was found. The result constructs radialized original centers, not a family of tubes, an extension across the missing origin, or a global Lashof B/S2 theorem. Any transfer through an original manifold chart and any disjoint regular-ray-chart construction still require their actual consumers. In particular, a homeomorphism of `P0` need not extend to an ambient homeomorphism of all of `E4` at zero, and no such strengthening is claimed here.
