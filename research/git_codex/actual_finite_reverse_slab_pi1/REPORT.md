# CX-ACTUAL-FINITE-REVERSE-SLAB-PI1

Author internal Codex `progress_deepseek`, not external DeepSeek. Work is confined to this scope. No negative realization or negative global Morse data is introduced.

## Verified result

`RegularSuperlevelConnectivity.lean` actually compiles on official Lean4.35.0 without warnings. The genuine original-D superlevel strong deformation internally supplies BOTH target path connectedness and the natural inclusion FundamentalGroup map bijection for the same actual regular band. Source path connectedness is the actual incoming hypothesis; target path connectedness is proved by the real deformation, not assumed.

`FiniteReverseSlabInduction.lean` compiles without warnings. Its intermediate theorem `finite_reverse_slab_of_local_crossings` has the explicit `LocalReverseCrossingInput R` argument. `ActualReverseCrossingAdapter.lean` now constructs that input from the actual same-original singleton-stage theorem, so the final consumer `finite_reverse_slab_of_actual_data` has no local-crossing oracle parameter.

The count is the already verified finite `criticalSlab R a b` of ORIGINAL g, not a supplied crossing list or the critical set of a fabricated negative realization. A real original critical point is selected in the nonempty branch. Its actual crossing cuts remove that point from BOTH remaining open critical slabs, proving strict decrease of their finite cardinalities. Execution order is right regular/critical remainder, actual singleton crossing, left remainder. The base branch proves whole-band native regularity from emptiness and the original endpoint regularity, then applies the actual superlevel SDR. Original physical closed-window regularity and the original index<=2 hypothesis are genuinely restricted to each subband.

The three FundamentalGroup maps are composed using the proved literal-sublevel-inclusion composition theorem with function `-R.function`. Every intermediate basepoint is the actual image under those original inclusions; no abstract isomorphism replaces an inclusion.

## What the adapter proves

The upstream module `actual_reverse_native_stage_pi1` provides the same-R/window/index-aware negative family, proper original comparison, singleton target path-connectedness, and bijectivity of the literal negative-superlevel inclusion map. `local_reverse_crossing_of_actual_data` applies it to each original critical point in its actual interval, choosing `η := b-a`; `finite_reverse_slab_of_actual_data` supplies that producer to the finite induction.

The resulting theorem still assumes the original realization, injectivity and physical-end regularity inputs, endpoint regularity, no boundary critical points across the physical interval, the original index bound, and path-connectedness of the incoming negative superlevel. It proves path-connectedness of the outgoing negative superlevel and bijectivity of the literal inclusion-induced fundamental-group map for every incoming basepoint.

This closes only the finite reverse-slab consumer. It does not prove simple-connectedness of an intermediate level, Whitney disk construction or moves, DET, handle cancellation, proper product structure, recognition, or the original Poincaré theorem. The global theorem remains incomplete.
