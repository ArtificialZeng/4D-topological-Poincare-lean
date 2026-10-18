# Smoothing away from a closed corner set

Final author PASS, official Lean 4.35.0. One complete source compiled with zero
diagnostics; its sole public theorem uses only `propext`, `Classical.choice`,
and `Quot.sound`. All nine explicitly tracked source, major prerequisite
object, configuration, and evidence hashes are unchanged. This is an author
check, not an independent peer review or a full dependency-closure rebuild.

Source: `research/core_reembedding/CorneredSmoothFilling.lean`.
SHA256: `da7c0fee89d4a8b52ead2f3a88e6692141c1f87cc85382ab0ddf3993e39c4c4e`.
Theorem:
`Poincare4D.CoreReembedding.CorneredSmoothFilling.exists_smooth_relative_filling_off_closed_set`.

For a continuous `δ : ℂ → Ambient`, a closed set `Z`, compact `N`, and open
`U` satisfying `N ⊆ U` and `Disjoint U Z`, assume only
`ContDiffOn ℝ ∞ δ (Z ∪ N)ᶜ`. For every positive `ε`, the theorem constructs
a globally continuous `d`, smooth on `Zᶜ`, with `‖d z - δ z‖ < ε` everywhere.
It also constructs compact `C ⊆ U` such that at every point outside `C`,
`d` and `δ` agree as entire neighborhood germs. In particular, every corner
point retains its original germ. The closed corner set need not be finite.

The proof constructs a smooth scalar cutoff `ρ`, equal to one near `N`,
whose topological support lies in `U`. Put `a = ρ • δ`. Away from `N`, this
map is smooth: on its support the point lies outside `Z`, and off its
support it has the zero germ. The existing
`ContinuousWhitneyFilling.exists_smooth_relative_filling` is applied to `a`,
giving a globally smooth `a'`. Then `d = δ + (a' - a)`. Near `N`, the cutoff
is one and `d` has the germ of `a'`; elsewhere off `Z`, all terms are smooth.
Continuity, the global error estimate, and the full fixed-germ conclusion are
proved for this same constructed `d`.

This is only the corner-compatible smoothing input. No immersion at a corner,
regular homotopy, finite self-intersection set, transverse intersection set,
or complete Whitney-disk construction is asserted. No existing source or
configuration was changed. Normal cached geometry and Mathlib prerequisites
are reused, with the new complete source compiled into a fresh author object
directory first in the search path.

Reproduce with `python3 research/cornered_smooth_filling/verify.py`.
Evidence is `evidence/verification.json`; `source-freeze.json` records the
frozen source and sole public declaration. The fresh object is under
`evidence/objects/`, and the successful ordinary direct object is beside the
source for immediate consumers.
