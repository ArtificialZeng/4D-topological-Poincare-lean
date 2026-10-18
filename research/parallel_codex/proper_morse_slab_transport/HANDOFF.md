# Frozen actual regular bottom-collar transport

Author FINAL PASS, official Lean 4.35.0. Session 89177 completed exit 0 and was reaped. This batch is not yet independently reviewed.

Source order:

1. `CappedHorizontalFlow.lean` (191 lines), one public theorem, nine private declarations.
2. `OriginalBottomTransport.lean` (164 lines), one public theorem, two private declarations.

Both sources are frozen by `source-freeze.json`. `evidence/objects` contains the two genuine fresh objects; `objects` is only the earlier development output and was excluded from the final gate.

## Public contracts

Namespace: `Poincare4D.ProperMorseSlabTransport`.

`exists_capped_horizontal_transport U f hf a b e hab hcompact hregular d hd hd1 hde`:

* P is a Hausdorff sigma-compact smooth Euclidean4 manifold, hence boundaryless as an end; W is the literal capped subspace of P×unitInterval and is **not** assumed boundaryless.
* Input f has an actual compact regular strip `[a-e,b]`, `a≤b`, `0<d≤1/2`, `d≤e`.
* Constructs compact K containing that whole strip, and an actual family Φ_s of native W diffeomorphisms. Identity at zero, exact group law, all native heights preserved, complete top fixed, base outside K or height≥2d fixed.
* For every native height t≤d, the **same** Φ_(a-b) sends the complete height-t slice with `f(base)+t≤a` exactly to the analogous `≤b` slice.
* No field, flow, completeness, native boundary invariance, chart certificate or final transport equality is an input. The reference compact-support vector field/completeness theorems actually produce the flow.

`exists_original_bottom_collar_transport U g hproper f hf N hN hBN hform a b e hab he hcompact hregular`:

* Same literal W, original proper g, and its already proved open bottom product neighborhood N, containing the entire bottom, with `g(z)=f(base z)+height z` on N.
* Constructs `0<δ≤1/4` and native W diffeomorphism H, preserving height everywhere, fixing the whole top and every point of height≥1/2.
* Proves the genuine entire-collar original-function image equality

  `H '' {z | height z≤δ ∧ g z≤a} = {z | height z≤δ ∧ g z≤b}`.

The actual compact g-band is essential: its base projection supplies every potential support-exterior reverse-image point, so the result is not merely a trajectory or chosen-compact-subset identity. See `SOURCE_CONTRACT.md` for the proof mechanism and reference inputs.

## Evidence and exact reuse

`evidence/verification.json`: pass=true, fresh2 whole sources zero diagnostic bytes, compiled census exactly2 public statements, both axiom queries use only propext/Classical.choice/Quot.sound. Eleven private definitions/proofs are included in whole-source compilation and source reading.

Actual recursive import closure: 5748 source headers including Init. 5746 old selected modules were reused read-only; 33 of those are research objects in the previously accepted independent `proper_morse_handle_attachment_peer_review` closure. All their exact selected/physical paths, source hashes, object sidecars and accepted provenance are in `evidence/cache-provenance.json` and `accepted-research-provenance.json`. This gate did **not** rebuild the old library. 54109 source/cache/configuration hashes are unchanged before/after. No new target object fallback was eligible.

## Scope limitation / next genuine obligation

The end restriction has no critical point on `[a-e,b]`. Common regular endpoints alone do not imply that condition on the whole adjacent band. Thus this is the actual boundary-compatible regular-transport producer; it does not cross the previously constructed boundary critical half-handles or identify a whole original upper sublevel with an attaching quotient. No global slab product or original theorem is claimed.

Original-g monotonicity in the cutoff transition zone is not part of this theorem. A global gluing argument must put that transition in a controlled product neighborhood or otherwise control it. The whole thin-collar equality above is independent of that unproved stronger assertion.

No new work is running. Root independent review is the next step.
