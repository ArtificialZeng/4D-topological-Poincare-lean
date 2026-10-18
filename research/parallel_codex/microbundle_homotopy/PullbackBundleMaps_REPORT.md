# Pullback of actual bundle-map representatives

New source: `PullbackBundleMaps.lean`, frozen SHA256
`6f47f7c751b9e452a6d6fe337aa33acf5a49d88416cd7c3da625bdab942a8233`.
The frozen `MicrobundlePullback.lean` and all other source bodies were left unchanged.

Namespace: `PunctureSmoothing.Microbundle.BundleMapRepresentative`.

Given an actual `F : BundleMapRepresentative ξ η f`, continuous maps
`g : C(A,B)` and `h : C(A,B')`, and the commuting-square equation
`∀a, f(g a)=h a`, `F.pullback g h square` constructs an actual representative
from `Microbundle.pullback ξ g` to `Microbundle.pullback η h` over `ContinuousMap.id A`.

Its actual open source is `{z | z.val.2 ∈ F.source}`. Throughout this entire source,
`pullback_apply` proves the complete parameter formula
`((F.pullback g h square).toFun z).val = (z.val.1,F.toFun z.val.2)`.
The square and the original projection equation prove membership in the literal target
pullback subtype. Outside the original representative domain the target section is used
as a fallback; no global continuity there is asserted or required.

All section, continuity-on-source, projection and fibre-injectivity proofs are genuine.
For new fibre `a`, the old fibre is exactly `g a`; original fibre-injectivity applies there.
Neither `f`, `g` nor `h` is required injective. No local homeomorphism, final germ equivalence,
ordinary-bundle representation, or target-space equivalence is an input.

This is the concrete endpoint interface for a Milnor retraction representative over `r`
and the two endpoint inclusions satisfying `r ∘ i₀=i₁`. The resulting representative covers
the identity of the original base. The separate genuine identity-base local-equivalence
theorem may then be applied; this source does not assume or reprove that theorem.

Official Lean 4.35.0 direct complete-source compilation passed with exit 0 and zero diagnostic
bytes (session 86397). The dedicated `pullback-map-evidence` gate fresh-compiles this source
and its three new dependency sources, excluding all four development objects. Native
`Lean.collectAxioms` checks all constants, including private/generated constants, in those
four fresh modules. The mathematical review of the three dependency sources is not claimed
as a new independent review by this author integration gate. Old native/canonical prerequisites
are read-only cache reuse, not a whole-library rebuild.

The first gate setup stopped before compilation on relative-vs-absolute manifest key lookup;
`pullback-map-evidence/initial-config-failure.txt` records this. Only that verifier lookup
was corrected; no Lean source or frozen hash changed. The final result is
`pullback-map-evidence/verification.json`.

## Final author gate

Session **61846** completed with exit 0. All **4 complete fresh sources** compiled with zero
warnings and zero diagnostic bytes. The native census checked **158 constants**, including
private/generated declarations; there are **48 public declarations**, of which the new
`PullbackBundleMaps` source owns exactly **3** (`pullback`, `pullback_source`, `pullback_apply`).
Only `propext`, `Classical.choice`, `Quot.sound` occur. All **3,059** real source headers include
implicit `Init`, all loader paths resolve to the isolated overlay, and all **28,690** tracked
source/config/cache/sidecar hashes were unchanged. The own source and all three dependency
SHA256 values still match `PullbackBundleMaps-source-freeze.json`.

Fresh objects: `pullback-map-evidence/objects/`. This is author integration, not independent
review. The earlier `MicrobundlePullback` has its separate accepted author gate in
`pullback-evidence/verification.json`; its body was not modified while implementing map pullback.
