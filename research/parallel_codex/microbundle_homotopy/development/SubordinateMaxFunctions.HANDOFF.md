# Milnor 6.9 max-subordinate functions — stable author result

Frozen source SHA256: `5163fa4b7ff59212be1abab21c0d053e9f8bf9b425c4d6e136f1593679d60c9a`.

The original Lemma6.9 was read in `source-notes/page-16.png`, printed page68: it chooses continuous functions into `[0,1]`, subordinate supports, and `Max lam_i(b)=1`, before composing the actual retractions `(b,t) ↦ (b,max(t,lam_i(b)))`.

`PunctureSmoothing.MicrobundleHomotopy.exists_subordinate_max_functions` uses only Mathlib imports and applies to an arbitrary indexed open cover on any paracompact Hausdorff space. No metric, second-countability, local compactness, countable index set, locally finite input cover, partition, shrinking witness or max-one certificate is assumed.

The actual producer is native `BumpCovering.exists_isSubordinate`; its proof was read through: precise paracompact refinement, two shrinkings and Urysohn functions produce the locally finite subordinate bump covering. This is prior native mathematics being consumed, not newly claimed here.

The output is `lam : ι → C(B,unitInterval)` and a locally finite closed cover `C_i` subordinate to the same original chart opens, with `lam_i=1` on `C_i`. It also returns locally finite **closed** real supports of `lam_i`, each contained in the corresponding original open, and the stronger property that at every point one `lam_i` equals one on a whole neighbourhood. Since all values belong to `[0,1]`, the pointwise max is attained and is exactly one. The proof constructs `C_i={b | original_bump_i(b)=1}`; these sets lie inside the actual closed supports. The closed supports therefore cover the base too.

Official4.35 whole-source development compilation: exit0/empty diagnostics. Shared object `objects/SubordinateMaxFunctions.olean` is ready. A fresh empty own object plus defining-module all-constant audit and explicit public axiom query is PASS: `development/subordinate-max-evidence/verification.json`, session99507 DONE0. There is exactly one public/compiled declaration and only `propext`, `Classical.choice`, `Quot.sound`. Exact source/config/toolchain hashes were unchanged. The shared own-object prefix was removed during this fresh check; old Mathlib/toolchain cache reuse is explicit and no whole-library rebuild is claimed.

This closes only the actual subordinate-function input of Milnor6.9. It does not assert the remaining locally finite lifted composition or global homotopy theorem.
