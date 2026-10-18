# Actual interval lift fixing the whole endpoint fibre

Source `FixedFaceIntervalLift.lean` is body-frozen at SHA256 `bd3acdbde629d421cd5ed48cdc1ab289d6dd8dd02764de00cd980e4fab92e671`. Official Lean 4.35.0 development compilation and fresh author verification passed with zero diagnostics.

## Exact unconditional output

`PunctureSmoothing.Microbundle.exists_fixedFace_intervalRetractionLift ξ` assumes a finite-dimensional real normed model, arbitrary representative total topology, and Hausdorff paracompact base A. It returns an actual `F : BundleMapRepresentative ξ ξ (intervalRetraction A)` together with

```text
∀ z ∈ F.source, (ξ.projection z).2 = 1 → F.toFun z = z.
```

Thus every point in the actual representative source over time one is fixed, not only the section. No endpoint-fixing lift or local triviality certificate is an input to the unconditional theorem. The separate intermediate theorem accepts genuine local cylinder trivializations and does not need the real-linear/finite-dimensional model assumptions.

## Construction and domain control

The proof strengthens the accepted canonical 6.9 construction without changing any of its 18 frozen sources. Each supported `Rλ` is genuinely produced by the existing closed-cover lift theorem, and fixes its source over time at least λ. At time one that condition always holds. Actual finite-word composition preserves this property by induction on the word, respecting every intermediate representative source.

Closed control-cover pasting exposes value equalities but not word-source containment. The new proof therefore applies the previously proved `exists_common_section_neighborhood` again to the locally finite closed control cover and actual word source sets. This produces an open U containing the entire section. Restricting the pasted representative to its source intersect U makes every use of the finite-word fixed-point lemma legitimate. No source containment is silently inferred from a value equality.

## Verification and scope

`evidence/verification.json`: PASS; one fresh complete source; all 5 compiled constants including private/generated, 2 public declarations; all transitive axioms contained in `propext`, `Classical.choice`, `Quot.sound`. Exact loader agreement for 5068 actual source headers including implicit Init; 51746 source/config/cache/sidecar hashes unchanged before and after. New author objects excluded; accepted canonical/reference/package objects reused read only. This is author verification, not independent peer review or a whole-library rebuild.

This proves only the specific time-endpoint-fixed retraction lift. A new consumer is being implemented separately to lift a map homotopy with its time-zero map germ fixed. Neither this theorem nor that planned consumer asserts the full arbitrary-closed-subset, multiparameter relative Lees Theorem A.
