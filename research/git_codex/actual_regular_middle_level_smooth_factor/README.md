# True smooth factor criterion for the actual original full level

Contributor: **Codex**, not external Claude. Task `CX-ACTUAL-REGULAR-MIDDLE-LEVEL-SMOOTH-FACTOR`.

## Proved

For the **same** literal original `FullLevel U g c` and the compatible EH4 smooth atlas constructed by proof `b448b10ef1497a9253edc239ef8af58060f7f501`, smoothness of a map into the level is equivalent to smoothness of its actual ambient composite with `Subtype.val`. Within-at, at, on-set and global versions hold for every n≤∞.

The practical terminal is:

```lean
actualFullLevel_contMDiff_factor U g hg c hrI hrB hrT hn
  (a : X → CappedCylinder (U : Set P))
  (ha : ContMDiff J nativeModel n a)
  (hlevel : ∀ x, g (a x) = c)
```

It proves the literal subtype factor `x ↦ ⟨a x, hlevel x⟩` is C^n into the actual four-dimensional level. The original smooth P, original native g∞ and actual three-stratum level regularity remain explicit genuine hypotheses. No desired factor, atlas, compatibility, extension or surjectivity is supplied as a final premise.

The reverse implication is **not** inferred from the already-proved smooth inclusion. It uses the actual ambient chart-forward C∞On certificate; continuity in the genuine subtype topology puts the ambient map locally into its real chart domain, after which composition and the exact extended-chart coordinate identity give smoothness. Thus the forward formula still matters even when its ambient domain is not open.

Mathematical source: the embedded regular-level smooth factor criterion. The proof follows the reference `DifferentialGeometry/Topology/Manifold/RegularLevel/HalfSpaceSlice.lean` factor argument while consuming the retained actual full-level chart data from the predecessor, including both genuine physical-boundary cases. No predecessor source is changed. The predecessor's concrete all-E4 spatial-coordinate level with both physical end residents witnesses that its original hypotheses are jointly satisfiable.

## Verification and exact limitations

Two mathematical sources plus complete owned Audit actually compiled with official Lean 4.35.0, zero warnings. All nine owned declarations have only `propext`, `Classical.choice`, `Quot.sound`; unsafe, partial, implementedBy and owned axioms are rejected. `verification.json` ties accepted builds to current source hashes; intermediate failed receipts remain diagnostic only.

The sphere/tube consumer still must supply a genuinely ambient-smooth map and a genuinely regular common level. A local belt/attaching level need not be globally regular elsewhere. This proof does not create those missing data, infer group/dual information, smooth the original puncture, or prove Whitney/DET/cancellation/the final Poincaré theorem. It is author compiled; mathematical milestone review and integration are separate records.
