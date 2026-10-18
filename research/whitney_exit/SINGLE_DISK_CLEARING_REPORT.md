# Actual one-disk clearing consumer

`SingleDiskClearing.lean` is frozen at SHA-256
`98d3200d0fca40237fc10c3b6b7ed0dd63557dfc8bfec4e0c214316f4d0163b2`.

The only public declaration is
`Poincare4D.WhitneyExit.SingleDiskClearing.exists_single_disk_clearing`.
Its explicit parameters, in order, are:

```lean
d hdcont E hE hd hdimm hdunique q hq hqE f hf
```

Here `d : ℂ → ℂ × ℂ` is continuous on the whole closed unit disk,
smooth off the finite set `E`, and immersed with a unique whole-closed-disk
fiber at every closed-disk parameter outside `E`. The exit parameter `q`
has norm one and lies outside `E`. The input `hf` is the existing actual
`FiniteActualDiskClearing.Position f d E q`. No additional surface-manifold
instance is introduced beyond the topological Hausdorff complex-charted
space required by that clearing theorem.

The theorem constructs the actual cleared map `g` and returns:

* the same actual `Position` for `g`;
* `range g` disjoint from the image under `d` of the open unit disk;
* a homotopy relative to the **entire original inverse image**
  `P = f ⁻¹' (d '' sphere 0 1)`, and exact equality of `g` and `f` on `P`;
* the existing `BoundaryAgreement` predicate for the constant `Unit` family;
* explicitly, for every boundary-image value `y` and every surface point `x`,
  `g x = y ↔ f x = y`, and equality of source germs at every original
  boundary preimage;
* a finite reflexive-transitive chain of actual `RegularStep P` moves.

The proof uses `FiniteFamilyDiskClearing.exists_finite_family_clearing`
with index type `Unit`. Every other-disk union is proved empty. Distinct
index cross-intersection hypotheses, exit avoidance of other disks, and
the no-triples component of `FamilyPosition` are discharged in the proof;
none appears as an input to the single-disk theorem. The boundary union is
the image of the same original disk boundary, without replacing its
parameterization or reducing its fiber contract to pointwise fixedness.

This specialization is needed because the older single-disk finite
clearing endpoint asks for global smoothness and immersion on the full
closed disk. Those requirements do not fit a disk parameterization with
the two actual corner exceptions. The present result preserves the
finite-exception contract of the family theorem.

## Verification

Official Lean `4.35.0` freshly compiled the complete own source into
`single-disk-evidence/objects`, with zero diagnostics. The complete public
declaration census is one theorem; its transitive `#print axioms` result
is exactly `Classical.choice`, `Quot.sound`, and `propext`. All 13 explicit
source/object/config/checker/toolchain hashes were unchanged. No proof
placeholders or extra axioms occur in the source.

Reproduce with `python3 research/whitney_exit/verify_single_disk.py` after
moving or removing the prior generated `single-disk-evidence/objects`
directory; the verifier requires an empty fresh output directory.
Commands, logs, the exact environment, all public queries, and before/after
hashes are in `single-disk-evidence/`. Cached prior dependencies are reused;
this is an author source-level check, not a full dependency rebuild or an
independent review.

The input `Position` still contains genuine start/exit geometry and
normal-position hypotheses. This theorem consumes that data and performs
clearing; it does not assert that every original Whitney disk already has
such data, and does not complete the original four-dimensional theorem.
