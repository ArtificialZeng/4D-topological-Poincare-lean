# RadialFixedExterior: independent FINAL PASS

The entire frozen 151-line source, the exact reference radial compactification/conjugation and Alexander rescaling definitions, and the relevant original E–K printed p.69 were read. No mathematical blocker or requested source correction was found. The reviewer is not the target author. No author/reference/canonical/frozen file was modified.

Source SHA256: `6b2f5a42328b307185dfaab4f7c7057a774fcbaf6049af1c0fcdea993d34a6bd`.

Official Lean 4.35.0 independent session **8864 DONE0**: **fresh1 complete source**, empty source log, zero warnings/errors; **all9 compiled/public9** declarations checked with native `Lean.collectAxioms`, using only `Classical.choice`, `Quot.sound`, and `propext`. The census includes eight handwritten theorem declarations and the generated `Homeomorph.radialCompactification.congr_simp`; the latter is not counted as an additional handwritten theorem. Own axioms, unsafe/partial declarations and `implemented_by` are rejected.

## Actual radial operator and the correct fixed-set condition

`radialCompactification_eqOn_of_outward_invariant` consumes the **existing** global homeomorphism `f`, its genuine global displacement bound, and a set `S` fixed pointwise by `f` and stable under all dilations by real scalars at least one. There is no assertion that every fixed set survives radial compactification.

On the actual norm ball of radius two, the existing operation is compression after `f` after expansion. Its expansion is

```text
x ↦ (min(1,2−‖x‖))⁻¹ • x.
```

The denominator is strictly positive and at most one **on that actual ball**. Thus the expansion multiplier is at least one, so the expanded point is in `S` and the input `hfix` legitimately applies there. Compression then returns the original point by the true partial-homeomorphism inverse identity. Outside the ball, including its boundary, the actual compactification is already identity. No inverse is evaluated under an unproved target-membership condition.

The expansion and compression act on the whole vector `x`. In the intended `Fin 4→ℝ` application this is the full four-dimensional norm and scalar dilation, **not** a transverse-three-coordinate operation. This agrees with p.69's full-space radial construction after identity extension of the bounded handle map. A map fixed only on the attaching faces does not automatically satisfy the outward-invariance argument: their outward dilates lie beyond those faces. The actual fixed **complete exterior**, supplied by the preceding identity extension, is the appropriate hypothesis.

## Rescaling, thresholds and zero time

`rescale_eqOn_of_outward_invariant` uses raw `Homeomorph.rescale` throughout `t∈[0,1]`. Time zero is treated separately as the literal identity. For nonzero unit time, `t>0` and `t⁻¹≥1`, so the same outward-invariance hypothesis applies to the actual evaluation point. Nothing extends this generic fixed-set assertion to negative time or to real times exceeding one.

`mapsTo_coordinate_exterior_smul` proves, rather than assumes, that `{x | a≤|x i|}` is outward invariant. `rescale_coordinate_exterior` requires **positive** scale and transforms the threshold exactly to `t*a`; the proof uses the actual equality `t*|(t⁻¹•x)i|=|x i|`. It does not incorrectly leave the threshold unchanged under a single scaling.

The main composed theorem uses precisely the accepted operation:

```text
g = f.rescale(2/3),
G = (g.radialCompactification(actual rescaled bound)).rescale(3/2).
```

The inner threshold becomes `(2/3)a`; radial compactification retains that same outward-invariant exterior; the positive outer scaling makes the threshold `(3/2)((2/3)a)=a`. This proves fixation of the **original threshold** by `G`, its inverse, and both directions of `G.rescale t` at every unit time. There is no changed rescaling convention, independently selected isotopy, or silently assumed inverse estimate.

The threshold `a` is allowed to be any real number. There is no missing `a≥0` premise: if `a≤0`, the coordinate exterior is the whole space, so its `hfix` already forces the original map to be identity. If `a<0`, the associated closed slab is empty; at `a=0` the full-space identity preserves the coordinate-zero plane. The positive-scaling argument remains valid for such thresholds. The theorem does not claim new norm-retention/agreement bounds on a two-cube; those remain the actual existing radial consumer's separately proved source-and-image norm conditions.

## Inverse and closed slab

`symm_eqOn_of_eqOn_id` derives inverse fixation of any pointwise fixed set from the genuine inverse identity and injectivity; it does not need forward set invariance as an extra input.

For the closed slab `|x i|≤a`, suppose an image lay strictly beyond it. That image point belongs to the fixed exterior, hence is itself fixed. Injectivity forces it to equal the original interior/slab point, a contradiction. Applying the same argument to the inverse proves both `MapsTo` statements. This preserves the complete closed slab and its boundary, not just one side or a central normal fibre.

The source supplies these actual `MapsTo` controls. It does not independently define a new homeomorphism of a typed handle slab, construct the bounded input `h₄′`, or produce its preceding relative torus lift. Those remain genuine separate consumers/producers. No full Lemma4.1, spatially relative fragmentation theorem, Lees realization or S2 conclusion is claimed here.

## Original page and independent verification scope

The actual primary p.69 image was viewed. It explicitly extends the bounded handle map by identity to the **whole** `ℝᵏ×ℝⁿ`, uses the full-dimensional radial expansion, and then restricts the resulting map back to the handle. `SEMANTIC_INPUT_SCOPE.json` records the exact read-only PDF/page image and reference source hashes.

The independent object directory started empty. Its `LEAN_PATH` contains only that prefix and native toolchain/package/reference libraries; author/development target prefixes are absent. The target is checked absent from all old prefixes, and the native loader must choose its new nonsymlink independent object. There are no research prerequisites.

The recursive source headers match **4,813 actual loaded modules including Init**: one fresh target and **4,812 old native library modules** reused read-only, not freshly rebuilt. **49,463 source/cache/actual-loader-sidecar/compiler/configuration/control hashes** are identical before and after the build. The immutable root source freeze and author-verification snapshot are retained. `verification.json`, `runs.json`, all compiled constants, actual loader/cache records, before/after hashes and the final review freeze provide the exact independent evidence. Structured loader/census stdout is not a diagnostic; the whole-source log is zero bytes.
