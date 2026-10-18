# Independent semantic and kernel audit: actual port flowboxes

**Result: pass within the stated scope.** I read all constructions and proofs of the frozen `BoundaryPortFlowbox.lean`, including both corner inverse proofs, the source-margin estimates, the signed local realization, and the exact original-path formulas. I found no substantive defect and changed no source.

The checked source SHA256 is `8144605e1afea1724d8d726f96222e6748468d23f352a5e43b37a72bc8100810`.

## Actual corner homeomorphism and the two port signs

The displayed maps are genuine globally defined inverse maps on the real plane:

```text
cornerMap(t,u) = ((t+|t|+u)/2, (t-|t|-u)/2),
cornerInverse(x,y) = (x+y, x-y-|x+y|).
```

In the first inverse identity the sum of the two forward coordinates is proved to equal `t`, which justifies the argument of the absolute value before cancellation. The second identity reconstructs both coordinates by ring identities. Both maps are continuous, including at the actual corner `t=0`. No differentiability or rounded-corner assumption is inserted.

On the central section `u=0`, the two exact branches are `(0,t)` for `t≤0` and `(t,0)` for `t≥0`. `baseMap` reflects the first physical Cartesian coordinate for `b=false`, retains it for `b=true`, and translates the second coordinate by the fixed imaginary port radius. Its inverse reads the actual complex real/imaginary components, applies the same sign again, and then the proved corner inverse. The two sign cases prove both identities for this actual planar homeomorphism.

Consequently the nonpositive central branch is the same imaginary radial segment at both ports. The nonnegative branch goes to the left in canonical base coordinates at the `+1` hole and to the right at the `-1` hole. These are the actual signs needed for the existing outside horizontal segment, rather than signs inferred solely from norm information.

## Source, genuine open neighborhood, and whole-boundary topology

`baseSource` is the inverse image of the actual open seam annulus under the proved planar homeomorphism. `flowboxSource` is its product with the actual open angle interval `(-π,π)`, hence an explicit open subset of `(ℝ×ℝ)×ℝ`. `sourceProductHomeomorph` only splits and recombines the two literal subtype conditions.

The restricted base homeomorphism and the actual positive-radius angular open embedding centered at `π/2` give `seamCoordinates`. The actual boundary-seam open embedding, whose full-boundary quotient proof was independently audited earlier, then gives `flowboxMap` and `flowbox` as actual open embeddings into the existing whole `BoundarySpace` topology. There is no assumed boundary atlas or tube field.

The source is not left as a merely formal neighborhood. The explicit deviation bound

```text
norm(baseMap b (t,u) - iR) ≤ 2|t|+|u|
```

is proved using actual real/imaginary coordinates and the complex norm bound. If both absolute values are less than `width/4`, this deviation is strictly less than `width`. Reverse norm and triangle bounds then place the image inside both strict annulus inequalities. Together with `|v|<π` this proves an actual transverse three-coordinate box in `flowboxSource`. The zero source point and its exact image at the existing marked boundary port are also proved.

## Full transverse low/high formulas and actual signed right map

The formulas `flowboxMap_low_val`, `flowboxMap_high_val`, `flowboxMap_low_realization`, and `flowboxMap_high_coordinates` apply to **every** actual product-source point satisfying their respective actual base-norm inequality. Both transverse parameters are retained. In particular, the dividing condition off the central curve is `norm(baseMap b p.base)≤R` or `R≤norm(baseMap b p.base)`, not an unproved assertion that it depends only on the sign of the longitudinal coordinate.

On the local side the actual closed-plumbing realization is the unaltered canonical pair at `b=false` and the actual `KinkyPlumbing.signedSwap negative` of that pair at `b=true`. This retains the negative-case conjugations as well as coordinate exchange. On the outside side the exact physical base is `center b + baseMap b p.base`, and the normal coordinate is exactly the same actual radius-window value. These identities genuinely hold on whole transverse subsets, not merely on the central marked circle.

The shared seam map already proves equality on the joining radius, so these two displayed formulas describe the same actual quotient point there. This does not by itself prove a transition equality with every other independently constructed flowbox; the module does not claim that stronger assembly statement.

## Exact original radial and outside branches

The radial source uses longitudinal coordinate `radialScale a - R`, which is nonpositive and lies in the annulus for `a<1/4`. Its canonical physical coordinates are proved to equal `leftPhysical a`. The local realization comparison proves that the actual image is the existing local boundary map of that point on the left and of its **actual signed physical swap** on the right. No merely homotopic replacement is used.

`flowboxMap_leftRadial` specializes this to the original left radial path. `flowboxMap_rightRadial` uses `unitInterval.symm a` for `a>3/4`, proving the precise reversal needed by the already defined `rightRadial`; it does not identify those two parameters without reversal.

For the outside branch, the nonnegative offset is `2a` at the left port and `2(1-a)` at the right port. The respective `outsideNear` inequalities give offset strictly below the seam width. Actual center translation and the two port signs then prove equality with `outsideBasePath a` in its original parameter. The imaginary component is exactly `R`, so its norm is at least `R` and the high-side seam formula applies. The radius-window center formula identifies the normal point exactly, and `flowboxMap_outsidePath` follows by actual subtype equality. These endpoint-near formulas include the joining endpoint itself, where the earlier seam coherence supplies agreement.

## Independent verification and precise scope

The frozen source was independently run directly through Lean 4.35.0-rc3. It exited zero with empty diagnostics, no warnings, and no errors. Eight meaningful declarations were queried independently for axioms: the corner and base homeomorphisms, actual real-three-source open embedding, full low-side signed realization, full high-side coordinate pair, generic exact radial formula, reversed right-radial formula, and exact outside-path formula. All use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional axiom occurs. An additional audit-file example checks the explicit transverse-box interface. Seven source hashes, including the actual phase, boundary seam, original loop, boundary definitions, global plumbing, and signed local plumbing, remained unchanged before and after the checks.

Evidence is recorded in `research/boundary_port_flowbox_semantic/`: `KernelAudit.lean`, `kernel.log/json`, and `axioms.log/json`. The author's build and full-public audit are separate evidence.

The module proves genuine local open three-real-coordinate neighborhoods of both actual marked ports, with an explicit corner-containing central arc and exact whole transverse piece formulas. It does not prove a periodic transverse disk product around the entire loop, a solid-torus embedding, or a zero-framing comparison. The existence of these charts is not used as a substitute for those remaining geometric obligations.
