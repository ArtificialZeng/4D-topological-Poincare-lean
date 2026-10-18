# Exact remaining critical-crossing obligation

This batch constructs a pointwise **rounded** interior handle attachment on the
same original W, g and native atlas J. It does not construct the comparison
homeomorphism to the original upper sublevel. Full critical-level crossing,
end half-handle crossing, handle calculus/DET and the original Poincare
formalization remain incomplete.

## The concrete next native producer

For `T : InteriorRounding U g f0 f1 (F.interior.D p) (protectedEnds U F) a`, let
`D' = roundingChart (F.interior.D p)`, `q = T.q`, and

```
F_s(x) = (1-s)*(roundedFunction D' q x - g(p))
         + s*(g(x) - g(p) - q.epsilon).
```

The proved endpoint sets are precisely the rounded sublevel at g(p) and the
ORIGINAL g-sublevel at g(p)+epsilon. The required next conclusion is an actual
homeomorphism between those sets, with separate original bottom/top membership
equivalences, fixing the original deep sublevel
`g <= g(p)-epsilon-(r^2+delta)/2`. Composition with `T.attachment` then gives the
original upper-sublevel attachment. Agreement with chosen regular-region
transports must still be established; it is not encoded by this rounded map.

Already PROVED from original data:

- Full native joint smoothness of `(x,s) -> F_s(x)` on W x R.
- Positive epsilon and tau, and compactness of the EXACT strip
  `{(x,s) | |F_s(x)| <= 2*tau and 0 <= s <= 1}`.
- Native spatial noncriticality on that strip IF the ORIGINAL g-band has no
  critical point except the actual selected p.
- Critical regularity of BOTH actual end restrictions on that strip IF the
  ORIGINAL f0 and f1 bands are regular. No corresponding regularity of the
  new family is assumed.
- Original full-W open product collars for every s:
  `F_s = f0+t-g(p)+epsilon*(1-2*s)` at bottom and
  `F_s = f1+1-t-g(p)+epsilon*(1-2*s)` at top.
- Strict separation of the original deep sublevel from the entire strip and
  equality of its endpoint signs. Closedness is the immediate closed-preimage
  consequence of retained native smoothness of g; compactness follows from
  the retained original compact-sublevel property.

Missing actual analytic construction:

1. On W x R construct a smooth FAMILY of spatial tangent fields V_s, compactly
   supported in that product, tangent to both ends, with `d_x F_s(V_s)=-1` on
   the above compact strip (and the needed cutoff bounds). Interior local
   fields can use a nonzero spatial derivative component; the actual collar
   formulas let the end fields be horizontal fields for f0/f1. A partition of
   unity must glue these as actual fields, preserving tangency. Merely taking
   `exists_unitSpeedFamilyVectorField_on_compact` is invalid: its native
   source `RegularLevel/Isotopy.lean:1703` assumes `I.Boundaryless`.
2. Integrate the corrected time-dependent field with jointly continuous
   dependence and actual end preservation, or prove native compact-support
   completeness for its suspension on W x R. Reference
   `exists_relDiffeomorph_sublevel_of_regularFamily` (`Isotopy.lean:2571`)
   uses precisely such a normalized family and at lines 2889--2892 applies
   boundaryless global completeness/joint smoothness to the suspension.
   Frozen resume005 completeness is for autonomous native capped-W fields;
   it is not already a theorem for the different product W x R. No such
   instantiation or Boundaryless instance was made here.
3. Derive the two continuous inverse sublevel maps and end membership from
   that genuine transport, then compose with the rounded adjunction and
   resume006 regular-slab products. A merely assumed family flow/product
   cannot discharge this step.

## Multiple critical points and end strata

The original supplier permits equal critical values. This batch does not add
unique critical values to that supplier. Its rounded attachments are produced
unconditionally for every selected actual interior critical point; only the
regularity conclusions for each pointwise comparison have the genuine
isolated-band antecedents. Thus these conditional conclusions do NOT remove
other critical points at the same value.

A shared critical level needs an actual simultaneous function modification,
preserving original g as the reference function. The required support geometry
is NOW PROVED in this batch: every whole compact rounding region lies inside
its ORIGINAL closed handle. Thus the original exported separation implies
pairwise disjoint compact modification regions, their finite union is compact,
and that union avoids both entire ends and all old end boxes. The all-witness
consumer returns a simultaneous collection with these proofs. No pairwise
separation of the larger chart targets is assumed.

Still needed: choose compatible common crossing scales where critical values
coincide (the present pointwise parameter choices can differ), construct the
combined smooth modification and its regular comparison family, and construct
the simultaneous attachment quotient/map. Actual bottom/top half-handle
crossing still needs its own boundary model comparison. Root retains route
selection.

## Precise scope limitations

The native reference rounded-homeomorphism construction uses `{H M : Type}`.
The new original all-witness consumer is consequently explicitly Type-0. It
keeps literal objects and specializes the prior universal supplier; it does
not replace W or add a smoothing premise. Universe-polymorphic crossing is
not claimed. Generalizing the reference construction or proving a small-model
transport is additional work.

The new handle realization uses smaller proved numerical scales in the SAME
partial homeomorphism. All old chosen closed handles, end half-handles,
exhaustions, retractions, five controls, functions and regular-slab products
remain in the returned original tuple. No older frozen source/evidence is
edited. The compatible puncture smoothing c/hc remains the same genuine
explicit input. This is author work, not independent acceptance.
