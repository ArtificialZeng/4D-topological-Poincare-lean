# Compact lower-normal extension on the original lowerCone

CX-COMPACT-LOWER-NORMAL-EXTENSION; Codex author verified.

## Constructed, not assumed

For the existing exact `lowerCone hk c ε ⊂ MorseModel n × ℝ`, ε>0,
Config C and D>0, `lowerHomeomorph hk c ε hε C D hD s` is an actual
homeomorphism of that SAME lowerCone. Its construction is explicitly equal to
conjugation by the existing `lowerNormalCollar` (see
`lowerHomeomorph_eq_conjugate`). Neither a desired comparison nor an extension
is a theorem hypothesis.

In the original coordinates `(negativeUnit,(w,depth))`, it retains negativeUnit
and depth, and applies the already proved compact cone homeomorphism to w at
EXACT time `s * max 0 (1 - depth / D)`. This is the literal new linear cutoff;
the older smoothTransition-based depthParameter was not identified with it.
The inverse uses the same time and the cone inverse, since depth is unchanged.
Forward and inverse are jointly continuous in the whole closed time interval
and whole original lowerCone. No k>0, n-k>0 or Nonempty premise is added.
The empty k=0 lower region and the n-k=0 positive block are covered.

## Exported actual conclusions

- time0 is identity; original normalized negative direction and lower depth are
  unchanged;
- the original scalar `morseNormalForm hk c y + physicalTime` is unchanged;
- depth≥D or original positive energy≥C.outer² implies exact identity;
- physical time is zero iff output physical time is zero;
- on depth0 and the ENTIRE original positive rectangle, the output is exactly
  the old raw cone formula at time s (`lowerForward_front_raw`), with the same
  negative unit and original depth. This is the cap/attaching-face consumer.

If a point moves, `lowerForward_moved_bounds` proves depth<D and positive
energy<C.outer². The exact original-coordinate identity is

`morseNorm n y ^ 2 + 2*t = 2*ε + 2*positiveEnergy + lowerDepth`.

Consequently `lowerForward_moved_size_lt` and
`lowerForward_moved_image_size_lt` prove, for BOTH original input and actual
output, `morseNorm n y ^ 2 + 2*t < 2*ε + 2*C.outer² + D`.
These are the precise quadratic bounds the original chart support-radius
consumer can combine with DS073's numeric `support_lt`; DS073 is not assumed
or assembled here.

`lowerDisplacement_hasCompactSupport` is a genuine compact-support theorem on
the original lowerCone for displacement in the original `MorseModel n × ℝ`.
The same compact support region works at every time. It is proved using the
existing `endRegion_isCompact`, `isClosed_lowerCone` and the strict moved-point
bound, without rebuilding or re-proving those old libraries.

## Validation and next consumer

Four actual proof modules + Audit were compiled by official Lean4.35.0, exit0,
zero warnings. Every accepted source has a hash-matched actual build receipt.
The all-owned audit checks all 65 declarations, including generated/private
ones, against exactly propext / Classical.choice / Quot.sound and rejects
unsafe, partial, implementedBy and owned/custom axioms. Full output is
all-owned-axioms.txt and accepted source hashes/commands in verification.json.
Earlier failed receipts are retained. Independent semantic review is not
claimed by this author receipt.

The other assigned worker owns bounded_model_end_pair: apply this lower
homeomorphism with its already proved original rectangular cap map, glue their
full attaching face, and transfer the bounded model through the original chart.
The present result does not itself give the global native finite patch, a full
end crossing, HC cancellation, DET or the original Poincaré theorem. It does
not alter any original collar, cap, chart or theorem source.
