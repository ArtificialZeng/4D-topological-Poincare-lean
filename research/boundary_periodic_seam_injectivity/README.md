# Actual periodic-family inverse neighborhoods at both seams

Frozen source `formal435/Poincare4D/BoundaryPeriodicSeamInjectivity.lean`:
SHA-256 `18ab3c9906f73a1aa0e5d077ceb56fce9bee100c5c61b6559c1c79acdc0fcbfd`.
Official Lean 4.35.0-rc3 build passes (3452 jobs, zero warnings). All 19 public
declarations use only propext, Classical.choice, and Quot.sound. Six tracked
source hashes stayed fixed during the final build and complete public audit.
No old frozen source or aggregate was edited.

The main endpoint `exists_open_embedding_seam (negative side : Bool)` gives
an actual open W in loopCircle x actualFamily.Transverse containing
(circle(centerTime side),zeroTransverse), such that the restriction of the
actual periodicFamily to W is an actual open embedding. There is no local
injectivity, local inverse, desired tube, or framing input.

`patchDomain` is a concrete open intersection of the actual source seam
chart domain and the actual target port chart domain, further restricted
by -gap/2 < 3R*tau and tau<1. The actual origin belongs to it. The low
branch's normalized local time is proved to lie in I and its affine
longitudinal coordinate is proved equal to the target chart's actual
left-3R*tau/right+3R*tau coordinate. The actual circle family formulas are
proved at both closed interval endpoints as well as their interiors; in
particular the left seam uses the correct modulo-one return parameter.

The target port chart's full low and high formulas, with both transverse
parameters, identify periodicFamily composed with the actual source patch
map with the actual target patch map at every patch point. Both patch
maps are already actual open embeddings, so passing through the actual
source image gives the claimed open inverse neighborhood in the genuine
circle-times-transverse topology.

Together with the separate interior inverse-neighborhood module this
supplies the concrete geometric local inverses needed by compact tube
extraction. This module itself does not assert a whole periodic tube's
global injection, a uniform disk radius, or a zero-framing comparison.
