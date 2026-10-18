# Independent audit: BoundaryPeriodicSeamInjectivity

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicSeamInjectivity.lean`.
SHA-256: `18ab3c9906f73a1aa0e5d077ceb56fce9bee100c5c61b6559c1c79acdc0fcbfd`.

## Actual interval normalization includes both faces

`periodicFamily_local_time` identifies circle parameter t/2 with the
original local family at actual normalized time t, including t=0 and t=1.
`periodicFamily_outside_time` identifies circle parameter `1-t/2` with
the original outside family at time t. Its special case t=1 uses the
actual complete right-face equality, because parameter 1/2 belongs to
the local branch of path concatenation. The case t=0 remains valid at
circle class 1=0 through the actual interval-to-circle convention. Thus
neither face is lost through an unjustified strict-half formula.

## Genuine near-port time and domain bounds

The patch is the intersection of the actual source chart domain, actual
target port chart domain, and the two strict real tests
`-gap/2 < 3R*tau` and `tau<1`. Every part is open, and the actual zero
source point belongs to all of them.

For tau<=0, the lower bound makes `-3R*tau` lie between 0 and gap/2.
The actual local longitudinal length is strictly larger than gap/2 and
is positive, so `localTime_mem` puts the left local time
`-3R*tau/length`, or right local time `1+3R*tau/length`, in the actual
closed unit interval. `longitudinal_localTime` then proves the exact
affine longitudinal relation required by the previously audited low
target-family bridge; this is derived algebraically rather than assumed.

For tau>0, the strict upper bound tau<1 puts the actual outside time tau
on the left, or `1-tau` on the right, in the closed unit interval. These
bounds justify use of the actual outside-family bridge.

## Full transverse equality in the actual quotient

`sourcePatch` preserves the full source u and v coordinates and openly
embeds the actual open patch in the circle-times-transverse source.
`targetInclusion` openly includes that same patch in the actual target
port chart domain. The transverse parameter is built from the proved
actual family-width condition in the source domain.

`periodicFamily_sourcePatch` splits only on the sign of tau. For tau<=0,
the actual source bend is half the proved local time, so the complete
local-time normalization and the actual low-family physical comparison
give equality with the target chart. The exact longitudinal relation and
all near-port inequalities are supplied by the preceding proved lemmas.

For tau>0, the left source circle parameter `-tau/2` is replaced by the
same actual period-1 class `1-tau/2`; the right parameter is
`1/2+tau/2=1-(1-tau)/2`. The actual outside-time normalization and target
high-family comparison then apply. Both cases retain all transverse u/v
coordinates and the previously proved sign-dependent normal phases.

At tau=0 the low branch is used. Its actual local time is 0 at the left
port and 1 at the right. Therefore both circle seams, including the
class-0 wrap and the class-1/2 junction, are covered by the same equality.
The proof does not substitute a zero-section equality for this actual
three-dimensional function identity.

## Actual open inverse neighborhoods, with no geometric input hypothesis

The composition of the actual target port open embedding and actual
open target inclusion is openly embedded. The full function equality
above identifies it with the original periodic family composed with the
actual openly embedded source patch.

`isOpenEmbedding_on_range` transports this composite through the actual
homeomorphism of the source patch onto its open image. Its pointwise
inverse identity shows that the resulting map is precisely the original
family restricted to that actual image.

`exists_open_embedding_seam` takes that actual image as W. W is open and
contains the prescribed central seam point by the exact source-center
formula. Its restriction of the original periodic family is openly
embedded. The theorem has only the actual sign and side parameters; no
local injectivity, inverse locus, or tubular neighborhood is assumed.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 source elaboration: exit 0, empty diagnostic
  log, hence no warnings.
- Eight meaningful public endpoint axiom queries: exit 0; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Target and four actual source/target/family dependencies have unchanged
  before/after hashes.
- No Lean source or aggregate was edited, and no theory was added.

Evidence: `research/boundary_periodic_seam_injectivity_semantic/`.

Queried endpoints: `periodicFamily_local_time`,
`periodicFamily_outside_time`, `localTime_mem`, `longitudinal_localTime`,
`periodicFamily_sourcePatch`, `isOpenEmbedding_periodicFamily_sourcePatch`,
`isOpenEmbedding_on_range`, and `exists_open_embedding_seam`.

## Scope

This module really discharges the actual open-inverse obligations at
both periodic-family seams. Together with the separately proved two
strict-arc interior results, it supplies local inverses at every central
circle point. The compact-core uniform extraction and actual closed-disk
restriction are separate consumers. The present theorem does not itself
classify an attaching framing or a handle pair.
