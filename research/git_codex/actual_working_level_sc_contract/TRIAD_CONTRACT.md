# Exact remaining working-middle and relative-triad boundary

The new theorem here is a genuine next topology consumer of the existing original realization. It is not a finite handle-sequence or middle-level SC theorem. Its actual Lean header is in `OriginalTailComponentEnds.lean`; Audit prints the fully elaborated type. For `C = connectedComponentIn ((R.exhaustion n)ᶜ) x`, its sole extra geometric condition is `¬ IsCompact (closure C)`. It derives an escaping point beyond the next actual compact stage, both whole deformation trajectories inside C, and actual points on both physical ends in C.

## What the original realization actually supplies

`OriginalCountableMorseDecomposition.lean` defines `OriginalRealization U`: the literal original capped cylinder, proper end maps/retractions and whole deformations, a proper all-strata Morse exhaustion g, actual three-stratum regular levels and joint families, genuine sublevel compact exhaustion, countable attachment realization and point/end formulas. Its `control` supplies all FIVE `StepControl` conditions on actual consecutive sublevels. These include the two whole-time deformations and ambient/bottom/top loop contractions. They are already proved, and are not a new task.

No field restricts native interior indices to 2/3, eliminates 0/1 handles, makes the physical-end Morse restrictions regular over an entire arbitrary strip, constructs a relative-bottom handle ordering, or asserts SC of a level. The joint family has separate bottom and top half-handles, and unrestricted interior indices. The original W being contractible/SC does not change those missing properties.

`ActualCompactMorseSlab.original_morse_strip` genuinely gives a compact native `MorseStrip` for three-stratum regular endpoints. The native model has physical boundary. Restricting to its boundaryless interior generally loses compactness of the whole strip. Compactness of the finite critical locus cannot replace that hypothesis.

A boundary-tangent gradient-like field with strictly nonzero dg at every ambient noncritical point is impossible at a tangential critical point of either physical-end restriction: tangency removes the normal derivative, while the tangential derivative vanishes there. `OriginalMorseData` permits exactly these points. Therefore a native analogue of the boundaryless global strip field must not be demanded from that data alone.

## Exact reference consumer and missing producer

The reference SC consumer is `BlockConfig.simplyConnected_level`, in `Topology/Morse/Handle/Middle/Cancellation.lean:953`. Its actual header is:

```lean
-- In its section: [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
--                 [SigmaCompactSpace M]
theorem simplyConnected_level
    (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) :
    SimplyConnectedSpace (f ⁻¹' {B.c})
```

This is not a theorem about an opaque topological handle decomposition. Its proof uses actual gradient-strip regular-level flow transport, sphere-complement comparisons, and level push-off. `Geometry/MiddleLevels.lean:1025`'s `simplyConnected_level_of_diff` still requires a true gradient strip and SC of a concrete punctured level. `Configuration/MiddleSard.lean:406`'s `BlockConfig` requires a real finite critical set, global `GradientLikeStrip`, all indices at least ℓ, common index-ℓ and index-(ℓ+1) heights, separation of higher indices, and an actual common chart-free regular band. The structure itself has no Boundaryless field, but its consumer and gradient constructions require that instance.

The nearest reference finite producer is `Topology/Morse/Handle/LowHandles.lean:215`, `exists_index_in_middle`. In addition to Boundaryless/IsManifold/T2/SigmaCompact, it takes a compact MorseStrip, self-indexing, prior absence of extremal indices, SC of the ACTUAL compact strip, and SC of BOTH ACTUAL endpoint levels. It returns a changed Morse function with `ModifiedWithin`, a true Morse strip, self-indexing and `2 ≤ index ∧ index+2 ≤ n`. None of those strip/level SC inputs may be replaced by SC of original W. It cannot be instantiated on arbitrary original g-sublevels or on their open native interior.

The named canonical `Poincare4D/Freedman/Proper/` source family supplies actual proper end equivalences, original W, and product consumers. The inspected reference Morse/Handle source family supplies compact boundaryless handle normalization. Neither inspected family supplies a same-original proper relative 2/3-handle presentation with marked collared faces. This is a precise source/API finding, not a claim about every unexamined file.

The true missing producer for the eventual proper block route must construct an actual collared compact triad in SAME W after the end improvements, with literal lower/upper/side faces and vertical side product, actual inclusion maps, the required inclusion-induced π1 information, and a finite relative 2/3-handle presentation preserving those marked faces. A returned `BlockConfig` or a returned list of successful SC steps cannot substitute for producing that geometry. The subsequent working-middle consumer may use a finite actual index-two sequence with a genuinely supplied SC lower level; no such sequence/SC seed is currently a field of R.

An additional type obstruction is material: a relative-bottom height constant on the whole noncompact original physical end cannot have all sublevels compact. Thus it cannot simply be installed as `OriginalMorseData.function` while retaining that structure's `sublevels` field. A genuine relative handle presentation needs its own actual compact-piece/support control and comparison to the fixed original W. The existing native local SC theorem remains a valid conditional original-g crossing theorem; it does not itself provide that new relative presentation or comparison.

The primary proper-block construction is distinct from the original all-strata exhaustion: [Freedman pp.443–446](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=87) first modifies actual chunks with relative collars/slabs and arranges the required end-inclusion information before using 2/3 handlebody structures. This work does not formalize that construction or Lemma 10.1.

## Immediate bounded next producer, after the assigned filled hull

Root owns the filled compact hull; DS113 supplies its frontier/crossing input. The new endpoint theorem here gives the physical-end surjectivity input for every retained nonprecompact OPEN complement component. Identification with compact components of a CLOSED regular tail and collar preservation are still separate obligations.

The next genuine missing step is end-component INJECTIVITY by finite actual 1-handle exchanges, not more loop controls or another local SC wrapper. Its minimum topological postcondition can be stated entirely with existing literal types as follows; this is a proposed obligation, NOT a theorem declared here:

```lean
-- Proposed producer target; actual collared exchange construction still required.
-- W abbreviates CappedCylinder (U : Set P).
(R : OriginalRealization U) (n : ℕ) ⊢
∃ (k : ℕ) (K : Set (CappedCylinder (U : Set P))),
  n < k ∧ IsCompact K ∧ R.exhaustion n ⊆ interior K ∧
  K ⊆ R.exhaustion k ∧
  (∀ p q : P,
    bottom (U : Set P) p ∉ K → bottom (U : Set P) q ∉ K →
    JoinedIn Kᶜ (bottom (U : Set P) p) (bottom (U : Set P) q) →
    JoinedIn ((bottom (U : Set P)) ⁻¹' Kᶜ) p q) ∧
  (∀ p q : U,
    top (U : Set P) p ∉ K → top (U : Set P) q ∉ K →
    JoinedIn Kᶜ (top (U : Set P) p) (top (U : Set P) q) →
    JoinedIn ((top (U : Set P)) ⁻¹' Kᶜ) p q)
```

No group, component-isomorphism, desired path-lifting, or level-SC certificate is an INPUT to that target. To serve the subsequent smooth proper proof, its producer must return the actual finite collared arc/tube exchanges realizing K and preserve their marked faces and original control, rather than only prove this topological consequence for an arbitrary compact set. One concrete first geometry task is producing a boundary-compatible collared embedded connector between two distinct components of an actual physical-end tail lying in one ambient tail component, with its compact tube avoiding the prior protected stage. The supplied endpoint theorem and root's filled hull are prerequisites; neither proves this connector/exchange producer. No claim of new unpublished mathematics is involved: the missing work is the classical relative handle construction with the actual Lean boundary and control data.
