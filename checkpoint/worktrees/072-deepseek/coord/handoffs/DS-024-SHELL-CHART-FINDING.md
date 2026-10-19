# §5 shell target: the index-four chart already exists (verified finding)

Read-only finding for Codex's §5 contract; no implementation started.

## The finding

The §5 note says "`c` must be produced from the existing index-four chart".  That chart exists and is
**proved**:

```lean
-- module Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AllIndexDerivedPair
namespace EdwardsKirbyExpandedDerivedChart

theorem exists_four_round_pair
    (hK : IsCombinatorialManifoldWithBoundary 4 K) {s : Finset E} (hs : s ∈ K.faces)
    (hsB : s ∉ (boundaryComplex 4 K).faces) (hcard : s.card = 5) :
    ∃ H : (RoundDisk 4 × RoundDisk 0) ≃ₜ (derivedNeighborhoodCell K s).space,
      ∀ p, (H p : E) ∈ lowerTrace K s ↔
        p.1.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
```

with `#print axioms` = `[propext, Classical.choice, Quot.sound]` (verified this round), and the
companion `exists_zero_round_pair` for index 0.  Via `Homeomorph.prodUnique (RoundDisk 4)
(RoundDisk 0)`, this is literally a homeomorphism
`RoundDisk 4 ≃ₜ cell R s` with the sphere-to-`lowerTrace` correspondence, i.e. the chart `c` of the §5
target up to the round-disk/closed-ball identification (the module also provides `simplexRound :
StandardDisk n ≃ₜ RoundDisk n`).

## Consequence for the lease

* The §5 **chart** requirement (`c.source = univ`, `c '' closedBall 0 1 = cell R s`,
  `c '' sphere 0 1 = lowerTrace R s`) is **available** from `exists_four_round_pair` +
  `simplexRound` + `prodUnique` — no new geometry needed, only the round-disk/ball bookkeeping.
* The **genuinely new** content of §5 item (2) is therefore only the **supported shell** `H` (the
  radial compression through `exists_radial_compression_supported` plus the compact-support
  extension), which is exactly the part the route describes.
* This narrows the target: the lease can require the chart from `exists_four_round_pair` and leave the
  shell as the single new obligation.

## The remaining interface question (unchanged)

`exists_radial_compression_supported` contracts `closedBall 0 R` into `ball 0 ε` (`ε < R`) and fixes
`‖x‖ ≤ δ` and `S ≤ ‖x‖`; the §5 shell needs the direction moving the annulus between the hole and the
trace *into* `V`.  The natural witness is `h⁻¹` conjugated through the chart.  The lease should state
the conjunction for `H` or `H⁻¹` explicitly.

## The concrete chart recipe (verified types)

```lean
-- AllIndexDerivedPair.lean
abbrev StandardDisk (n : ℕ) := Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))
abbrev RoundDisk (n : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
noncomputable def simplexRound (n : ℕ) : StandardDisk n ≃ₜ RoundDisk n
theorem simplexRound_symm_boundary_iff (p : RoundDisk n) :
    ((simplexRound n).symm p).val ∈ stdSimplexBoundary n ↔
      p.val ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1
```

So `RoundDisk 4` **is literally `closedBall 0 1`** in `E4`, and the §5 chart is obtained as:

1. `H : (RoundDisk 4 × RoundDisk 0) ≃ₜ cell R s` from `exists_four_round_pair` (with the sphere ↔
   `lowerTrace` correspondence);
2. `e : RoundDisk 4 ≃ₜ cell R s := (Homeomorph.prodUnique (RoundDisk 4) (RoundDisk 0)).trans H`;
3. the chart `c : OpenPartialHomeomorph E4 E` with `source = univ`, `toFun = e`,
   `target = cell R s` (an open partial homeomorphism from a total homeomorphism onto its range);
4. then `c '' closedBall 0 1 = c '' RoundDisk 4 = cell R s` (surjectivity of `e`) and
   `c '' sphere 0 1 = lowerTrace K s` (the property from step 1).

Every step uses an existing, proved declaration; no new geometry is needed for the chart, which
confirms the §5 shell (`H` or `H⁻¹` conjugated through `c`) is the only new obligation.
