# Parameter-preserving sphere straightening and global puncture chart

Verified module: `formal435/Poincare4D/FlatSphereStraightening.lean`.

The final theorem `exists_global_puncture_chart_of_flat_four_cell` assumes an
actual whole-Euclidean open embedding `phi : R4 -> S4` and a nowhere-dense set
`K`. It constructs an actual point `q` and an actual whole-space open embedding
`psi : R4 -> S4` satisfying all of:

- `range psi = complement {q}`;
- `psi '' closedBall 0 1 = phi '' closedBall 0 1`;
- `q` avoids both `K` and the given closed cell;
- `K` is contained in `range psi`.

Compactness of `K` is not needed for this chart theorem. It can be imposed
separately when applying the previously proved retained-expansion theorem.

## Actual construction

1. `exists_two_cell_straightening` strengthens the explicit construction in the
   reference library's `twisted_sphere_homeomorph`. It corrects the second
   cell's boundary coordinates by the proved Alexander extension, pastes the
   two closed-cell maps, proves continuity and bijectivity, and returns the
   pointwise formula `H (e0 d) = lowerHemisphere d` on the entire first cell.
2. For the given `phi`, the constructed flat height collar and Brown's
   height-collar Schoenflies theorem produce the complementary cell. The first
   cell is the exact restriction of the supplied `phi`. Thus the resulting
   ambient homeomorphism preserves the original full closed-ball parameters,
   rather than merely returning an unidentified sphere homeomorphism.
3. `roundPunctureChart` is a scaled actual stereographic chart. Its inverse
   projection formula proves that its unit closed ball is precisely the round
   lower hemisphere and that its range is the complement of the north pole.
4. A whole Euclidean chart inside the open upper hemisphere is used with the
   already proved supported compression move to move the prospective puncture
   off `K`. The move fixes the entire lower hemisphere. Composing with the
   straightening produces the stated global chart without changing the cell.

The actual boundary image is also preserved: the parameter-preserving
straightening theorem returns it explicitly, and the final global chart has
the same boundary image as `phi` by the ambient-frontier identity in
`FlatCellTopology.frontier_chart_closedBall`.

## Scope and audit

The ambient source is explicitly the **already standard S4**. The proof does
not identify an unknown four-manifold with S4, assume an arbitrary four-
dimensional annulus or stable theorem, assume a global extension, or assume the
existence of the requested global chart. It applies to actual full-space flat
charts, not an unformalized general literature notion of a tame cell.

This closes the compatibility gap needed to apply `RetainedExpansion` to an
arbitrary given actual flat outer cell and a compact nowhere-dense obstacle.
An inner cell can subsequently be selected in the returned common global
chart; no previously prescribed arbitrary inner-cell parameterization is
claimed to be retained.

Lean 4.35.0-rc3 builds the module with zero warnings. All nine declarations in
`research/FlatSphereStraighteningAxiomAudit.lean` report exactly the three
standard axioms `propext`, `Classical.choice`, and `Quot.sound`. See
`verification.json` for the verified source hash and commands.
