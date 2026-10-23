# NEXT LEAF — the actual block's finite piecewise-smooth piece atlas (same objects)

**Consumer.** p.389 PS general position of the marked annuli. Second step: root's terminal annuli are piecewise
smooth.

**Not a success hypothesis.**
- Every field is a definitional or quotient fact about the canonical `FiniteKinkPlumbing.Space sign`.
- There is no abstract carrier.
- No smooth structure is claimed at the concave corner torus.

## Exact proposed statement (new definitions explicit)

```lean
namespace Poincare4D.ActualBlockPiecewiseSmooth
open GlobalSelfPlumbing (Plane normalRadius portRadius)

/-- Finite closed pieces: both closed tubes of every kink patch, and the outside. -/
inductive Piece (n : ℕ) | tube (k : Fin n) (side : Bool) | outside

/-- `tube k false` = `localInclusion sign k '' range (adjunctionLower …)` (first closed tube);
    `tube k true` = the image of `adjunctionCell …` (second tube); `outside` = `range (outsideInclusion sign)`. -/
def pieceSet {n} (sign : Fin n → Bool) : Piece n → Set (FiniteKinkPlumbing.Space sign)

/-- Explicit ambient coordinates: `KinkyPlumbing.closedRealization (sign k)` on tubes (lifted through
`localInclusion`); `(p.1.val, p.2.val)` on the outside. -/
def pieceChart {n} (sign : Fin n → Bool) (i : Piece n) : pieceSet sign i → Plane × Plane

def pieceAtlasTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool),
    (⋃ i, pieceSet sign i) = Set.univ ∧
    (∀ i, IsClosed (pieceSet sign i)) ∧
    (∀ i, IsClosedEmbedding (pieceChart sign i)) ∧
    -- every chart image is an explicit product of closed disks/annuli in ℂ² (smooth with CONVEX corners)
    Set.range (pieceChart sign (.outside)) = (FiniteKinkPorts.outsideBase n) ×ˢ Metric.closedBall 0 normalRadius ∧
    (∀ k side, Set.range (pieceChart sign (.tube k side)) =
        if side then KinkyPlumbing.closedTube portRadius normalRadius
        else KinkyPlumbing.closedTube normalRadius portRadius) ∧
    -- transitions on every overlap are restrictions of explicit affine isometries of ℂ²
    (∀ i j, ∃ A : (Plane × Plane) ≃ᵃⁱ[ℝ] (Plane × Plane),
      ∀ x (hi : x ∈ pieceSet sign i) (hj : x ∈ pieceSet sign j),
        pieceChart sign j ⟨x,hj⟩ = A (pieceChart sign i ⟨x,hi⟩))
```

The range equalities follow the canonical definitions (`closedTube r R := {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ r}`):
- the first tube, `adjunctionLower`, realizes onto `closedTube r R`;
- the second, `adjunctionCell`, realizes by `signedSwap` onto `closedTube R r`.

Both are taken with `r = normalRadius` and `R = portRadius`. The orientation must be checked at freeze.

## Realistic construction

- **Transitions:**
  - tube/tube within one patch: the identity (both through `closedRealization`, `closedRealization_left/right`);
  - tube/outside: the affine port maps proved in probe 002 (`(center a,0) + ·`, and `(center a,0) + signedSwap ·`);
  - different kinks, or tube/outside away from ports: the overlap is empty, which needs the overlap lemma below.
- **Overlap lemma:** `localInclusion k p = outsideInclusion q → ∃ a, p = localPorts a ∧ q = outsidePort a` (the
  adjunction quotient relation). This is the main nontrivial lemma.
- **Cover:** `FiniteKinkQuotient.inclusions_cover`, plus the patch being the union of its two tubes.
- **Closed embeddings:** `closedPlumbingHomeomorph` and the subtype inclusions.

Estimate: about 200–300 lines. Suppliers (stable435 olean sha, first 12):

| module | sha |
|---|---|
| FiniteKinkQuotient | ea7d153605da |
| KinkyPlumbing | bf5345c6a237 |
| GlobalSelfPlumbing | 2d298dfe8c3f |
| FiniteKinkPorts | 7263a012c6d0 |
| LocalPlumbingBoundary | d528f132e070 |

## Immediate follow-on (not this leaf)

For every terminal port, root's annulus `shadow T N (originalCircle i) r s` lands in each piece on finitely many
explicit closed rectangles of `loopCircle × I`, and is `ContDiffOn ℝ ⊤` there in `pieceChart`. Breakpoints come from
`max` in `firstRadius`/`graph` and the clamps of `coefficient`.

## Open after this

PS transversality and general position in dimension 4 (no Mathlib supplier), Casson moves/duals, the Kirby (c)
framing invariant, 4.3, CH and DET.

**Uncertainty.**
- The overlap lemma's exact quotient API name is not yet located.
- The tube-range orientation (`r`/`R` order) must be checked at freeze.
