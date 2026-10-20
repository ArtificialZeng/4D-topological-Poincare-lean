# CX-CLAUDE-TARGET-WINDOW-PRODUCT: exact proposed contract

Status: root approved this specification in `ROOT-APPROVAL.md`. The approved realization/endpoint/outer checkpoint is now implemented in the four `source/ActualTargetWindow*.lean` modules; see `READY.md` and actual author receipts. The full product is typed as `FullProductExists` and remains OPEN. No cell filling, E2, or boundary psi is proved. No Claude file was changed. The code below records the original contract; current compiled declarations are authoritative.

## Frozen provenance and scope

Read-only author worktree was at `305ef5d0bdee6ec933ec33d17439aaebcf75f558` (handoff). The concrete target prerequisites are:

- `3efa6fc70`, receipt 65: `ActualBoundaryPsiTorusChart{Page,Mid,Quad,Floor,Band,Surf}.lean`.
- `5944d0a0c`, receipt 66: `ActualBoundaryPsiTorusMaps.lean`.
- `bb81e84c4`, receipt 67: `ActualBoundaryPsiTubeSym.lean`, `ActualBoundaryPsiWindowBand.lean`, and `ActualBoundaryPsiSigmaPage.lean`.
- Latest design: `E2-SOURCE-CHART-DESIGN.md`; independent target-product permission: handoff `305ef5d0b`, final section. This refines the older step 6 in `E2-TORUS-ROUTE.md`.

Only directly needed target and consumer definitions were followed. Current source-chart, source-isotopy, and monodromy work stays with Claude.

## Existing types, and the missing literal target

Existing `TorusCore.Tor` is `AddCircle 1 × AddCircle 1`; `π z` is its real/imaginary quotient map. Existing

```lean
floorPage : Set ℂ := {q | ‖q‖ ≤ 8 ∧ 1 / 32 ≤ ‖q - 1‖ ∧ 1 / 32 ≤ ‖q + 1‖}
pagePart : Set (ℝ × ℂ) := {thF'} ×ˢ floorPage
floorSurf (c : Bool) : Set (ℝ × ℂ) := pagePart ∪ bandPt c '' Bpar
torSurf : Set Tor := π '' Lpage ∪ π '' Lband
floorSurfHomeo (c : Bool) : floorSurf c ≃ₜ torSurf
```

Here `thF' = 2π - 1/4`, `Bpar = {p | sI ≤ p.1 ∧ p.1 ≤ sIII ∧ ‖p.2‖ = 2}`, and
`bandPt c p = (bandLev p, 4 * bconj c (tubeChart ((p.1 : Real.Angle), p.2)).2)`.
Thus `floorSurf` includes the entire lateral surface of tube A, not just the flat pants. The target model is proved to be the complement of the open corner disk of radius `1/40` (`torSurf_eq`, receipt 66).

The named compiled modules do **not** define `W_tgt`, a coordinate realization in `BoundarySphere 1`, or a product homeomorphism. `ActualBoundaryPsiTorusChartSurf` explicitly excludes that actual-boundary identification. A literal new set is therefore required; using `range Φ` would assume the conclusion.

The following target is the closed cylinder in the short unwrapped window, with the **relative interior of the actual corrected coface removed**, retaining its lateral surface. It uses the original `target` map, not an assumed hook model. Normal gauge `false` is only a fixed parametrization of the same full disk image.

## Literal Lean contract

Proposed imports are `ActualBoundaryPsiTubeSym`, `ActualBoundaryPsiTorusMaps`, and `ActualBoundaryPsiWindowBand`. All names below are new and allocated to this Codex scope. This is an existence obligation, not a structure supplied as an input.

```lean
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowProduct

open Complex Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualBoundaryPsi.TorusCore

/-- Unwrapped actual target-window exterior, including all boundary seams. -/
def targetWindowCoord (s : Bool) : Set (ℝ × ℂ) :=
  {x | x.1 ∈ Icc thF' (2 * Real.pi + 1 / 4) ∧ ‖x.2‖ ≤ 8 ∧
    ¬ ∃ a : Parameters, ‖(a.2 : ℂ)‖ < 2 ∧
      ((target s true false a).1 : ℂ) = x.2 ∧
      ((target s true false a).2 : ℂ) =
        GlobalSelfPlumbing.normalRadius • ((Circle.exp x.1 : Circle) : ℂ)}

/-- The target symmetry in the short unwrapped window. -/
def windowR (s : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  (4 * Real.pi - x.1, bconj (xor s true) Complex.I * x.2)

/-- The quarter rotation restricted to the existing torus surface. -/
def rhoSurf (s : Bool) (m : torSurf) : torSurf :=
  ⟨qrotTor (xor s true) (m : Tor), by
    exact (qrotTor_torSurf (xor s true)).subset
      (mem_image_of_mem (qrotTor (xor s true)) m.property)⟩

/-- Exact missing producer. This definition alone proves no geometry. -/
def TargetWindowProduct (s : Bool) : Prop :=
  ∃ Φ : (torSurf × unitInterval) ≃ₜ targetWindowCoord s,
    (∀ m : torSurf,
      (Φ (m, 0) : ℝ × ℂ) =
        ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ)) ∧
    (∀ m : torSurf,
      (Φ (m, 1) : ℝ × ℂ) =
        windowR s
          ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ)) ∧
    (∀ f : floorSurf (xor s true), ‖(f : ℝ × ℂ).2‖ = 8 →
      ∀ t : unitInterval,
        (Φ (floorSurfHomeo (xor s true) f, t) : ℝ × ℂ) =
          (thF' + (t : ℝ) / 2, (f : ℝ × ℂ).2))

-- Desired theorem, NOT implemented or assumed:
-- theorem exists_targetWindowProduct (s : Bool) : TargetWindowProduct s := ...

end Poincare4D.ActualBoundaryPsi.TargetWindowProduct
```

The boolean in `rhoSurf` is fixed by the requested outer marking. On the outer ring, `Θ(q) = π((5q)⁻¹)`. `windowR` multiplies the base by `bconj (xor s true) I`. Consequently the quarter rotation must multiply the torus lift by the **same** factor to make `R Θ⁻¹ ρ` return the original outer base `q`: it is `qrotTor (xor s true)`, i.e. `-i` for `s=false`, `+i` for `s=true`. The design's bare symbol `ρ` does not itself fix this bit. Root should approve this explicit choice against the later monodromy consumer; choosing the opposite quarter turn violates the stated outer-linear marking.

## Relation to the actual `BoundarySphere 1` consumer

For `x : targetWindowCoord s`, its actual point is uniquely specified by

```lean
((J x : BoundarySphere 1).val.1 : ℂ) = (x : ℝ × ℂ).2
((J x : BoundarySphere 1).val.2 : ℂ) =
  GlobalSelfPlumbing.normalRadius •
    ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ)
```

Here `J` is to be **constructed**, using the existing `CompactHandle 1` disk product, the `‖q‖ ≤ 8` clause, and the normal-circle boundary clause. The literal actual subset is

```lean
def targetWindowActual (s : Bool) : Set (BoundarySphere 1) :=
  {y | (∃ θ ∈ Icc thF' (2 * Real.pi + 1 / 4),
      ((y.val.2 : ℂ)) = GlobalSelfPlumbing.normalRadius •
        ((Circle.exp θ : Circle) : ℂ)) ∧
    ¬ ∃ a : Parameters, ‖(a.2 : ℂ)‖ < 2 ∧ y.val = target s true false a}
```

The interface checkpoint must prove that `J` is a homeomorphism onto `targetWindowActual s`, not merely a continuous map into the ambient sphere. The angle interval has length `1/2 < 2π`, so no periodic endpoint quotient is intended. Composing `Φ` with `J` gives the desired product into the literal actual window. The outer equation then lands in the existing `parentOuter (outerParam θ hq)` at `θ = thF' + t/2`.

The current downstream window construction is still design-level: `windowCol (p,t) ↦ Φ(A_t p,t)` (latest source design), followed by actual realization `J`. `windowCol` itself has continuity/injectivity/closed-embedding results; its image has not yet been identified with the literal source complement. Neither that source-image equality nor the source chart/isotopy is part of this target-product contract.

## Supplied geometry versus genuinely missing producers

Supplied, from actual named source:

1. A continuous bijective chart `floorSurfHomeo`, with exact page and band formulas, hole seam formulas, and the compactness/injectivity proofs (receipt 65). These are 2D maps of the **floor surface**, not maps of the eight 3D-cell half-faces.
2. A genuine torus quarter-turn `qrotTor`, its preservation of `torSurf`, and the corner-disk description (receipt 66).
3. `tubeChart_sym` for the complete floor-band parameter interval, keeping the cross-section parameter and reversing the core parameter (receipt 67). It supplies the local ceiling-band formula; it does not yet prove a global ceiling-subtype homeomorphism or a product.
4. `windowCol_zero_coface` and `windowCol_one_coface` identify source endpoints with the original small coface at the same `(u,z)` (receipt 67). They are consumer seam data and do not produce target cells.
5. `norm_target_base ≤ 2`, actual target continuity/injectivity/closed embedding, and the actual target's normal/base formulas are already available. They keep the coface off the `‖q‖=8` outer cylinder.

Missing, without introducing any of these as hypotheses of the final theorem:

1. The literal target subtype above and its actual-boundary realization `J`; floor/ceiling inclusion and exact actual image identifications.
2. An actual four-cell decomposition of that target complement, including the meridian-disk/crosscut equations, full cover, all intersections, and the groove-filling homeomorphisms in `tubeChart` coordinates. None is a theorem in the named target receipt files.
3. Eight compatible face maps and genuine 3-ball/cell maps with their boundary restrictions, followed by a pasted **bijective** global map. Receipt 65's four middle-page Schoenflies pieces do not supply these higher-dimensional maps.
4. Exact endpoint and outer marking compatibility for the pasted global homeomorphism. A generic 3-ball extension alone does not discharge these marked equations.

The route mentions `ClosedBall.alexander_trick`; the latest handoff names `sphereRadialHomeomorph`. This extraction did not audit those library APIs, because no actual target cell or boundary sphere map has yet been supplied to either theorem.

## Smallest precise next proof checkpoint

Approve the literal target and the `rhoSurf` sign first. Then implement only the coordinate/actual-boundary realization and marked endpoint inclusion checkpoint:

- construct `J : targetWindowCoord s ≃ₜ targetWindowActual s` with the two displayed coordinate equations;
- prove every `f : floorSurf (xor s true)` belongs to `targetWindowCoord s`, and so does `windowR s f`;
- prove `‖f.2‖=8` forces `f.1=thF'`, and prove the endpoint equation
  `windowR s ((floorSurfHomeo c).symm (rhoSurf s (floorSurfHomeo c f))) = (2π+1/4,f.2)` on that outer circle;
- identify the page and band parts of both endpoints with the original actual `target`/`parentOuter` maps.

These are precise prerequisite lemmas, not closure of the product task. Once they compile, the first substantial geometric checkpoint is a **single specified quadrant cell** with a proof that its actual boundary is the prescribed six-face sphere and a marked ball homeomorphism; an unconstrained abstract ball existence statement is insufficient. The exact cell inequalities must be written before dispatching its proof.
