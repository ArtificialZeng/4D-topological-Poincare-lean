import IdealStepTwoTarget
import WhiteheadSpanningDiskTubeCollar

/-!
# Step 3 for a path design, leaf H3: the cone over the faces of a hole and the two comparison decompositions
(frozen target)

Freedman 1982, §8 Step 3, Stages 1–3 (pp. 429–430); route `SPEC.md` §§3, 6, 8, 9 of this scope.

`lift4 (pathMap p)` is a product chart of the hole of the tube `p` over the word `e`: the hole is the image of
`{‖w‖ ≤ 2, h ∈ closedGap e}`, a bundle of convex cylinders over the angle. The edge of the disk of `(e, p)` is a
longitude of the boundary at the height `gapCentre e`.

* `lonW s φ`: the point of that longitude over the angle `φ`, in the frame of a tube with sign bit `s` (the October
  inward normal `collarNormal` of the clasp disk, of norm `2`, transported by `twistH` and `gaugeH s`).
* `holeHom s m lam`: the homothety of ratio `lam` towards the longitude at the height `m`, fibrewise over the
  angle: `(φ, h, w) ↦ (φ, m + lam (h − m), lonW s φ + lam (w − lonW s φ))`.
* `holeRay e p lam X₀ = lift4 (pathMap p) (holeHom (lastSign p) (gapCentre e) lam X₀)`: the point at ratio `lam` on
  the ray from the longitude through the point with model coordinates `X₀`.
* `faceModel e`: the model coordinates of the two end faces of the hole (`‖w‖ ≤ 2`, height an end of the gap).
* `HoleCRel P θ e p`: the decomposition `𝒢_c` — the disk of `(e, p)`, and the elements of Wh inside the closed
  hole (they lie in its two end faces).
* `HoleModRel P θ e p lam₁`: the model decomposition `𝒢_mod` — the disk of `(e, p)`, and the radial copies
  `holeRay e p lam Δ`, `0 < lam ≤ lam₁`, of the elements `Δ` of Wh in the two end faces.
* `IsHoleCQuotient`, `IsHoleModQuotient`: quotient maps of the compact core by these decompositions.

**`idealHoleConeTarget`.** For a path design `P` without empty paths, a disk family `θ` for a tolerance below the
gaps, and `p ∈ P e`:
1. `‖lonW s φ‖ = 2` and `lonW s` is continuous (for both sign bits);
2. the edge of the placed disk is the image of the longitude:
   `placedEdge p (θ e p) = lift4 (pathMap p) '' {X₀ | X₀.2.1 = gapCentre e ∧ X₀.2.2 = lonW (lastSign p) X₀.1}`;
3. the hole is convex towards the longitude: for model coordinates `X₀` of a point of the hole and `0 ≤ lam ≤ 1`
   the point `holeRay e p lam X₀` lies in the closed hole; `holeRay e p 1 X₀ = lift4 (pathMap p) X₀`;
4. there is `r₀ < 2` such that every point of the closed hole which lies in all stages is
   `lift4 (pathMap p) X₀` for some `X₀ ∈ faceModel e` with `‖X₀.2.2‖ ≤ r₀` (the elements of Wh in the closed hole
   lie in its two end faces, at a positive distance from the boundary of the tube);
5. `HoleCRel P θ e p` is an equivalence relation with closed graph; its nondegenerate classes lie in `coreU`; a
   Step 1 map followed by a disk quotient identifies related points of the core;
6. there is `Λ₀ > 1` such that for every `1 < lam₁ < Λ₀`: `HoleModRel P θ e p lam₁` is an equivalence relation
   with closed graph which contains `HoleCRel P θ e p`; its nondegenerate classes lie in `coreU`; the union of the
   closed hole and the disk is saturated (the hole alone is not: the class of the disk meets it in the edge); and
   the parametrization of the radial copies is injective: if `holeRay e p lam X₀ = holeRay e p lam' Y₀` for
   `0 < lam, lam' ≤ lam₁` and face points `X₀`, `Y₀` whose images lie in all stages, then `lam = lam'` and
   `X₀ = Y₀`;
7. quotients of the compact core by both decompositions exist (into metric spaces).

Not claimed: anything about the quotient spaces beyond their existence — in particular not that the two quotients
are homeomorphic ((C′), leaf H6), not the comparison with the Step 2 quotient ((E′), leaf H4), not a star-like
chart (leaf H8); Step 3; Theorem 8.1; standardness; DET; Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient collarNormal)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre)
open Poincare4D.ActualDesignOpenCharts (gaugeH twistH)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint)

/-- The point of the edge longitude over the angle `φ`, in the frame of a tube with sign bit `s`. -/
def lonW (s : Bool) (φ : Real.Angle) : ℂ := (gaugeH s (twistH.symm (-φ, (2 : ℂ) * collarNormal (-φ)))).2

/-- The homothety of ratio `lam` towards the edge longitude at the height `m`, fibrewise over the angle. -/
def holeHom (s : Bool) (m lam : ℝ) (X : Ambient) : Ambient :=
  (X.1, m + lam * (X.2.1 - m), lonW s X.1 + (lam : ℂ) * (X.2.2 - lonW s X.1))

/-- The point at ratio `lam` on the ray from the edge longitude through the point with model coordinates `X₀`. -/
def holeRay (e : List Bool) (p : List Step) (lam : ℝ) (X₀ : Ambient) : Ambient :=
  lift4 (pathMap p) (holeHom (lastSign p) (gapCentre e) lam X₀)

/-- The model coordinates of the two end faces of the hole over the word `e`. -/
def faceModel (e : List Bool) : Set Ambient :=
  {X₀ | ‖X₀.2.2‖ ≤ 2 ∧ (X₀.2.1 = leftEndpoint e ∨ X₀.2.1 = rightEndpoint e)}

/-- The decomposition `𝒢_c`: the disk of `(e, p)` and the elements of Wh inside the closed hole. -/
def HoleCRel (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ) (e : List Bool)
    (p : List Step) (x y : Ambient) : Prop :=
  x = y ∨ (x ∈ placedDisk p (θ e p) ∧ y ∈ placedDisk p (θ e p)) ∨
    (x ∈ closedHole e p ∧ ∀ n : ℕ, SameStagePiece P n x y)

/-- The model decomposition `𝒢_mod`: the disk of `(e, p)` and the radial copies, at the ratios `0 < lam ≤ lam₁`,
of the elements of Wh in the two end faces of the hole. -/
def HoleModRel (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ) (e : List Bool)
    (p : List Step) (lam₁ : ℝ) (x y : Ambient) : Prop :=
  x = y ∨ (x ∈ placedDisk p (θ e p) ∧ y ∈ placedDisk p (θ e p)) ∨
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ lam₁ ∧ ∃ X₀ ∈ faceModel e, ∃ Y₀ ∈ faceModel e,
      (∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) X₀) (lift4 (pathMap p) Y₀)) ∧
      x = holeRay e p lam X₀ ∧ y = holeRay e p lam Y₀

/-- A quotient map of the compact core by the decomposition `𝒢_c`. -/
def IsHoleCQuotient (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ) (e : List Bool)
    (p : List Step) {Xc : Type} [TopologicalSpace Xc] (qc : ↥coreK → Xc) : Prop :=
  Continuous qc ∧ Function.Surjective qc ∧ ∀ x y : ↥coreK, qc x = qc y ↔ HoleCRel P θ e p x y

/-- A quotient map of the compact core by the model decomposition `𝒢_mod`. -/
def IsHoleModQuotient (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ) (e : List Bool)
    (p : List Step) (lam₁ : ℝ) {Xm : Type} [TopologicalSpace Xm] (qm : ↥coreK → Xm) : Prop :=
  Continuous qm ∧ Function.Surjective qm ∧ ∀ x y : ↥coreK, qm x = qm y ↔ HoleModRel P θ e p lam₁ x y

/-- **The cone over the faces of a hole and the two comparison decompositions.** -/
def idealHoleConeTarget : Prop :=
  (∀ (s : Bool), (∀ φ : Real.Angle, ‖lonW s φ‖ = 2) ∧ Continuous (lonW s)) ∧
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (e : List Bool), ∀ p ∈ P e,
      placedEdge p (θ e p) =
        lift4 (pathMap p) '' {X₀ : Ambient | X₀.2.1 = gapCentre e ∧ X₀.2.2 = lonW (lastSign p) X₀.1} ∧
      (∀ X₀ : Ambient, ‖X₀.2.2‖ ≤ 2 → X₀.2.1 ∈ closedGap e →
        (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → holeRay e p lam X₀ ∈ closedHole e p) ∧
        holeRay e p 1 X₀ = lift4 (pathMap p) X₀) ∧
      (∃ r₀ : ℝ, r₀ < 2 ∧ ∀ X ∈ closedHole e p, (∀ n : ℕ, SameStagePiece P n X X) →
        ∃ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ ∧ X = lift4 (pathMap p) X₀) ∧
      (Equivalence (HoleCRel P θ e p) ∧ IsClosed {q : Ambient × Ambient | HoleCRel P θ e p q.1 q.2} ∧
        (∀ x y : Ambient, HoleCRel P θ e p x y → x ≠ y → x ∈ coreU ∧ y ∈ coreU) ∧
        ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
          ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
            ∀ x y : ↥coreK, HoleCRel P θ e p x y →
              α₂ (restrictPiece π coreK x) = α₂ (restrictPiece π coreK y)) ∧
      (∃ Λ₀ : ℝ, 1 < Λ₀ ∧ ∀ lam₁ : ℝ, 1 < lam₁ → lam₁ < Λ₀ →
        Equivalence (HoleModRel P θ e p lam₁) ∧
        IsClosed {q : Ambient × Ambient | HoleModRel P θ e p lam₁ q.1 q.2} ∧
        (∀ x y : Ambient, HoleCRel P θ e p x y → HoleModRel P θ e p lam₁ x y) ∧
        (∀ x y : Ambient, HoleModRel P θ e p lam₁ x y → x ≠ y → x ∈ coreU ∧ y ∈ coreU) ∧
        (∀ x y : Ambient, HoleModRel P θ e p lam₁ x y → x ∈ closedHole e p ∪ placedDisk p (θ e p) →
          y ∈ closedHole e p ∪ placedDisk p (θ e p)) ∧
        (∀ (lam lam' : ℝ), 0 < lam → lam ≤ lam₁ → 0 < lam' → lam' ≤ lam₁ →
          ∀ X₀ ∈ faceModel e, ∀ Y₀ ∈ faceModel e,
            (∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) X₀) (lift4 (pathMap p) X₀)) →
            (∀ n : ℕ, SameStagePiece P n (lift4 (pathMap p) Y₀) (lift4 (pathMap p) Y₀)) →
            holeRay e p lam X₀ = holeRay e p lam' Y₀ → lam = lam' ∧ X₀ = Y₀) ∧
        ∃ (Xm : Type) (_ : MetricSpace Xm) (qm : ↥coreK → Xm), IsHoleModQuotient P θ e p lam₁ qm) ∧
      ∃ (Xc : Type) (_ : MetricSpace Xc) (qc : ↥coreK → Xc), IsHoleCQuotient P θ e p qc

end Poincare4D.IdealDesign
