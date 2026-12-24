import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney01_ParabolaExcision4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 06 — reducing the `excision` field of a smooth collar to a Euclidean homeomorphism

`P1APreparedStage3Output_piece` requires a smooth regular collar extension `collarExt k` with
`collarExt k (handleToEuc4 p) = collarMap p` (`collarExt_eq`), and the `excision` field for
`B k = collarMap '' outerCollarClosedHalf`. Boost's excision mover works on the PL model obstacle
`boostAnnulusObstacle λ` (`λ ≥ 4`).

Two creases prevent a direct use with a smooth collar:
- the PL sheets have a crease (`max 0 (λ s)`) at the two corners (Module 01);
- Boost's parabola box `boostParabBox` is cut out by `x₁² + |x₂|`, so its faces are creased along
  `x₂ = 0`, at the Whitney corners. A local diffeomorphism cannot carry the smooth faces of
  `outerCollarClosedHalf` onto creased faces. So `collarMap '' closedHalf = Φ '' boostParabBox`
  cannot hold for a smooth collar either, and composing with Module 01's
  `swarmW01AnnulusToParab` does not help.

This module makes the remaining problem **purely Euclidean**.
- `SwarmW06SmoothingHomeo δ λ Z` (a `Prop`): a self-homeomorphism `g` of `boostAnnulusOpen δ` that
  preserves `boostAnnulusBox` setwise and carries the PL obstacle exactly onto a model set `Z`.
- `swarmW06Excision_of_smoothCollar` and its piece form `swarmW06PieceExcision_of_smoothCollar`
  build the excision from four inputs:
  - a collar extension `E k` that is an open embedding on `boostAnnulusOpen (δ k)` and agrees with
    the collar on the closed half (for the piece this is `collarExt_eq` with `E := collarExt`);
  - a clean collar: `E k y ∈ obstacle ↔ y ∈ Z k` on the open domain;
  - `SwarmW06SmoothingHomeo (δ k) (λ k) (Z k)`;
  - local finiteness, pairwise disjointness and smallness of the open collar images.
  Only images are compared, so `E k` may be `C^∞` while `Ψ k := E k ∘ g k` is only a
  homeomorphism.
- `swarmW06SmoothingHomeo_refl`: the trivial case `Z = boostAnnulusObstacle λ` (`g = id`). It
  shows the interface is not vacuous; it is not a smoothing.

**Not constructed here:** the explicit `g` for a *smooth* model set `Z`, i.e. for the obstacle
preimage of an actual smooth collar. `Z` is fixed only once Module 04's collar construction is
fixed, and no smooth collar is built yet.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: the Euclidean smoothing obligation -/

section Euclidean

/-- **The Euclidean smoothing obligation for one collar.** A self-homeomorphism of the open
collar domain that preserves the closed collar box setwise and carries Boost's PL obstacle exactly
onto the model set `Z`. -/
def SwarmW06SmoothingHomeo (δ lam : ℝ) (Z : Set Euc4) : Prop :=
  ∃ g : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ,
    (∀ x, (g x).1 ∈ boostAnnulusBox ↔ x.1 ∈ boostAnnulusBox) ∧
    (∀ x, (g x).1 ∈ Z ↔ x.1 ∈ boostAnnulusObstacle lam)

/-- The trivial case: no smoothing, `Z` is the PL obstacle itself and `g = id`. -/
theorem swarmW06SmoothingHomeo_refl (δ lam : ℝ) :
    SwarmW06SmoothingHomeo δ lam (boostAnnulusObstacle lam) :=
  ⟨Homeomorph.refl _, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Composition: a box-preserving self-homeomorphism carrying `Z` onto `Z'` transports the
obligation from `Z` to `Z'`. -/
theorem SwarmW06SmoothingHomeo.trans {δ lam : ℝ} {Z Z' : Set Euc4}
    (h : SwarmW06SmoothingHomeo δ lam Z)
    (h' : ∃ g' : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ,
      (∀ x, (g' x).1 ∈ boostAnnulusBox ↔ x.1 ∈ boostAnnulusBox) ∧
      (∀ x, (g' x).1 ∈ Z' ↔ x.1 ∈ Z)) :
    SwarmW06SmoothingHomeo δ lam Z' := by
  obtain ⟨g, hgB, hgZ⟩ := h
  obtain ⟨g', hg'B, hg'Z⟩ := h'
  refine ⟨g.trans g', fun x => ?_, fun x => ?_⟩
  · change (g' (g x)).1 ∈ boostAnnulusBox ↔ _
    rw [hg'B, hgB]
  · change (g' (g x)).1 ∈ Z' ↔ _
    rw [hg'Z, hgZ]

end Euclidean

/-! ## Section 2: the excision of a smooth collar from the Euclidean obligation -/

section Reduction

variable {M : Type} [MetricSpace M] {κ : Type} {r : M → HalfLine} {η_fill : ControlRadius}
  {A : Set M}

omit [MetricSpace M] in
/-- A self-homeomorphism of the open collar domain preserving a subset `S` does not change the image
of `S` under `E`. -/
lemma swarmW06_image_eq {δ : ℝ} (E : Euc4 → M) (g : boostAnnulusOpen δ ≃ₜ boostAnnulusOpen δ)
    (Ψ : Euc4 → M) (hΨ : ∀ x : boostAnnulusOpen δ, Ψ x.1 = E (g x).1)
    {S : Set Euc4} (hS : S ⊆ boostAnnulusOpen δ)
    (hgS : ∀ x : boostAnnulusOpen δ, (g x).1 ∈ S ↔ x.1 ∈ S) :
    Ψ '' S = E '' S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hΨ ⟨x, hS hx⟩
    refine ⟨(g ⟨x, hS hx⟩).1, (hgS ⟨x, hS hx⟩).mpr hx, ?_⟩
    exact h.symm
  · rintro ⟨z, hz, rfl⟩
    let x : boostAnnulusOpen δ := g.symm ⟨z, hS hz⟩
    have hgx : g x = ⟨z, hS hz⟩ := g.apply_symm_apply _
    refine ⟨x.1, (hgS x).mp (by rw [hgx]; exact hz), ?_⟩
    rw [hΨ x, hgx]

/-- **Excision of a smooth collar, reduced to the Euclidean obligation.** Let `E k` be a collar
extension that is an open embedding on the open annulus domain and agrees with `c k` on the closed
half. Let `Z k` be the exact preimage of the obstacle under `E k` there, and suppose `g k` carries the
PL obstacle onto `Z k`, preserving the box. Then the excision holds for
`B k = c k '' outerCollarClosedHalf`. -/
def swarmW06Excision_of_smoothCollar
    (c : κ → outerCollarAnnulus → M) (E : κ → Euc4 → M) (δ lam : κ → ℝ) (Z : κ → Set Euc4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1) (hlam : ∀ k, 4 ≤ lam k)
    (hOpenE : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => E k x.1))
    (hcE : ∀ k (p : outerCollarAnnulus), p ∈ outerCollarClosedHalf →
      c k p = E k (handleToEuc4 p.1))
    (hZ : ∀ k (y : Euc4), y ∈ boostAnnulusOpen (δ k) → (E k y ∈ A ↔ y ∈ Z k))
    (hg : ∀ k, SwarmW06SmoothingHomeo (δ k) (lam k) (Z k))
    (U_lf : LocallyFinite (fun k => E k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => E k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (E k '' boostAnnulusOpen (δ k))) :
    P1ARelativeCollarExcision (fun k => c k '' outerCollarClosedHalf) r η_fill A := by
  classical
  choose g hg_box hg_obs using hg
  let Ψ : κ → Euc4 → M := fun k x =>
    if hx : x ∈ boostAnnulusOpen (δ k) then E k (g k ⟨x, hx⟩).1 else E k x
  have hΨ : ∀ k (x : boostAnnulusOpen (δ k)), Ψ k x.1 = E k (g k x).1 := fun k x => by
    change (if hx : x.1 ∈ boostAnnulusOpen (δ k) then E k (g k ⟨x.1, hx⟩).1 else E k x.1) = _
    rw [dite_eq_left_of_eq_true (eq_true x.2)]
  have hΨfun : ∀ k, (fun x : boostAnnulusOpen (δ k) => Ψ k x.1) =
      (fun x : boostAnnulusOpen (δ k) => E k x.1) ∘ (g k) := fun k => funext fun x => hΨ k x
  have hImgOpen : ∀ k, Ψ k '' boostAnnulusOpen (δ k) = E k '' boostAnnulusOpen (δ k) :=
    fun k => swarmW06_image_eq (E k) (g k) (Ψ k) (hΨ k) subset_rfl (fun x => ⟨fun _ => x.2, fun _ => (g k x).2⟩)
  have hImgBox : ∀ k, Ψ k '' boostAnnulusBox = E k '' boostAnnulusBox :=
    fun k => swarmW06_image_eq (E k) (g k) (Ψ k) (hΨ k) (boostAnnulusBox_subset_open (hδ k))
      (hg_box k)
  refine swarmW01Excision_of_annulusChartsSetEq c Ψ δ lam hδ hδ' hlam (fun k => ?_) (fun k => ?_)
    (by simpa only [hImgOpen] using U_lf) (by simpa only [hImgOpen] using U_pw)
    (fun k => by rw [hImgOpen k]; exact small k) (fun k x hx => ?_)
  · rw [hΨfun k]
    exact (hOpenE k).comp (g k).isOpenEmbedding
  · rw [hImgBox k, ← swarmW01_handleToEuc4_closedHalf, Set.image_image]
    exact Set.image_congr fun p hp => hcE k p hp
  · rw [hΨ k ⟨x, hx⟩, hZ k _ (g k ⟨x, hx⟩).2]
    exact hg_obs k ⟨x, hx⟩

end Reduction

/-! ## Section 3: the literal piece field -/

section PieceField

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- **The literal `excision` field of `P1APreparedStage3Output_piece` for smooth collars.** With
`E := collarExt`, the agreement hypothesis is exactly the piece's `collarExt_eq`. What remains:
- the open-embedding property of `E k` on a thin annulus domain;
- the clean-collar preimage `Z k` of the obstacle;
- the Euclidean `SwarmW06SmoothingHomeo`;
- the local finiteness, disjointness and smallness of the open images. -/
def swarmW06PieceExcision_of_smoothCollar (S : Stage3CleanDualOutput P δ_3)
    (E : S.κ → Euc4 → M) (δ lam : S.κ → ℝ) (Z : S.κ → Set Euc4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1) (hlam : ∀ k, 4 ≤ lam k)
    (hOpenE : ∀ k, IsOpenEmbedding (fun x : boostAnnulusOpen (δ k) => E k x.1))
    (hcE : ∀ k (p : outerCollarAnnulus), E k (handleToEuc4 p.1) = (S.outerCollar k).collarMap p)
    (hZ : ∀ k (y : Euc4), y ∈ boostAnnulusOpen (δ k) →
      (E k y ∈ stage3WhitneyObstacle P S.F' ↔ y ∈ Z k))
    (hg : ∀ k, SwarmW06SmoothingHomeo (δ k) (lam k) (Z k))
    (U_lf : LocallyFinite (fun k => E k '' boostAnnulusOpen (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => E k '' boostAnnulusOpen (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (E k '' boostAnnulusOpen (δ k))) :
    P1ARelativeCollarExcision (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r
      η_fill (stage3WhitneyObstacle P S.F') :=
  swarmW06Excision_of_smoothCollar (fun k => (S.outerCollar k).collarMap) E δ lam Z
    hδ hδ' hlam hOpenE (fun k p _ => (hcE k p).symm) hZ hg U_lf U_pw small

end PieceField

#print axioms swarmW06SmoothingHomeo_refl
#print axioms SwarmW06SmoothingHomeo.trans
#print axioms swarmW06_image_eq
#print axioms swarmW06Excision_of_smoothCollar
#print axioms swarmW06PieceExcision_of_smoothCollar

end Poincare4DModern.Core
