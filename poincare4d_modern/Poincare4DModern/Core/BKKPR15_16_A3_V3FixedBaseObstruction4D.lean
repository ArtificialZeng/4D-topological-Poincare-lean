import Poincare4DModern.Core.BKKPR15_16_A3_ScaleObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3TorusHandoff4D

/-!
# Compiled Stage 4 V3 Fixed-Base Collar-Clearance & Scale Obstructions (Helper Lane A3)

Applies the compiled fixed-base collar-clearance theorem
`stage4_fixedBase_requires_collar_clearance_A3` and scale obstructions from
`BKKPR15_16_A3_ScaleObstruction4D` directly to P1A's exact Stage 4 targets:

1. `stage4_torusPrepared_requires_collar_clearance_A3` (for `P1AStage4TorusAttachments_prepared`),
2. `stage4_v3_requires_collar_clearance_A3` (for the new V3 target `P1AStage4TorusAttachments_v3`),
3. `stage4_v3_central_hit_avoids_outerCollar_A3` (shows the fresh dual hit point `(G_W k).stage1.baseMap (D.hitBase k, 0)` avoids `range (Q.S.outerCollar l).collarMap` for ALL `l`, including `l = k`, which requires `D.hitBase k` to lie outside the closed inward annulus `e '' {1/2 ≤ ‖x‖ ≤ 1}`).

All theorems use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V3FixedBaseObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}

/-- **Direct Obstruction Corollary for `P1AStage4TorusAttachments_prepared`**:
Any inhabitant of `P1AStage4TorusAttachments_prepared` forces every retained Whitney core
point `(Q.S.whitney k).core x` (outside `Q.choosePunctures hCross hAway k`) to avoid
its own `outerCollarClosedHalf` (for `‖x‖ < 1`) and every foreign `range (Q.S.outerCollar l).collarMap`.
Neither property is certified by `P1APreparedStage3Output` + `CrossGeneric` + `BadCentral` + `BandReady`. -/
theorem stage4_torusPrepared_requires_collar_clearance_A3
    (hTorus : P1AStage4TorusAttachments_prepared)
    (Q : P1APreparedStage3Output η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (a : Q.S.κ → ℝ) (ha : ∀ k, Q.BandReady k (a k)) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes),
      (∀ k (x : ClosedD2), (∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖) →
        ‖(x : Euc 2)‖ < 1 →
        (Q.S.whitney k).core x ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → ∀ (x : ClosedD2),
        (∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖) →
        (Q.S.whitney k).core x ∉ Set.range (Q.S.outerCollar l).collarMap) := by
  obtain ⟨δ, ρ, t, A, ⟨hPieces⟩⟩ := hTorus η_fill Q hCross hAway a ha
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k) (a k) (ha k)
  let T (k : Q.S.κ) := P1ATorusChartPieces.tubing (B k) (ρ k) (t k)
  have hClear := stage4_fixedBase_requires_collar_clearance_A3 Q T A hPieces
    (fun k => (ρ k).1) a (fun _ => rfl)
  exact ⟨δ, hClear.1, hClear.2⟩

/-- **Direct Obstruction Corollary for V3 `P1AStage4TorusAttachments_v3`**:
Any inhabitant of P1A's V3 target `P1AStage4TorusAttachments_v3` forces:
1. every retained Whitney core point `(Q.S.whitney k).core x` (`‖x‖ < 1`, outside `C k`'s punctures)
   to avoid `(Q.S.outerCollar k).collarMap '' outerCollarClosedHalf`, AND
2. every retained Whitney core point `(Q.S.whitney k).core x` (outside `C k`'s punctures)
   to avoid `Set.range (Q.S.outerCollar l).collarMap` for all `l ≠ k`.

In particular, when `Q.whitneyBad k = ∅`, `Q.choosePunctures` places a single puncture at `0`
with `radiusMax 0 ≤ 1/4`, so any collision at `1/4 < ‖x‖ < 1/2` (outside `Q.inner_match`)
with own `outerCollarOuterHalf` or a foreign `outerCollar l` makes `P1AStage4TorusAttachments_v3`
unsatisfiable on `Q`! -/
theorem stage4_v3_requires_collar_clearance_A3
    (hV3 : P1AStage4TorusAttachments_v3)
    (Q : P1APreparedStage3Output η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (a : Q.S.κ → ℝ) (ha : ∀ k, Q.BandReady k (a k)) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes),
      (∀ k (x : ClosedD2), (∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖) →
        ‖(x : Euc 2)‖ < 1 →
        (Q.S.whitney k).core x ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      (∀ k l, k ≠ l → ∀ (x : ClosedD2),
        (∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖) →
        (Q.S.whitney k).core x ∉ Set.range (Q.S.outerCollar l).collarMap) := by
  obtain ⟨δ, ρ, t, A, ⟨hPieces⟩, _⟩ := hV3 η_fill Q hCross hAway a ha
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k) (a k) (ha k)
  let T (k : Q.S.κ) := P1ATorusChartPieces.tubing (B k) (ρ k) (t k)
  have hClear := stage4_fixedBase_requires_collar_clearance_A3 Q T A hPieces
    (fun k => (ρ k).1) a (fun _ => rfl)
  exact ⟨δ, hClear.1, hClear.2⟩

/-- **Fresh Dual Hit Point Avoids All Outer Collars (`stage4_v3_freshDual_hit_avoids_collars_A3`)**:
For any V3 fresh dual datum `D : P1AStage4FreshDualData Q.toOG G_W`, the root hit point
`(G_W k).stage1.baseMap (euc2ProdToEuc4 (D.hitBase k, 0))` avoids `Set.range (Q.S.outerCollar l).collarMap`
for EVERY `l : Q.S.κ` (including `l = k`), and in particular cannot lie in the `Q.inner_match`
annulus `{1/2 ≤ ‖x‖ ≤ 1}`! -/
theorem stage4_v3_freshDual_hit_avoids_collars_A3
    (Q : P1APreparedStage3Output η_fill P)
    (G_W : ∀ k : Q.toOG.κ, SmoothModelHeight2Grope4D (Q.toOG.b_W k))
    (D : P1AStage4FreshDualData Q.toOG G_W) (k l : Q.S.κ) :
    (G_W k).stage1.baseMap (euc2ProdToEuc4 (D.hitBase k, 0)) ∉
      Set.range (Q.S.outerCollar l).collarMap := by
  rw [D.hit_eq k]
  have hmem : (D.dual k).core (D.hitSphere k) ∈ Set.range (D.dual k).framing :=
    (D.dual k).range_core_subset ⟨D.hitSphere k, rfl⟩
  by_cases hkl : k = l
  · subst hkl
    exact Set.disjoint_left.mp (D.dual_protected_collar_clear k) hmem
  · exact Set.disjoint_left.mp (D.foreign_collar_clear k l hkl) hmem

end V3FixedBaseObstruction

#print axioms stage4_torusPrepared_requires_collar_clearance_A3
#print axioms stage4_v3_requires_collar_clearance_A3
#print axioms stage4_v3_freshDual_hit_avoids_collars_A3

end Poincare4DModern.Core
