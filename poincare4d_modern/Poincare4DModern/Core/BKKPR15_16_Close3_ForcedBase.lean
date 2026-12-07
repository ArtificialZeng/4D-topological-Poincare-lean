import Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossBaseThinning4D

/-!
# Fixed-profile base obstruction for the frozen Stage 4 piece interface

The positive thinning parameter does not remove the full transition band.
Even the limiting width at parameter zero (used only as a lower bound,
not as an admissible chart) can force collisions. The carrier below uses
the maximum puncture radii, so it survives *every* admissible choice of
puncture sizes and positive normal scales.

This is a necessary-condition audit, not a claim of a full counterexample
to the universal Stage 4 proposition.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The zero-scale limiting width is a lower bound for every positive scale. -/
theorem close3_thinNormalScale_zero_le (ρ a s : ℝ) (hρ : 0 ≤ ρ) :
    thinNormalScale 0 a s ≤ thinNormalScale ρ a s := by
  unfold thinNormalScale
  have h := Real.smoothTransition.le_one ((s-a)/((1-a)/2))
  nlinarith only [mul_nonneg hρ (sub_nonneg.mpr h)]

theorem close3_thinNormalScale_zero_nonneg (a s : ℝ) :
    0 ≤ thinNormalScale 0 a s :=
  (thinNormalScale_bounds (by norm_num : (0:ℝ) ≤ 1) s).1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}

/-- The unavoidable carrier, independent of the existential choices in
`P1AStage4TorusAttachments_piece`. -/
def P1APunctureChoice_piece.close3ForcedBase (C : P1APunctureChoice_piece Q k) : Set M :=
  (Q.S.whitney k).framing '' {p : StandardHandle |
    (∀ j, C.radiusMax j ≤ ‖(p.1:Euc2) - C.u j‖) ∧
    ‖(p.2:Euc2)‖ ≤ thinNormalScale 0 (2 * Q.bandStart k) (2 * ‖(p.1:Euc2)‖)}

/-- The limiting carrier is contained in the actual retained base for
every allowed width and puncture size on the fixed profile. -/
theorem P1APunctureChoice_piece.close3ForcedBase_sub
    (C : P1APunctureChoice_piece Q k) (δ : C.Sizes)
    (B : P1ABaseFamily_piece C δ (Q.bandStart k)) (ρ : B.Thinning) :
    C.close3ForcedBase ⊆
      B.F ρ '' (handleToEuc4 '' {p : StandardHandle |
        ∀ j, δ.1 j ≤ ‖(p.1:Euc2) - C.u j‖}) := by
  rintro y ⟨p, ⟨hp, hw⟩, rfl⟩
  let s := thinNormalScale ρ.1 (2 * Q.bandStart k) (2 * ‖(p.1:Euc2)‖)
  have hρ1 : ρ.1 ≤ 1 := ρ.2.2.trans B.ρmax_le
  have hs : 0 < s := ρ.2.1.trans_le (thinNormalScale_bounds hρ1 _).1
  have hv : ‖(p.2:Euc2)‖ ≤ s :=
    hw.trans (close3_thinNormalScale_zero_le ρ.1 _ _ ρ.2.1.le)
  let q : StandardHandle := (p.1, ⟨s⁻¹ • (p.2:Euc2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact (inv_mul_le_one₀ hs).mpr hv⟩)
  refine ⟨handleToEuc4 q, ⟨q, fun j => ((δ.2 j).2).trans (hp j), rfl⟩, ?_⟩
  have hthin : preparedThinMap ρ.1 (Q.bandStart k) (handleToEuc4 q) =
      handleToEuc4 p := by
    change preparedThinMap ρ.1 (Q.bandStart k)
      (euc2ProdToEuc4 ((p.1:Euc2), s⁻¹ • (p.2:Euc2))) = _
    rw [preparedThinMap_product_eq_v3]
    change euc2ProdToEuc4 ((p.1:Euc2), s • (s⁻¹ • (p.2:Euc2))) =
      euc2ProdToEuc4 ((p.1:Euc2), (p.2:Euc2))
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  change (Q.S.whitney k).extMap (preparedThinMap ρ.1 (Q.bandStart k)
    (handleToEuc4 q)) = _
  rw [hthin, (Q.S.whitney k).extMap_eq]

/-- Any private hit is retained with every allowed puncture radius, and
normal thinning fixes it. -/
theorem P1APunctureChoice_piece.close3_private_hit_forced
    (C : P1APunctureChoice_piece Q k) :
    Q.q k ∈ C.close3ForcedBase := by
  obtain ⟨x, hx⟩ := Q.q_core k
  let z : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  refine ⟨(x,z), ⟨fun j => (C.private_hit_clear x hx j).le, ?_⟩, hx⟩
  change ‖(0:Euc2)‖ ≤ _
  rw [norm_zero]
  exact close3_thinNormalScale_zero_nonneg _ _

/-- Exact obstruction: the frozen universal proposition implies that
all unavoidable carriers are pairwise disjoint for every literal input
and the literal classical choice of punctures. -/
theorem close3_piece_requires_forcedBase_pairwise
    (hTorus : P1AStage4TorusAttachments_piece)
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral) :
    Pairwise (fun k l => Disjoint
      (Q.choosePunctures hCross hAway k).close3ForcedBase
      (Q.choosePunctures hCross hAway l).close3ForcedBase) := by
  obtain ⟨δ,ρ,t,A,⟨hPieces⟩,_⟩ := hTorus η_fill Q hCross hAway
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k)
  let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B k) (ρ k) (t k)
  have hMem (k : Q.S.κ) :
      (C k).close3ForcedBase ⊆ (A k).grope.bodyCarrier := by
    intro y hy
    have hbase := (C k).close3ForcedBase_sub (δ k) (B k) (ρ k) hy
    have hRoot : y ∈ (T k).stage.toThickened.thickening := by
      rw [(T k).stage_thickening_eq]
      exact Or.inl hbase
    exact Or.inl (Or.inl hRoot)
  intro k l hkl
  exact (hPieces.bodyPairwise hkl).mono (hMem k) (hMem l)

/-- A single collision satisfying these explicit inequalities would refute
the entire frozen target, without considering torus maps, upper stages,
or the fresh dual. No existence of such a complete input is assumed here. -/
theorem close3_not_piece_of_forcedBase_collision
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    {k l : Q.S.κ} (hkl : k ≠ l)
    (hcollision : ((Q.choosePunctures hCross hAway k).close3ForcedBase ∩
      (Q.choosePunctures hCross hAway l).close3ForcedBase).Nonempty) :
    ¬ P1AStage4TorusAttachments_piece := by
  intro ht
  obtain ⟨y,hyk,hyl⟩ := hcollision
  exact disjoint_left.mp (close3_piece_requires_forcedBase_pairwise ht Q hCross hAway hkl) hyk hyl

/-- In particular a foreign private hit cannot lie in an unavoidable
carrier even if its own base parameter is in the central thinning zone. -/
theorem close3_not_piece_of_foreign_private_hit
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    {k l : Q.S.κ} (hkl : k ≠ l)
    (hhit : Q.q l ∈ (Q.choosePunctures hCross hAway k).close3ForcedBase) :
    ¬ P1AStage4TorusAttachments_piece :=
  close3_not_piece_of_forcedBase_collision Q hCross hAway hkl
    ⟨Q.q l, hhit, (Q.choosePunctures hCross hAway l).close3_private_hit_forced⟩

#print axioms close3_piece_requires_forcedBase_pairwise
#print axioms close3_not_piece_of_forcedBase_collision
#print axioms close3_not_piece_of_foreign_private_hit
end Poincare4DModern.Core
