import Poincare4DModern.Core.BKKPR15_16Stage4PieceV3Handoff4D

/-! A necessary clearance condition for the current fixed-profile
prepared Stage-4 residual. Normal thinning is identically the original
full framing on a band actually larger than the protected inward annulus.
This extra band is not automatically separated from other Whitney
bands by the Q fields which only mention other collars. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- Identity starts already at norm (1+2a)/4, strictly below 1/2
when a<1/2, independently of the positive thinning scale. -/
theorem preparedThinMap_fixed_extended_band_v3 (ρ a : ℝ) (ha : a<1/2)
    (p : StandardHandle) (hp : (1+2*a)/4≤‖(p.1:Euc2)‖) :
    preparedThinMap ρ a (handleToEuc4 p)=handleToEuc4 p := by
  have h : ((1+2*a)/2:ℝ)≤2*‖(p.1:Euc2)‖ := by linarith
  unfold handleToEuc4
  have heq (x v : Euc2) : preparedThinMap ρ a (euc2ProdToEuc4 (x,v)) =
      euc2ProdToEuc4 (x,thinNormalScale ρ (2*a) (2*‖x‖) • v) := by
    simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv,
      thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]
  rw [heq,thinNormalScale_eq_one (by linarith : 2*a<1) h,one_smul]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Any inhabitant of the current Stage-4 piece residual forces every
original full-width retained band point to be disjoint from every
other full-width retained band's image. Here 'retained' means outside
all radiusMax holes, so no choice of smaller radii or thinning widths
can remove this possible collision. This is a necessary-condition
theorem; it does not claim a complete counterexample Q. -/
theorem stage4_piece_requires_extended_band_pairwise_v3
    (hTorus : P1AStage4TorusAttachments_piece)
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    Pairwise (fun k l => Disjoint
      ((Q.S.whitney k).framing '' {p : StandardHandle |
        (1+2*Q.bandStart k)/4≤‖(p.1:Euc2)‖ ∧
        ∀ j : Fin (C k).g, (C k).radiusMax j≤‖(p.1:Euc2)-(C k).u j‖})
      ((Q.S.whitney l).framing '' {p : StandardHandle |
        (1+2*Q.bandStart l)/4≤‖(p.1:Euc2)‖ ∧
        ∀ j : Fin (C l).g, (C l).radiusMax j≤‖(p.1:Euc2)-(C l).u j‖})) := by
  obtain ⟨δ,ρ,t,A,⟨hPieces⟩, _⟩ := hTorus η_fill Q hCross hAway
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let B (k : Q.S.κ) := (C k).baseFamily (δ k)
  let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B k) (ρ k) (t k)
  have hMem (k : Q.S.κ) (p : StandardHandle)
      (hp : (1+2*Q.bandStart k)/4≤‖(p.1:Euc2)‖)
      (hret : ∀ j : Fin (C k).g, (C k).radiusMax j≤‖(p.1:Euc2)-(C k).u j‖) :
      (Q.S.whitney k).framing p ∈ (A k).grope.bodyCarrier := by
    have hRet : ∀ j : Fin (T k).g, (T k).δ j≤‖(p.1:Euc2)-(T k).u j‖ := by
      intro j
      exact ((δ k).2 j).2.trans (hret j)
    have hEq : (T k).F (handleToEuc4 p)=(Q.S.whitney k).framing p := by
      change (Q.S.whitney k).extMap (preparedThinMap (ρ k).1 (Q.bandStart k) (handleToEuc4 p))=_
      rw [preparedThinMap_fixed_extended_band_v3 (ρ k).1 (Q.bandStart k)
        (Q.bandStart_lt_half k) p hp]
      exact (Q.S.whitney k).extMap_eq p
    have hRoot : (Q.S.whitney k).framing p ∈ (T k).stage.toThickened.thickening := by
      rw [(T k).stage_thickening_eq]
      exact Or.inl ⟨_,⟨p,hRet,rfl⟩,hEq⟩
    exact Or.inl (Or.inl hRoot)
  dsimp only
  intro k l hkl
  apply disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
  refine disjoint_left.mp (hPieces.bodyPairwise hkl) (hMem k p hp.1 hp.2) ?_
  rw [← heq]
  exact hMem l q hq.1 hq.2

#print axioms preparedThinMap_fixed_extended_band_v3
#print axioms stage4_piece_requires_extended_band_pairwise_v3
end Poincare4DModern.Core
