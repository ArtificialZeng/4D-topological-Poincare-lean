import Poincare4DModern.Core.BKKPR15_16_Close3B_PrivatePatch

/-!
# Control of local replacements

This verifies all piece-control clauses when the replacements stay in
pairwise-separated full charts, with open caps in the handle interiors.
The full-chart hypothesis is a genuine extra condition, not supplied by
separation of retained bases. See Close3B_FullHandleAudit.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Q : P1APreparedStage3Output_piece η P}
  {C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k}
  {δ : ∀ k : Q.S.κ, (C k).Sizes}
  (B : P1ASeparatedBaseFamilies_piece Q C δ)
  (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)

/-- The full thinned handle image is still contained in the original
Whitney framing. This holds on the deleted punctures too. -/
theorem close3b_full_image_sub_original (k : Q.S.κ) :
    (B.base k).F (ρ k) '' range handleToEuc4 ⊆ range (Q.S.whitney k).framing := by
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  let s := thinNormalScale (ρ k).1 (2 * B.a k) (2 * ‖(p.1 : Euc2)‖)
  have hs : 0 ≤ s ∧ s ≤ 1 := by
    have h := thinNormalScale_bounds ((ρ k).2.2.trans (B.base k).ρmax_le)
      (r₀ := 2 * B.a k) (2 * ‖(p.1 : Euc2)‖)
    exact ⟨(ρ k).2.1.le.trans h.1,h.2⟩
  let q : StandardHandle := (p.1,⟨s • p.2.1,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp p.2.2)⟩)
  refine ⟨q,?_⟩
  unfold P1ABaseFamily_piece.F
  rw [Function.comp_apply]
  change (Q.S.whitney k).framing q =
    (Q.S.whitney k).extMap (preparedThinMap (ρ k).1 (B.a k)
      (euc2ProdToEuc4 (p.1.1,p.2.1)))
  rw [preparedThinMap_product_eq_v3]
  exact ((Q.S.whitney k).extMap_eq q).symm

private theorem close3b_full_image_foreign (k l : Q.S.κ) (hkl : k ≠ l) :
    Disjoint ((B.base k).F (ρ k) '' range handleToEuc4)
      (range (Q.S.outerCollar l).collarMap) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).2 l hkl p

private theorem close3b_full_image_own (k : Q.S.κ) :
    Disjoint (((B.base k).F (ρ k) '' range handleToEuc4) \ range (Q.S.b_W k).map)
      ((Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨_,⟨p,rfl⟩,rfl⟩,hn⟩
  have hp : ‖(p.1 : Euc2)‖ < 1 := by
    by_contra h
    have he : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt h)
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr he⟩
    exact hn ⟨q,((B.base k).chartOK (ρ k)).2.2.2.2.2.2.1 q |>.symm⟩
  exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p hp

private theorem close3b_open_image_own (k : Q.S.κ) :
    Disjoint ((B.base k).F (ρ k) '' (handleToEuc4 '' handleInterior))
      ((Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ((B.base k).collarOK (ρ k).1 (ρ k).2.1 (ρ k).2.2).1 p
    (mem_ball_zero_iff.mp hp.1)

/-- Once the local torus and attachment geometry lies in appropriately
separated full handles, *all* literal Prop16_2 piece-control fields
follow. No scale or ambient-neighborhood hypotheses are added. -/
theorem close3b_pieceControl_of_local_support
    (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
    (A : ∀ k, Stage2BasisAttachments
      (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)
    (hPW : Pairwise (fun k l => Disjoint
      ((B.base k).F (ρ k) '' range handleToEuc4)
      ((B.base l).F (ρ l) '' range handleToEuc4)))
    (hBody : ∀ k, (A k).grope.bodyCarrier ⊆ (B.base k).F (ρ k) '' range handleToEuc4)
    (hCaps : ∀ k, (A k).grope.openCapsCarrier ⊆
      (B.base k).F (ρ k) '' (handleToEuc4 '' handleInterior)) :
    Nonempty (Prop16_2GropePieceControl Q.toOG
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A) := by
  have hCapFull (k : Q.S.κ) : (A k).grope.openCapsCarrier ⊆
      (B.base k).F (ρ k) '' range handleToEuc4 :=
    (hCaps k).trans (image_mono (image_subset_range _ _))
  have hAll (k : Q.S.κ) : (A k).grope.bodyCarrier ∪ (A k).grope.openCapsCarrier ⊆
      (B.base k).F (ρ k) '' range handleToEuc4 :=
    union_subset (hBody k) (hCapFull k)
  refine ⟨{ bodyPairwise := fun k l hkl => (hPW hkl).mono (hBody k) (hBody l)
            openCapsAvoidForeignBody := fun k l hkl => (hPW hkl).mono (hCapFull k) (hBody l)
            bodyAvoidOwnExterior := by
              intro k
              apply (close3b_full_image_own B ρ k).mono_left
              intro z hz
              exact ⟨hBody k hz.1,hz.2⟩
            openCapsAvoidOwnExterior := fun k => (close3b_open_image_own B ρ k).mono_left (hCaps k)
            bodyAndOpenCapsAvoidForeignCollar := fun k l hkl =>
              (close3b_full_image_foreign B ρ k l hkl).mono_left (hAll k)
            small := ?_ }⟩
  intro k
  have hle : ∀ z, stage4PieceRadius_A3 η z ≤ stage4GropeTargetRadius_A3 η z := fun z =>
    (chainControlRadius_le_self _ (by omega) z).trans
      ((stage4LoopFillRadius_le_capSep_A3 η z).trans (stage4CapSepRadius_le_target_A3 η z))
  exact hasControlDiameter_mono_radius hle
    ((Q.S.whitney_small k).mono ((hAll k).trans (close3b_full_image_sub_original B ρ k)))

#print axioms close3b_full_image_sub_original
#print axioms close3b_pieceControl_of_local_support
end Poincare4DModern.Core
