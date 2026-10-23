import SameLowerAdjunctionTarget

/-!
# CL-ACTUAL-SAME-LOWER-ADJUNCTION-FOOTPRINT: the same lower adjunction and the whole attaching square

Proves the frozen `Poincare4D.ActualSameFlowLowerAdjunctionSpec.sameLowerAdjunctionTarget` (target `e109e579`).

1. **One base adjunction.** `sameActualBaseAdjunction` is applied ONCE to the SAME `C₂`/`C₃`/`H₂`/`L` and the
   supplied `Hc`. Its ONE `B`/`Φ` gives the base, inverse and fixed-point formulas and the realization of the
   SAME full `C₃` adjunction, with every original cell and every original lower point.
2. **The lower footprint.** `lowerRestrict` restricts the SAME `pb.equiv` to `g ≤ s` and transports it along the
   SAME `H₂`; `pb.lower_iff` identifies the image with the model lower region. Its value is literally
   `pb.equiv ⟨H₂ z, _⟩`.
3. **Face coordinates on the WHOLE incoming face.** `fibreScale` is the fibre-preserving inverse of `Fh` followed by
   division by the original positive `κ₃`; `faceCoordinates = Θ₃ ≫ fibreScale`. Both pointwise equations hold.
4. **The whole original attaching square.** For EVERY original `q`, the literal `C₃.scales.cut.attaching` of the
   original cut face is rewritten, through the SAME `B` formula and the supplied `a₃ = inFace` law, to
   `a₃ (faceCoordinates q)`. Then `pb.whole_original_marks` and the `Q` law give the displayed `φ3` value.

No relative extension, product, cancellation or N5 statement is used or claimed.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


namespace Poincare4D.ActualSameLowerAdjunctionProof
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualRelativeFaceFootprint Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualReferenceFaceUnionProof (inFace inFace_lower smul_mem_closedBall kappa₃_pos)

section Lower
variable {W M A : Type*} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace A]

theorem lower_symm_mem {g : W → ℝ} {s : ℝ} {O : Opens W} {O' : Opens M} (e : O ≃ₜ O') {Lw : Set M}
    (hlow : ∀ y : O, g y ≤ s ↔ (e y).val ∈ Lw) (y : {y : O' // y.val ∈ Lw}) : g (e.symm y.val).val ≤ s := by
  rw [hlow, e.apply_symm_apply]
  exact y.property

theorem lower_symm_open {g : W → ℝ} {s : ℝ} {O : Opens W} (H : A ≃ₜ ({x | g x ≤ s} : Set W))
    (x : O) (hx : g x.val ≤ s) : (H (H.symm ⟨x.val, hx⟩)).val ∈ O := by
  rw [H.apply_symm_apply]
  exact x.property

/-- Restrict a footprint conjugacy `e` to the lower side `g ≤ s` and transport it along `H`. -/
def lowerRestrict (g : W → ℝ) (s : ℝ) (O : Opens W) (O' : Opens M) (e : O ≃ₜ O') (Lw : Set M)
    (hlow : ∀ y : O, g y ≤ s ↔ (e y).val ∈ Lw) (H : A ≃ₜ ({x | g x ≤ s} : Set W)) :
    {z : A // (H z).val ∈ O} ≃ₜ {y : O' // y.val ∈ Lw} where
  toFun z := ⟨e ⟨(H z.val).val, z.property⟩, (hlow ⟨(H z.val).val, z.property⟩).1 (H z.val).property⟩
  invFun y := ⟨H.symm ⟨(e.symm y.val).val, lower_symm_mem e hlow y⟩,
    lower_symm_open H (e.symm y.val) (lower_symm_mem e hlow y)⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp
  continuous_toFun :=
    (e.continuous.comp ((continuous_subtype_val.comp (H.continuous.comp continuous_subtype_val)).subtype_mk
      _)).subtype_mk _
  continuous_invFun :=
    (H.symm.continuous.comp ((continuous_subtype_val.comp (e.symm.continuous.comp
      continuous_subtype_val)).subtype_mk _)).subtype_mk _

end Lower

open Poincare4D.ActualSmoothMorseNormalProducts (E2) in
/-- The fibre-preserving inverse of `Fh`, then division by the original positive radius `κ`. -/
def fibreScale (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (hFh : ∀ x, (Fh x).2 = x.2)
    {κ : ℝ} (hκ : 0 < κ) :
    (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) κ) ≃ₜ ReferenceIncomingFace where
  toFun p := ((Fh.symm (p.1, (p.2 : E2))).1, ⟨κ⁻¹ • (p.2 : E2), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ, mul_one]
    exact mem_closedBall_zero_iff.1 p.2.property⟩)
  invFun p := ((Fh (p.1, κ • (p.2 : E2))).1, ⟨κ • (p.2 : E2), smul_mem_closedBall hκ p.2⟩)
  left_inv p := by
    have h2 : (Fh.symm (p.1, (p.2 : E2))).2 = p.2 := by
      have h := hFh (Fh.symm (p.1, (p.2 : E2)))
      rw [Fh.apply_symm_apply] at h
      exact h.symm
    have hs : κ • κ⁻¹ • (p.2 : E2) = p.2 := smul_inv_smul₀ hκ.ne' _
    have hpair : ((Fh.symm (p.1, (p.2 : E2))).1, κ • κ⁻¹ • (p.2 : E2)) = Fh.symm (p.1, (p.2 : E2)) :=
      Prod.ext rfl (by rw [hs, h2])
    refine Prod.ext ?_ (Subtype.ext hs)
    show (Fh ((Fh.symm (p.1, (p.2 : E2))).1, κ • κ⁻¹ • (p.2 : E2))).1 = p.1
    rw [hpair, Fh.apply_symm_apply]
  right_inv p := by
    have hpair : ((Fh (p.1, κ • (p.2 : E2))).1, κ • (p.2 : E2)) = Fh (p.1, κ • (p.2 : E2)) :=
      Prod.ext rfl (hFh (p.1, κ • (p.2 : E2))).symm
    refine Prod.ext ?_ (Subtype.ext (inv_smul_smul₀ hκ.ne' _))
    show (Fh.symm ((Fh (p.1, κ • (p.2 : E2))).1, κ • (p.2 : E2))).1 = p.1
    rw [hpair, Fh.symm_apply_apply]
  continuous_toFun :=
    (continuous_fst.comp (Fh.symm.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul κ⁻¹).subtype_mk _)
  continuous_invFun :=
    (continuous_fst.comp (Fh.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).const_smul κ)))).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul κ).subtype_mk _)

/-- **`sameLowerAdjunctionTarget`, PROVED.** -/
theorem sameLowerAdjunctionTarget_holds : sameLowerAdjunctionTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c₂ c₃ η₂ η₃ s lo hi hg R3 B3 C₂ C₃ H₂ L p₃ Θ₃ Fh Hc Ec₃ negative
    a₂ a₃ Q Nb pb hgC hFh ha₃ hQ₃
  obtain ⟨B, hB, hBi, hBf, Φ, hΦc, hΦl⟩ := sameActualBaseAdjunction C₂ C₃ H₂ L Hc hgC
  have hκ := kappa₃_pos C₃ p₃
  let fc := Θ₃.trans (fibreScale Fh hFh hκ)
  refine ⟨⟨B, hB, hBi, hBf, Φ, hΦc, hΦl,
    lowerRestrict g s pb.actualOpen pb.modelOpen pb.equiv ActualModelFiveDCollar.modelLowerRegion pb.lower_iff H₂,
    fun z => rfl, fc, ?_, ?_, ?_⟩⟩
  · intro q
    show ((Θ₃ q).2 : E2) = _ • (_ • ((Θ₃ q).2 : E2))
    rw [smul_inv_smul₀ hκ.ne']
  · intro q
    exact (congrArg Prod.fst ((fibreScale Fh hFh hκ).symm_apply_apply (Θ₃ q))).symm
  · intro q aq z
    have hinv : Θ₃.symm ((Fh ((fc q).1, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
        ((fc q).2 : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
        ((fc q).2 : E2), smul_mem_closedBall hκ (fc q).2⟩) = q := fc.symm_apply_apply q
    have hcell : ∀ x : incomingFace F c₃ p₃, x = q →
        Hc (H₂ (L.symm ⟨C₃.scales.cut.allCellMap ⟨.inl p₃, x.val⟩, inFace_lower C₃ p₃ x⟩)).val =
          Hc (H₂ (L.symm (C₃.scales.cut.attaching aq))).val := by
      rintro x rfl
      rfl
    have ha : a₃ (fc q) = Hc (H₂ (L.symm (C₃.scales.cut.attaching aq))).val := by
      rw [ha₃]
      exact hcell _ hinv
    have hz : (H₂ z).val = a₃ (fc q) := by
      rw [ha]
      exact hB _
    obtain ⟨hx, hxe⟩ := pb.whole_original_marks ⟨a₃ (fc q), Or.inr ⟨fc q, rfl⟩⟩
    have hzO : (H₂ z).val ∈ pb.actualOpen := by
      rw [hz]
      exact hx
    refine ⟨hzO, ?_⟩
    have e1 : (pb.equiv ⟨(H₂ z).val, hzO⟩).val = (pb.equiv ⟨a₃ (fc q), hx⟩).val :=
      congrArg (fun y => (pb.equiv y).val) (Subtype.ext hz)
    exact e1.trans (hxe.trans (hQ₃ (fc q)))

end Poincare4D.ActualSameLowerAdjunctionProof

#print axioms Poincare4D.ActualSameLowerAdjunctionProof.sameLowerAdjunctionTarget_holds
