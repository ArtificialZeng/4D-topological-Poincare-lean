import SameFlowFiveDPullbackTarget

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualSameFlowFiveDPullbackProof
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport
open Poincare4D.RegularLevelSmoothTransport Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualRegularCollarIsotopyExtension Poincare4D.ActualRelativeFaceFootprint
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualModelFiveDCollar
open Poincare4D.Geometric23Cancellation Poincare4D.ActualSameFlowFiveDPullback
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The inclusion of a shorter symmetric time interval is an open embedding. -/
theorem isOpenEmbedding_Ioo_incl {ε ε₀ : ℝ} (h : ε ≤ ε₀) :
    IsOpenEmbedding (fun τ : (Ioo (-ε) ε : Set ℝ) =>
      (⟨τ.val, ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩⟩ : (Ioo (-ε₀) ε₀ : Set ℝ))) :=
  (IsOpenEmbedding.of_comp_iff _ isOpen_Ioo.isOpenEmbedding_subtypeVal).mp isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- The time shift `τ ↦ s + τ` onto the collar interval of heights. -/
theorem isOpenEmbedding_height {ε s : ℝ} :
    IsOpenEmbedding (fun τ : (Ioo (-ε) ε : Set ℝ) =>
      (⟨s + τ.val, ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩⟩ : collarInterval (s - ε) (s + ε))) :=
  (IsOpenEmbedding.of_comp_iff _ (collarInterval (s - ε) (s + ε)).isOpen.isOpenEmbedding_subtypeVal).mp
    ((Homeomorph.addLeft s).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)

set_option maxHeartbeats 1600000 in
/-- **`sameFlowFiveDPullbackTarget`, PROVED.** -/
theorem sameFlowFiveDPullbackTarget_holds : sameFlowFiveDPullbackTarget := by
  intro P _ _ _ _ U g hg lo hi R3 B3 s hlo hhi a₂ a₃ Q Nb
  -- the proved model bicollar at the SAME `Nb.modelOpen`
  have hfaces₀ : referenceMarkedFaces ⊆
      (Subtype.val : referenceIntermediateFrontier → StandardPair.Pt) '' (Nb.modelOpen : Set _) :=
    fun m hm => ⟨⟨m, Nb.model_frontier hm⟩, Nb.model_contains ⟨m, hm⟩, rfl⟩
  obtain ⟨ε₀, hε₀, Ω, hΩsub, hΩfaces, V, C, hzero, hside⟩ :=
    Poincare4D.ActualModelFiveDCollarProof.modelFiveDCollarTarget_holds Nb.modelOpen hfaces₀
  -- ONE common time interval, strictly inside the SAME band
  set ε := min ε₀ (min ((s - lo) / 2) ((hi - s) / 2)) with hεdef
  have hm1 := min_le_left ε₀ (min ((s - lo) / 2) ((hi - s) / 2))
  have hm2 := min_le_right ε₀ (min ((s - lo) / 2) ((hi - s) / 2))
  have hm3 := min_le_left ((s - lo) / 2) ((hi - s) / 2)
  have hm4 := min_le_right ((s - lo) / 2) ((hi - s) / 2)
  have hεpos : 0 < ε := lt_min hε₀ (lt_min (by linarith) (by linarith))
  have hεlo : lo < s - ε := by linarith
  have hεhi : s + ε < hi := by linarith
  have hs : s ∈ Icc lo hi := ⟨hlo.le, hhi.le⟩
  let _ := bandLevelChartedSpace R3 hg s hs
  -- the SAME-`B3` flow collar of the level `s`, heights `(s - ε, s + ε)`
  let Fc := (flowCollar B3 s hs (s - ε) (s + ε) (by linarith) (by linarith)).toHomeomorph
  -- the SAME `Nb.equiv` pull-back of `Ω`
  let pull : Ω → FullLevel U g s := fun x => (Nb.equiv.symm ⟨x.val, hΩsub x.2⟩).val
  have hpull : IsOpenEmbedding pull := by
    have hincl : IsOpenEmbedding (fun x : Ω => (⟨x.val, hΩsub x.2⟩ : Nb.modelOpen)) :=
      (IsOpenEmbedding.of_comp_iff _ Nb.modelOpen.isOpen.isOpenEmbedding_subtypeVal).mp
        Ω.isOpen.isOpenEmbedding_subtypeVal
    exact Nb.actualOpen.isOpen.isOpenEmbedding_subtypeVal.comp (Nb.equiv.symm.isOpenEmbedding.comp hincl)
  -- the actual collar: `(τ, x) ↦ B3.flow (Nb.equiv⁻¹ x) (-τ)`
  let fa : (Ioo (-ε) ε : Set ℝ) × Ω → CappedCylinder (U : Set P) := fun p =>
    (Fc (⟨s + p.1.val, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩, pull p.2)).val
  have hfa : IsOpenEmbedding fa :=
    (collarOpen hg (s - ε) (s + ε)).isOpen.isOpenEmbedding_subtypeVal.comp
      (Fc.isOpenEmbedding.comp (isOpenEmbedding_height.prodMap hpull))
  -- the model collar on the SAME short interval
  let fm : (Ioo (-ε) ε : Set ℝ) × Ω → StandardPair.Pt := fun p =>
    (C (⟨p.1.val, ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩, p.2)).val
  have hfm : IsOpenEmbedding fm :=
    V.isOpen.isOpenEmbedding_subtypeVal.comp
      (C.isOpenEmbedding.comp ((isOpenEmbedding_Ioo_incl hm1).prodMap IsOpenEmbedding.id))
  let aO : Opens (CappedCylinder (U : Set P)) := ⟨range fa, hfa.isOpen_range⟩
  let mO : Opens StandardPair.Pt := ⟨range fm, hfm.isOpen_range⟩
  let aC : ((Ioo (-ε) ε : Set ℝ) × Ω) ≃ₜ aO := hfa.isEmbedding.toHomeomorph
  let mC : ((Ioo (-ε) ε : Set ℝ) × Ω) ≃ₜ mO := hfm.isEmbedding.toHomeomorph
  have haC : ∀ p, (aC p).val = fa p := fun p => hfa.isEmbedding.toHomeomorph_apply_coe p
  have hmC : ∀ p, (mC p).val = fm p := fun p => hfm.isEmbedding.toHomeomorph_apply_coe p
  have hflow : ∀ p : (Ioo (-ε) ε : Set ℝ) × Ω,
      (aC p).val = B3.dynamics.flow (Nb.equiv.symm ⟨p.2.val, hΩsub p.2.property⟩).val.val (-p.1.val) := by
    intro p
    rw [haC]
    show B3.dynamics.flow (pull p.2).val (s - (s + p.1.val)) = _
    rw [show s - (s + p.1.val) = -p.1.val by ring]
  have hheight : ∀ p : (Ioo (-ε) ε : Set ℝ) × Ω, g (aC p).val = s + p.1.val := by
    intro p
    rw [haC]
    exact flowCollar_height B3 hs (by linarith) (by linarith) (s + p.1.val)
      ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩ (pull p.2)
  have hside' : ∀ p : (Ioo (-ε) ε : Set ℝ) × Ω, (mC p).val ∈ modelLowerRegion ↔ p.1.val ≤ 0 := by
    intro p
    rw [hmC]
    exact hside _
  refine ⟨{ epsilon := ε, positive := hεpos, band_margin := ⟨hεlo, hεhi⟩, omega := Ω, omega_subset := hΩsub,
    whole_model_faces := hΩfaces, actualOpen := aO, modelOpen := mO, actualCollar := aC, modelCollar := mC,
    equiv := aC.symm.trans mC, actual_formula := hflow, actual_zero := fun x => ?_, model_zero := fun x => ?_,
    model_side := hside', actual_height := hheight, same_parameter_square := fun p => ?_,
    whole_original_marks := fun x => ?_, lower_iff := fun y => ?_, actual_in_band := fun y => ?_ }⟩
  · rw [hflow, neg_zero, B3.dynamics.zero]
  · rw [hmC]; exact hzero x
  · show mC (aC.symm (aC p)) = mC p
    rw [Homeomorph.symm_apply_apply]
  · -- EVERY original `Q` mark: the zero-time point over `Q x`
    have hw := Nb.whole_union_pointwise x
    obtain ⟨ω, hω, hωv⟩ := hΩfaces (Q x).2
    let w := Nb.equiv ⟨⟨x.val, Nb.actual_level x⟩, Nb.actual_contains x⟩
    have hωw : (⟨ω, hΩsub hω⟩ : Nb.modelOpen) = w := Subtype.ext (Subtype.ext (hωv.trans hw.symm))
    let p₀ : (Ioo (-ε) ε : Set ℝ) × Ω := (⟨0, by constructor <;> linarith⟩, ⟨ω, hω⟩)
    have hx : (aC p₀).val = x.val := by
      rw [hflow, neg_zero, B3.dynamics.zero]
      show (Nb.equiv.symm ⟨ω, hΩsub hω⟩).val.val = x.val
      rw [hωw, Homeomorph.symm_apply_apply]
    have hmem : x.val ∈ (aO : Set (CappedCylinder (U : Set P))) := by rw [← hx]; exact (aC p₀).2
    refine ⟨hmem, ?_⟩
    have he : (⟨x.val, hmem⟩ : aO) = aC p₀ := Subtype.ext hx.symm
    rw [he]
    show (mC (aC.symm (aC p₀))).val = (Q x).val
    rw [Homeomorph.symm_apply_apply, hmC]
    show (C (⟨0, _⟩, ⟨ω, hω⟩)).val = (Q x).val
    rw [hzero]
    exact hωv
  · -- the lower side: `g ≤ s` exactly when the model point is in the lower region
    obtain ⟨p, rfl⟩ := aC.surjective y
    show g (aC p).val ≤ s ↔ (mC (aC.symm (aC p))).val ∈ modelLowerRegion
    rw [Homeomorph.symm_apply_apply, hside', hheight]
    constructor <;> intro h <;> linarith
  · obtain ⟨p, rfl⟩ := aC.surjective y
    rw [hheight]
    exact ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩

end Poincare4D.ActualSameFlowFiveDPullbackProof
