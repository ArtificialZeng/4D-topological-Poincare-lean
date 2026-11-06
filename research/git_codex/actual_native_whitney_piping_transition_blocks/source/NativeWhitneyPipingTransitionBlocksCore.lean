import NativeWhitneyPipingTransitionBlocksLiteral
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingTransitionBlocks
open ManifoldArcRealization (ArcModel ArcParameters)
open ManifoldRelativeImmersion (JFour)
open ActualNativeWhitneyPipingUpperAdaptedChart (PipingModel PipingParameters pipingEndpointBox)

private def pipingOrder : PipingParameters ≃L[ℝ] ArcParameters :=
  (show PipingParameters ≃ₗ[ℝ] ArcParameters from
    { toFun := pipingToArcCoordinates
      invFun := arcToPipingCoordinates
      left_inv := by
        intro q
        apply Prod.ext
        · apply Complex.ext <;> rfl
        · rfl
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> rfl
      map_add' := by
        intro x y
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> rfl
      map_smul' := by
        intro r q
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i
          · change (r • q.1).re = r * q.1.re
            simp
          · change (r • q.1).im = r * q.1.im
            simp
          · rfl }).toContinuousLinearEquiv

private def pipingOrderInverse : Diffeomorph ArcModel PipingModel ArcParameters PipingParameters ∞ where
  toEquiv := pipingOrder.symm.toEquiv
  contMDiff_toFun := by
    change ContMDiff ArcModel PipingModel ∞ (pipingOrder.symm : ArcParameters → PipingParameters)
    dsimp only [ArcModel]
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact pipingOrder.symm.contDiff.contMDiff
  contMDiff_invFun := by
    change ContMDiff PipingModel ArcModel ∞ (pipingOrder : PipingParameters → ArcParameters)
    dsimp only [ArcModel]
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact pipingOrder.contDiff.contMDiff

theorem nativePipingAxisBlocksTarget_holds : nativePipingAxisBlocksTarget := by
  intro U J hJ hAxis
  let f : ArcParameters → ArcParameters := U
  let S := U.source
  have hfM : ContMDiffOn ArcModel ArcModel ∞ f S := U.contMDiffOn
  have hf : ContDiffOn ℝ ∞ f S := by
    dsimp only [ArcModel] at hfM
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hfM
    exact contMDiffOn_iff_contDiffOn.mp hfM
  let axis : ℝ →L[ℝ] ArcParameters :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] PipingNormal)
  let vert : PipingNormal →L[ℝ] ArcParameters :=
    (0 : PipingNormal →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ PipingNormal)
  let π₁ := ContinuousLinearMap.fst ℝ ℝ PipingNormal
  let π₂ := ContinuousLinearMap.snd ℝ ℝ PipingNormal
  let D : ℝ → ArcParameters →L[ℝ] ArcParameters := fun t => fderiv ℝ f (t,0)
  let V : ℝ → PipingNormal →L[ℝ] ArcParameters := fun t => (D t).comp vert
  let a : ℝ → PipingNormal →L[ℝ] ℝ := fun t => π₁.comp (V t)
  let B : ℝ → PipingNormal →L[ℝ] PipingNormal := fun t => π₂.comp (V t)
  have hD : ContDiffOn ℝ ∞ D J :=
    (hf.fderiv_of_isOpen U.open_source (by simp)).comp axis.contDiff.contDiffOn
      (fun t ht => (hAxis t ht).1)
  have hV : ContDiffOn ℝ ∞ V J := hD.clm_comp contDiffOn_const
  have ha : ContDiffOn ℝ ∞ a J := contDiffOn_const.clm_comp hV
  have hB : ContDiffOn ℝ ∞ B J := contDiffOn_const.clm_comp hV
  have haTime : ContDiffOn ℝ ∞ (a ∘ Prod.fst) (J ×ˢ (univ : Set PipingNormal)) :=
    ha.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have hBTime : ContDiffOn ℝ ∞ (B ∘ Prod.fst) (J ×ˢ (univ : Set PipingNormal)) :=
    hB.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have hJoint : ContDiffOn ℝ ∞ (fun z : ArcParameters => (a z.1 z.2,B z.1 z.2))
      (J ×ˢ (univ : Set PipingNormal)) :=
    (haTime.clm_apply contDiffOn_snd).prodMk (hBTime.clm_apply contDiffOn_snd)
  refine ⟨a,B,ha.prodMk hB,hJoint,?_⟩
  intro t ht
  have hsrc := (hAxis t ht).1
  have hAxisDer : HasDerivAt (fun s : ℝ => (s,(0 : PipingNormal))) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : PipingNormal))
  have hDf : HasFDerivAt f (D t) (t,0) :=
    ((hf.contDiffAt (U.open_source.mem_nhds hsrc)).differentiableAt (by simp)).hasFDerivAt
  have hActual : HasDerivAt (fun s : ℝ => f (s,0)) (D t (1,0)) t :=
    hDf.comp_hasDerivAt t hAxisDer
  have hGerm : (fun s : ℝ => (s,(0 : PipingNormal))) =ᶠ[𝓝 t] (fun s => f (s,0)) := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (hAxis s hs).2.symm
  have hOne : D t (1,0) = (1,0) :=
    (hActual.congr_of_eventuallyEq hGerm).unique hAxisDer
  have hHorizontal (s : ℝ) : D t (s,0) = (s,0) := by
    calc
      D t (s,0) = D t (s • ((1,0) : ArcParameters)) := by simp
      _ = s • D t (1,0) := map_smul _ _ _
      _ = (s,0) := by rw [hOne]; simp
  have hBlock (s : ℝ) (w : PipingNormal) : D t (s,w) = (s+a t w,B t w) := by
    calc
      D t (s,w) = D t ((s,0)+(0,w)) := by simp
      _ = D t (s,0)+D t (0,w) := map_add _ _ _
      _ = (s+a t w,B t w) := by
        rw [hHorizontal]
        apply Prod.ext
        · rfl
        · change (0 : PipingNormal) + B t w = B t w
          exact zero_add _
  have hMF : mfderiv ArcModel ArcModel f (t,0) = D t := by
    dsimp only [ArcModel,D]
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hInv := (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    U (by simp) hsrc).bijective.injective
  have hInj : Injective (D t) := hMF ▸ hInv
  have hBInj : Injective (B t) := by
    intro v w hvw
    have hEq : D t (-(a t v),v) = D t (-(a t w),w) := by
      rw [hBlock,hBlock,neg_add_cancel,neg_add_cancel,hvw]
    exact congrArg Prod.snd (hInj hEq)
  let L := ((B t).toLinearMap.linearEquivOfInjective hBInj rfl).toContinuousLinearEquiv
  exact ⟨⟨L,rfl⟩,fun s w => (DFunLike.congr_fun hMF (s,w)).trans (hBlock s w)⟩

theorem nativeWhitneyPipingTransitionBlocksTarget_holds : nativeWhitneyPipingTransitionBlocksTarget := by
  intro X _ _ _ _ β γ Q T r hTube c ε E hc hε hES hEAxis
  obtain ⟨hr,hTaxis,hTGerm,hTbox,_,_,_⟩ := hTube
  let U := (pipingOrderInverse.toPartialDiffeomorph.trans E).trans T.symm
  have hUF (z : ArcParameters) : U z = T.symm (E (arcToPipingCoordinates z)) := rfl
  have hUI (z : ArcParameters) : U.symm z = pipingToArcCoordinates (E.symm (T z)) := rfl
  have hUS : U.source = {z | arcToPipingCoordinates z ∈ E.source ∧
      E (arcToPipingCoordinates z) ∈ T.target} := by
    ext z
    change ((z ∈ (univ : Set ArcParameters) ∧ arcToPipingCoordinates z ∈ E.source) ∧
      E (arcToPipingCoordinates z) ∈ T.target) ↔ _
    simp
  have hTSource : ((c,(0 : PipingNormal)) : ArcParameters) ∈ T.source :=
    hTbox (⟨c,hc⟩,⟨0,mem_closedBall_self hr.le⟩)
  have hEAt (s : ℝ) (hs : s ∈ ball c ε) :
      arcToPipingCoordinates (s,0) ∈ E.source := by
    rw [hES]
    exact ⟨mem_ball_self hε,hs,mem_ball_self hε⟩
  have hEEq (s : ℝ) (hs : s ∈ ball c ε) :
      E (arcToPipingCoordinates (s,0)) = β (γ s) := hEAxis s hs
  have hCenterE := hEEq c (mem_ball_self hε)
  have hCenter : ((c,(0 : PipingNormal)) : ArcParameters) ∈ U.source := by
    rw [hUS]
    refine ⟨hEAt c (mem_ball_self hε),?_⟩
    have he : E (arcToPipingCoordinates (c,0)) = T (c,0) :=
      hCenterE.trans (hTaxis c hc).symm
    exact he.symm ▸ T.map_source hTSource
  let axis : ℝ → ArcParameters := fun s => (s,0)
  have hAxisCont : Continuous axis := continuous_id.prodMk continuous_const
  let A := (axis ⁻¹' T.source) ∩ {s | T (s,0) = (β ∘ γ) s}
  have hA : A ∈ 𝓝 c := inter_mem
    (hAxisCont.continuousAt (T.open_source.mem_nhds hTSource)) (hTGerm c hc)
  obtain ⟨rA,hrA,hAr⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨rU,hrU,hUr⟩ := Metric.mem_nhds_iff.mp (U.open_source.mem_nhds hCenter)
  let δ := min (ε/2) (min rA rU)
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min hrA hrU)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδA : δ ≤ rA := (min_le_right _ _).trans (min_le_left _ _)
  have hδU : δ ≤ rU := (min_le_right _ _).trans (min_le_right _ _)
  have hRect : ball c δ ×ˢ ball (0 : PipingNormal) δ ⊆ U.source := by
    rw [ball_prod_same]
    exact (ball_subset_ball hδU).trans hUr
  have hFix (s : ℝ) (hs : s ∈ ball c δ) : U (s,0) = (s,0) := by
    obtain ⟨hsT,hsEq⟩ := hAr (ball_subset_ball hδA hs)
    have he : E (arcToPipingCoordinates (s,0)) = T (s,0) :=
      (hEEq s (ball_subset_ball hδε.le hs)).trans hsEq.symm
    exact (hUF (s,0)).trans ((congrArg T.symm he).trans (T.left_inv hsT))
  have hBlock := nativePipingAxisBlocksTarget_holds U (ball c δ) isOpen_ball
    (fun s hs => ⟨hRect ⟨hs,mem_ball_self hδ⟩,hFix s hs⟩)
  exact ⟨pipingOrder,U,δ,fun _ => rfl,fun _ => rfl,hUF,hUI,hUS,hδ,hδε,hRect,hFix,hBlock⟩

end Poincare4D.ActualNativeWhitneyPipingTransitionBlocks
#print axioms Poincare4D.ActualNativeWhitneyPipingTransitionBlocks.nativePipingAxisBlocksTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyPipingTransitionBlocks.nativeWhitneyPipingTransitionBlocksTarget_holds
