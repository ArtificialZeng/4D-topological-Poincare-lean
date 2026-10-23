import OriginalTwoHandleLowerFullTarget
import TwoHandleLower

/-!
# CL-ACTUAL-ORIGINAL-TWO-HANDLE-LOWER: the FULL original-data successor

Proves the frozen `Poincare4D.ActualOriginalTwoHandleLowerNext.originalTwoHandleLowerTarget` (target `9b014521`).

1. **ONE replay** of the accepted `OriginalFiveDPullback` construction (`4fba70f19`), text for text. It gives:
   - the SAME original telescope, including the SAME internal `B₃`;
   - at each meeting, under the explicit N5: the SAME enlarged package, `Fh`/`hF2`, `Ehκ` at ORIGINAL `κ₃`,
     `Hc`, faces `a₂`/`a₃`, `Q`, `Nb`, `pb`, the whole attaching square and the final incidence.
2. **The only changes** (`build/REPLAY_DELTA.diff`).
   - The forward Θ₂ coordinate field of the SAME `twoCriticalMarkedCompositionTarget_holds` call is RETAINED as
     `hΘ2f`; the old replay discarded it with a placeholder. No second producer call, and no exported Θ₂ is
     assumed to have the law.
   - At the terminal branch:
     - the SAME old lower footprint `sameLowerAdjunctionTarget_holds … pb`, with its `a₃ = inFace` law by `rfl`;
     - the whole two-handle package `sameOriginalTwoHandleLowerTarget_holds … hΘ2f`, with the SAME `Eb` laws (from
       `hsb`) and the SAME `Ec₂` law (from `hwh`).
   - The final conjunct exports `⟨Nb, pb, S, hΘ2f, ⟨D⟩⟩`.

N5 stays the explicit implication; geometric cancellation remains conditional on it.
-/


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualOriginalTwoHandleLowerProof
open Poincare4D.ActualSameLowerAdjunctionProof (sameLowerAdjunctionTarget_holds)
open Poincare4D.ActualTwoHandleLowerProof (sameOriginalTwoHandleLowerTarget_holds)
open Poincare4D.ActualSameFlowFiveDPullbackProof (sameFlowFiveDPullbackTarget_holds)
open Poincare4D.ActualOpenCollaredFootprint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.RegularLevelSmoothTransport Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut
open Poincare4D.ActualJointRoundingContract Poincare4D.HCAllStrataCriticalValueContract
open Poincare4D.ControlledAllStrataAttachment Poincare4D.ActualJointGlobalRegularFamily
open Poincare4D.NativeJointSuspension Poincare4D.ProperMorseHandleAttachment Poincare4D.ProperMorseHandleCharts
open Poincare4D.ActualMorseLevelSpheres Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualRegularMiddleLevelSmooth Poincare4D.ActualCommonLevelPair Poincare4D.RelativeMarkedTrace
open Poincare4D.ActualTubeCorrection Poincare4D.FiniteCommonCriticalAttachments Poincare4D.ActualPointwiseMarkedCrossing
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualTwoCriticalComposition
open Poincare4D.FramedSphereTransport Poincare4D.ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open Poincare4D.ActualSmoothMorseNormalProducts (E2 NormalSphereProduct NormalProductModel beltTubeOpen
  actualIndexTwoBeltTubeDiffeomorph actualIndexTwoBeltTubeDiffeomorph_apply_val)
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeGerm Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualRegularCollarIsotopyExtension Poincare4D.ActualMarkedTubeRadiusTransport
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualReferenceFaceUnionProof
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

set_option maxHeartbeats 8000000 in
/-- **`originalTwoHandleLowerTarget`, PROVED.** -/
theorem originalTwoHandleLowerTarget_holds :
    Poincare4D.ActualOriginalTwoHandleLowerNext.originalTwoHandleLowerTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, _, C₃, _, _, _, _, _, _, H₂, lo₃, hi₃, R₃, B₃, ε₃, L, _, Θ₂, Θ₃, _, _, hsl, _, _, _, _, _, _, _,
    _, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, hΘ2f, _, hmark1, hΘ3f, hΘ3i, hmark2, _⟩ :=
    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  have hδ₃ := C₃.scales.cut_eq
  have hsl' : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃ - C₃.scales.cut.δ := by
    rw [hδ₃]; exact hsl
  have hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃ := ⟨by linarith, hshi₃.le⟩
  have hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃ := ⟨by linarith, by linarith⟩
  have hχ := toIndexThree_χ (F.interior.D p₃.val) hk3 p₃.property
  have hRad := toIndexThree_handleRadius (F.interior.D p₃.val) hk3 p₃.property
  have hHt := toIndexThree_handleHeight (F.interior.D p₃.val) hk3 p₃.property
  have hR0 := beltNormalRadius_pos (F.interior.D p₃.val)
  have hsle := (C₃.scales.cut.d (.inl p₃)).s_le
  have hspos := (C₃.scales.cut.d (.inl p₃)).s_pos
  have hκ : handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    show _ < 9/8 * handleRadius (toIndexThree (F.interior.D p₃.val) hk3 p₃.property)
    rw [hRad]; nlinarith
  have hδpos : 0 < C₃.scales.cut.δ := C₃.scales.cut.δ_pos
  have hδE : C₃.scales.cut.δ < handleHeight (indexThreeChart F p₃ hk3) / 2 := by
    have h1 := (C₃.scales.cut.d (.inl p₃)).δ_small
    rw [C₃.scales.cut.δ_eq (.inl p₃), C₃.scales.cut.E_eq (.inl p₃)] at h1
    show _ < handleHeight (toIndexThree (F.interior.D p₃.val) hk3 p₃.property) / 2
    rw [hHt]; exact h1
  have hint : ∀ y ∈ (indexThreeChart F p₃ hk3).χ.source,
      nativeModel.IsInteriorPoint ((indexThreeChart F p₃ hk3).χ y) := by
    intro y hy
    have hy' : y ∈ (F.interior.D p₃.val).χ.source := by
      have : (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ := hχ
      rw [this] at hy; exact hy
    have : (indexThreeChart F p₃ hk3).χ y = (F.interior.D p₃.val).χ y := by
      show (toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ y = _
      rw [hχ]
    rw [this]
    exact F.interior.interior p₃.val _ ((F.interior.D p₃.val).χ.map_source hy')
  -- the SAME generic N4a producer: the SAME `Ts`
  obtain ⟨-, Oτ, Tτ, Os, Ts, hTf, -, -, -, hTsmap, hTsflow, hTsinv, -, hTint, hTends⟩ :=
    cutLevelTubeTarget_holds A₀.smooth (indexThreeChart F p₃ hk3) C₃.scales.cut.δ hδpos hδE hint R₃ B₃ hτ _ hs
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    have := beltNormalRadius_pos (indexThreeChart F p₃ hk3); rw [norm_zero]; positivity
  have h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2) := by
    rw [norm_zero]; exact beltNormalRadius_pos _
  have hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) :=
    (contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hflow : ∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
      B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
        (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
        (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) := by
    intro z
    rw [hTsflow z]
    show B₃.dynamics.flow ((toIndexThree (F.interior.D p₃.val) hk3 p₃.property).χ _) _ = _
    rw [hχ]
  -- the FULL N3 incoming marking, every closed original parameter
  have hread : ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
        (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
      (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
      (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val := by
    intro m z hz hzr h
    obtain ⟨hpt, -, hrest⟩ := hmark2 (Θ₃.symm (m, ⟨z, hz⟩))
    rw [Homeomorph.apply_symm_apply] at hpt
    obtain ⟨-, hH, -, -⟩ := hrest h
    rw [hH, hflow, hpt]
    congr 2
    simp only [attachingModelPoint]
    rw [Real.sq_sqrt (by positivity), hδ₃, show 2 * (C₃.scales.b / 4) = C₃.scales.b / 2 by ring, add_comm]
  -- the N1 outgoing marking of the SAME belt tube
  have hbeltΘ : ∀ (n : E2) (y : CellBoundary 3)
      (hκ₂ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
      (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ₂⟩, y)).val⟩)).val =
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
          (⟨n, hn⟩, y)).val.val := by
    intro n y hκ₂ hn
    have h := (hmark1 (Θ₂.symm (⟨n, hκ₂⟩, y)) (⟨n, hn⟩, y) (by rw [Homeomorph.apply_symm_apply])
      (by rw [Homeomorph.apply_symm_apply])).1
    rw [h]
    exact congrArg Subtype.val (actualIndexTwoBeltTubeDiffeomorph_apply_val U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨n, hn⟩, y)).symm
  have hOsends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz : (Ts (Ts.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Ts.apply_symm_apply ⟨y, hy⟩)
    obtain ⟨-, hb, ht⟩ := hTint (Ts.symm ⟨y, hy⟩)
    obtain ⟨heb, het⟩ := hTends (Ts.symm ⟨y, hy⟩)
    rw [← hyz]
    exact ⟨fun h => hb (heb.mp h), fun h => ht (het.mp h)⟩
  -- the collar data from the SAME flow of `B₃` (N4d.4c), and the belt region avoiding the ends
  have hκ₃0 : 0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s := mul_pos hR0 hspos
  have hκ₂r := ActualMarkedTubeRadiusTransport.kappa_two_lt_handleRadius F C₂ p₂ hk2
  have hκ₂0 : 0 < Real.sqrt (3*C₂.scales.b/4) := Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity)
  have hbeltends : ∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      y ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2) →
      y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P)) := by
    intro y hy
    have hyz := congrArg Subtype.val ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).apply_symm_apply ⟨y, hy⟩)
    have h := ActualMarkedTubeRadiusTransport.beltTube_avoids_ends A₀ F p₂ hk2 R₃ hs ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth
      (indexTwoChart F p₂ hk2) (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)).symm ⟨y, hy⟩)
    rw [hyz] at h
    exact h
  have hα : lo₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ := hlo₃
  have hαs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃ < c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 := by
    linarith
  -- the collar through the middle level, from the SAME flow of `B₃`
  let Fc := flowCollar B₃ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) hα.le hshi₃.le
  have hFcg : ∀ p : collarInterval (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃) (c₃ - C₃.scales.cut.δ) ×
      FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), g (Fc p).val = p.1.val := fun p =>
    flowCollar_height B₃ hs hα.le hshi₃.le _ p.1.property p.2
  have hFc0 : ∀ x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
      (Fc (⟨c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2, hαs, hsl'⟩, x)).val = x.val := by
    intro x
    show B₃.dynamics.flow x.val (_ - _) = x.val
    rw [sub_self, B₃.dynamics.zero]
  have hsupp_ends : ∀ (Kx : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
      (∀ x ∈ Kx, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P))) →
      ∀ (sm sp : ℝ), ∀ y ∈ collarSupport (collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
        (c₃ - C₃.scales.cut.δ)) Fc sm sp Kx, y ∉ range (bottom (U:Set P)) ∧ y ∉ range (top (U:Set P)) := by
    rintro Kx hKx sm sp y ⟨p, -, hp2, rfl⟩
    have he := hKx p.2 hp2
    have hflowends := B₃.dynamics.ends p.2.val (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - p.1.val)
    exact ⟨fun h => he.1 (hflowends.1.mp h), fun h => he.2 (hflowends.2.mp h)⟩
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  -- ONE enlarged-radius package on the SAME tubes, meeting and N5 (the explicit premise)
  obtain ⟨R, ξ, Γ, κ₂', κ₃', e₂, e₃, A, S, Fh, negative, ell, Kb, Eb, Kc₂, Kc₃, Ec₂, Ec₃, h2a, h2b, h3a, h3b,
    he₂, he₃, hA0, hAs, hAis, hSc, hSfix, hSO, hF2, hdet, hBt, hRt, hinc, hsb, hcap, hwh⟩ :=
    kappa_package (beltTubeOpen U g (indexTwoChart F p₂ hk2))
      (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
      Os Ts h02 h0 hσ y₀ m₀ h₀ _ _ hκ₂0 hκ₃0 hκ₂r hκ ht hU
  have hSends : ∀ x ∈ S, x.val ∉ range (bottom (U:Set P)) ∧ x.val ∉ range (top (U:Set P)) := by
    intro x hx
    rcases hSO x hx with h | h
    · exact hbeltends x h
    · exact hOsends x h
  -- the SAME-`W` isotopy: the collar extension of `A` through the SAME-`B₃` flow collar
  obtain ⟨sM, sP, χ, Hc, hcol⟩ := collarIsotopyExtensionTarget_holds _ Fc _ ⟨hαs, hsl'⟩ S hSc A hA0 hAs hAis
    hSfix
  obtain ⟨_, _, _, _, _, _, _, ⟨ιm, ιp, _, hιm, hιp, _, hone⟩, _, _, _, hform, hforminv, hcentral, _, hSO',
    hSfixW, _, _, _⟩ := id hcol
  obtain ⟨_, _, _, _, _, _, _, _, hH0, _⟩ := id hcol
  have hχs : χ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) = 1 := hone _ ⟨hιm.le, hιp.le⟩
  have hSendsW := hsupp_ends S hSends sM sP
  have hlevel : ∀ (t : ℝ) (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
      Hc t x.val = (A t x).val := by
    intro t x
    have e1 := hcentral t (⟨_, hαs, hsl'⟩, x) hχs
    rw [hFc0] at e1
    exact e1.trans (hFc0 _)
  have hgW : ∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y := by
    intro t y
    by_cases hy : y ∈ collarOpen A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 - ε₃)
        (c₃ - C₃.scales.cut.δ)
    · have hyz : (Fc (Fc.symm ⟨y, hy⟩)).val = y := congrArg Subtype.val (Fc.apply_symm_apply ⟨y, hy⟩)
      rw [← hyz, hform, hFcg, hFcg]
    · rw [(hSfixW t y (fun h => hy (hSO' h))).1]
  have hendsW : ∀ (t : ℝ) (y : CappedCylinder (U:Set P)),
      (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) → Hc t y = y := by
    intro t y hy
    refine (hSfixW t y ?_).1
    intro hyS
    rcases hy with h | h
    · exact (hSendsW y hyS).1 h
    · exact (hSendsW y hyS).2 h
  -- the radii of the target: the rescaled package radii
  have hκ₃'0 : 0 < κ₃' := hκ₃0.trans h3a
  have hκ₂'0 : 0 < κ₂' := hκ₂0.trans h2a
  have he₂le : e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4)) ≤ e₂ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ₂'0]; nlinarith
  -- the two actual open tubes in the level
  obtain ⟨T, hT₂, hT₃, hTκ, hTρ⟩ := exists_tubes (beltTubeOpen U g (indexTwoChart F p₂ hk2))
    (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).toHomeomorph
    Os Ts.toHomeomorph (A 1).toHomeomorph R ξ (normalBlock Γ 0) Fh Kb hκ₂0 hκ₃0 h2a h2b h3a h3b he₂ he₃ hF2 hdet
    hBt hRt hinc
  have hgc : Continuous g := A₀.smooth.continuous
  -- the SAME actual whole faces
  let a₂ : C(ClosedCell 2 × CellBoundary 3, CappedCylinder (U:Set P)) :=
    ⟨outFace C₂ H₂ p₂ Θ₂ Kb, continuous_outFace C₂ H₂ p₂ Θ₂ Kb⟩
  let a₃ : C(CellBoundary 3 × ClosedCell 2, CappedCylinder (U:Set P)) :=
    ⟨inFace C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph, continuous_inFace C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph⟩
  -- the closed faces ARE the closed parts of the two tubes
  have h₂ : ∀ p : ClosedCell 2 × CellBoundary 3, a₂ p = (T.α₂ p.1 p.2).val := by
    intro p
    have hn : ‖Real.sqrt (3*C₂.scales.b/4) • (p.1 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2) :=
      lt_of_le_of_lt (mem_closedBall_zero_iff.mp (smul_mem_closedBall hκ₂0 p.1)) hκ₂r
    rw [hT₂ _ _ hn]
    exact hbeltΘ _ _ (smul_mem_closedBall hκ₂0 p.1) hn
  have h₃ : ∀ p : CellBoundary 3 × ClosedCell 2, a₃ p = (T.α₃ p.1 p.2).val := by
    intro p
    have hz := smul_mem_closedBall hκ₃0 p.2
    have hzr : ‖(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (p.2 : E2)‖ <
        9/8 * handleRadius (indexThreeChart F p₃ hk3) :=
      lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hκ
    rw [hT₃ _ _ hzr]
    show Hc 1 (H₂ (L.symm ⟨_, inFace_lower C₃ p₃ _⟩)).val = _
    rw [hread _ _ hz hzr (inFace_lower C₃ p₃ _), hlevel]
    rfl
  -- the seam reparametrizations on the closed seam, through the measured sign
  have hκ' : ∀ w : E2, ‖w‖ ≤ 1 →
      T.κ w = ξ.symm (ell • Poincare4D.ActualSignedBeltDisk.signedParameter negative w) := by
    intro w hw
    obtain ⟨_, _, _, _, _, hsbw, _⟩ := id hsb
    rw [hTκ]
    exact (hsbw w hw).1
  have hρ' : ∀ N : E2, ‖N‖ ≤ 1 → T.ρ N = (R.symm ((e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4))) • N)).val := fun N _ => hTρ N
  have hlam := T.one_lt
  -- actual cross fibres on the seam, from the EXACT tube seam
  have ca : ∀ x y, a₂ x = a₃ y ↔ ∃ z, seamOut ξ ell negative z = x ∧ seamIn R (e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4))) z = y := by
    rintro ⟨n, yy⟩ ⟨m, w⟩
    rw [← seam_iff, h₂, h₃, ← Subtype.ext_iff,
      T.seam _ _ _ _ (by linarith [n.property]) (by linarith [w.property]),
      hκ' _ w.property, hρ' _ n.property]
  obtain ⟨Q0, hQ0⟩ := exists_union_homeomorph (seamOut ξ ell negative) (seamIn R (e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4)))) a₂.continuous
    a₃.continuous (continuous_refOut Ec₂) (continuous_refIn Ec₃ negative)
    (outFace_injective C₂ H₂ p₂ Θ₂ Kb hgc) (inFace_injective C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph hF2)
    (refOut_injective Ec₂) (refIn_injective Ec₃ negative) ca
    (ref_cross _ ξ R ell (e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4))) Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh negative)
  have hY := referenceMarkedFaces_eq Kc₂ Kc₃ Ec₂ Ec₃ hwh negative
  let Q := Q0.trans (Homeomorph.setCongr hY.symm)
  have hQ₂ : ∀ p : ClosedCell 2 × CellBoundary 3,
      (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val =
        (Geometric23Cancellation.ReferencePair.φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) :
          Geometric23Cancellation.StandardPair.Pt) := by
    intro p
    show ((Homeomorph.setCongr hY.symm) (Q0 (toUnion a₂ a₃ (Sum.inl p)))).val = _
    rw [hQ0]
    rfl
  have hQ₃ : ∀ p : CellBoundary 3 × ClosedCell 2,
      (Q ⟨a₃ p, Or.inr ⟨p, rfl⟩⟩).val =
        (Geometric23Cancellation.ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1,
          Poincare4D.ActualSignedReferencePairNextSpec.signedClosedParameter negative p.2)) :
          Geometric23Cancellation.StandardPair.Pt) := by
    intro p
    show ((Homeomorph.setCongr hY.symm) (Q0 (toUnion a₂ a₃ (Sum.inr p)))).val = _
    rw [hQ0]
    rfl
  -- the WHOLE handle extension of the SAME `Fh`, at the ORIGINAL radius `κ₃` (NOT the discarded `κ₃'` one)
  obtain ⟨Ehκ, hE2, hE1⟩ := Poincare4D.ActualMarkedAttachingHandleReparam.exists_cone_extension Fh hF2 (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)
  -- its WHOLE attaching region, including the normal rim: `Ehκ (m, w) = ((Fh (m, κ₃ w)).1, w)`
  have hEatt : ∀ (m : CellBoundary 3) (w : ClosedCell 2),
      Ehκ (cellBoundaryInclusion 3 m, w) =
        (cellBoundaryInclusion 3 (Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, w) := by
    intro m w
    refine Prod.ext (Subtype.ext ?_) (hE2 _)
    rw [hE1]
    have hm : ((cellBoundaryInclusion 3 m : ClosedCell 3) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h
      have h1 : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := m.2
      have h2 : (m : EuclideanSpace ℝ (Fin 3)) = 0 := h
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    rw [Poincare4D.ActualMarkedAttachingHandleReparam.coneMap_of_ne Fh _ _ hm]
    have hsph : Poincare4D.ActualMarkedAttachingHandleReparam.sphereOf _ hm = m := by
      apply Subtype.ext
      show ‖(m : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (m : EuclideanSpace ℝ (Fin 3)) = m
      rw [show ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 from m.2, inv_one, one_smul]
    rw [hsph]
    show ‖(m : EuclideanSpace ℝ (Fin 3))‖ • ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1 : EuclideanSpace ℝ (Fin 3)) = _
    rw [show ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 from m.2, one_smul]
    rfl
  -- the OPEN collared footprint of the SAME `Q`
  have hnb := exists_levelFaceNeighborhood g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q T ξ R ell
    (e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4))) negative Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh h₂ h₃ hκ' hρ' hQ₂ hQ₃
  -- the SAME `Nb`, and its five-dimensional pull-back along the SAME internal `B₃`
  obtain ⟨Nb⟩ := hnb
  have hpb := sameFlowFiveDPullbackTarget_holds B₃ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)
    (by linarith) (by linarith) a₂ a₃ Q Nb
  obtain ⟨pb⟩ := hpb
  -- the SAME old lower footprint on the SAME `pb`
  obtain ⟨Slow⟩ := sameLowerAdjunctionTarget_holds C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph Ec₃ negative pb
    (fun x => hgW 1 x) hF2 (fun q => rfl) hQ₃
  -- the WHOLE original two-handle, from the SAME retained `Θ₂` law and the SAME `Eb`/`Ec₂` laws
  obtain ⟨_, _, _, _, _, _, hEb, _, hEbn, hEbK, _⟩ := id hsb
  obtain ⟨hEc, _⟩ := id hwh
  obtain ⟨Dtwo⟩ := sameOriginalTwoHandleLowerTarget_holds C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂ hΘ2f
    (fun p => (hEb p).1) hEbn (fun n y => (hEbK n y).1) (fun p => (hEc p).1)
  refine ⟨ξ, Γ, R, e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4)), e₃ / κ₃' * (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s), Fh, Ehκ, negative, ell, Kb, Eb, Hc,
    Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, (closedBall_subset_closedBall he₂le).trans hRt, hcap, hwh, hH0, hgW,
    hendsW,
    ⟨a₂, a₃, fun n y => ⟨smul_mem_closedBall hκ₂0 n, rfl⟩,
      fun m w => ⟨smul_mem_closedBall hκ₃0 w, inFace_lower C₃ p₃ _, rfl⟩,
      fun m w => ⟨_, hEatt m w, smul_mem_closedBall hκ₃0 w, inFace_lower C₃ p₃ _, rfl⟩, Q, hQ₂, hQ₃, ⟨Nb, pb, Slow, hΘ2f, ⟨Dtwo⟩⟩⟩,
    fun m w => ?_⟩
  -- every original attaching point against every original `Θ₂` point: the fixed reference incidence
  refine ⟨smul_mem_closedBall hκ₃0 w, inFace_lower C₃ p₃ _, fun Nn y => ⟨smul_mem_closedBall hκ₂0 Nn, ?_⟩⟩
  exact eq_comm.trans ((ca (Nn, y) (m, w)).trans
    (ref_cross _ ξ R ell (e₂ / κ₂' * (Real.sqrt (3*C₂.scales.b/4))) Kc₂ Kc₃ Ec₂ Ec₃ hcap hwh negative (Nn, y) (m, w)).symm)

end Poincare4D.ActualOriginalTwoHandleLowerProof
