import IsolationTarget
import CutTube

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCompactTubeIsolation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)
open ActualMeridianLocalNormalForm

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


variable [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.isManifold_capped

/-! Original N3/N4a witnesses and ALL incoming markings retained unchanged.
The added conclusion produces SMALLER radii under EXPLICIT global N5 uniqueness. -/
def cutTubeIsolationRawTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c₂ : ℝ) (_ : c₂ ∈ allCriticalValues F) (c₃ : ℝ) (_ : c₃ ∈ allCriticalValues F)
    (_ : AdjacentGap U g f₀ f₁ c₂ c₃)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk2 : F.interior.k p₂.val = 2)
    (_ : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 < c₃)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk3 : F.interior.k p₃.val = 3)
    (η₂ : ℝ) (_ : 0 < η₂) (η₃ : ℝ) (_ : 0 < η₃),
  ∃ (C₂ : CommonCrossing F c₂ η₂)
    (C₃ : CommonCrossing F c₃ (min η₃ (c₃ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))
    (H₂ : C₂.scales.cut.adjunction ≃ₜ
      ({x | g x ≤ c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2} : Set (CappedCylinder (U:Set P))))
    (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃) (B₃ : SmoothTransportFamily U g A₀.smooth lo₃ hi₃ R₃)
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hτ : c₃ - C₃.scales.cut.δ ∈ Icc lo₃ hi₃)
    (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
    -- N3 retained: the full `Θ₃` forward law
    (∀ q : incomingFace F c₃ p₃,
      ((Θ₃ q).1 : EuclideanSpace ℝ (Fin 3)) =
          negTransport3 hk3 (q.val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) ∧
        ((Θ₃ q).2 : EuclideanSpace ℝ (Fin (5-3))) =
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) •
            posTransport3 hk3 (q.val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val)))) ∧
    -- the SAME chart and the strict radius margin
    (indexThreeChart F p₃ hk3).χ = (F.interior.D p₃.val).χ ∧
    handleRadius (indexThreeChart F p₃ hk3) = handleRadius (F.interior.D p₃.val) ∧
    handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
      9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₃ - C₃.scales.cut.δ) hτ
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    ∃ (Oτ : Opens (FullLevel U g (c₃ - C₃.scales.cut.δ)))
      (Tτ : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Oτ)
      (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os),
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Tτ z).val.val =
        (F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2)) ∧
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)),
        (Ts z).val = B₃.maps (c₃ - C₃.scales.cut.δ) hτ _ hs (Tτ z).val) ∧
      (∀ (y : Os) (x : Oτ), x.val = (B₃.maps (c₃ - C₃.scales.cut.δ) hτ _ hs).symm y.val → Ts.symm y = Tτ.symm x) ∧
      -- EVERY closed original incoming parameter: the N3 transported representative IS the tube point
      (∀ (w₃ : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (hn : ‖(w₃.2 : EuclideanSpace ℝ (Fin (5-3)))‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm w₃).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨w₃.2.val, hn⟩, w₃.1)).val.val ∧
        adjunctionCell C₃.scales.cut.inclusion (⇑L.symm ∘ C₃.scales.cut.attaching) ⟨.inl p₃, (Θ₃.symm w₃).val⟩ =
          adjunctionLower (i := C₃.scales.cut.inclusion) (⇑L.symm ∘ C₃.scales.cut.attaching) (L.symm ⟨_, h⟩))
 ∧
      -- Same literal original belt tube on the SAME level structure and SAME Ts.
      let T₂ := actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
      ∀ (y₀ m₀ : CellBoundary 3) (V₂ V₃ : Set (CellBoundary 3)),
        IsOpen V₂ → IsOpen V₃ → y₀ ∈ V₂ → m₀ ∈ V₃ →
        (∀ y m,
          (T₂ (⟨0, by rw [norm_zero]; exact beltNormalRadius_pos _⟩,y)).val =
            (Ts (⟨0, by rw [norm_zero]; have := beltNormalRadius_pos (indexThreeChart F p₃ hk3); positivity⟩,m)).val →
          y = y₀ ∧ m = m₀) →
        ∃ e₂ e₃ : ℝ,
          0 < e₂ ∧ e₂ < handleRadius (indexTwoChart F p₂ hk2) ∧
          e₂ < Real.sqrt (3*C₂.scales.b/4) ∧
          0 < e₃ ∧ e₃ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
          e₃ < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s ∧
          ∀ (n₂ : NormalBall (handleRadius (indexTwoChart F p₂ hk2))) y
            (n₃ : NormalBall (9/8 * handleRadius (indexThreeChart F p₃ hk3))) m,
            ‖n₂.val‖ ≤ e₂ → ‖n₃.val‖ ≤ e₃ →
            (T₂ (n₂,y)).val = (Ts (n₃,m)).val → y ∈ V₂ ∧ m ∈ V₃

end Poincare4D.ActualCompactTubeIsolation
#print Poincare4D.ActualCompactTubeIsolation.cutTubeIsolationRawTarget
