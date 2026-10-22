import Collar
import Correction

/-! Frozen NEXT target, not a proof. ONE compatible intersection-corner compression on the SAME N4d.3 package.
No disjoint tube-support premise, no new successful isotopy input. Neither full old-radius matching nor N5 is asserted.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualJointCollarNextSpec
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport NormalTubeParallelTransversality
open TransverseSphereIntersections ActualMeridianLocalNormalForm ActualSupportedMeridianStraightening
open ActualMarkedTubeGerm (straighteningLaws germLaws normalBlock couplingBlock)
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualRelativeMarkedNormalCorrection ActualRegularCollarIsotopyExtension

/-- All-real time parameter, constant at the ends; positive output contraction is explicit. -/
def contraction (lam t : ℝ) : ℝ := 1 - (1-lam) * Real.smoothTransition t

def cornerCompressionLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (m₀ : CellBoundary 3) (_κ₂ _κ₃ : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X))
    (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞)
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (_a₁ _δ : ℝ)
    (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (_P V : Set X) (_r₁ ρ _η : ℝ)
    (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (lam eps d : ℝ) (D : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (S : Set X) : Prop :=
  0 < lam ∧ lam < 1 ∧ 0 < eps ∧ 0 < d ∧ d < ρ ∧
  IsCompact S ∧ S ⊆ V ∧
  D 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => D q.1 q.2) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => (D q.1).symm q.2) ∧
  (∀ t x, x ∉ S → D t x = x ∧ (D t).symm x = x) ∧
  -- Actual original meeting, not an unspecified fixed point.
  (∀ t, D t (Ts (⟨0,h03⟩,m₀)).val = (Ts (⟨0,h03⟩,m₀)).val) ∧
  -- Both COMPLETE cores are preserved as sets, not pointwise.
  (∀ t, D t '' range (normalSlice O₂ T₂ ⟨0,h0⟩) = range (normalSlice O₂ T₂ ⟨0,h0⟩)) ∧
  (∀ t, D t '' range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0,h03⟩,m)).val) =
    range (fun m : CellBoundary 3 => Ψ 1 (Ts (⟨0,h03⟩,m)).val)) ∧
  -- One compatible formula on both axes and their overlap, with the literal inverse.
  (∀ (t : ℝ) (w : E2 × E2), ‖w‖ ≤ eps →
    0 < contraction lam t ∧ contraction lam t ≤ 1 ∧
    w ∈ c.target ∧ contraction lam t • w ∈ c.target ∧
    c.symm w ∈ V ∧ c.symm (contraction lam t • w) ∈ V ∧
    D t (c.symm w) = c.symm (contraction lam t • w) ∧
    (D t).symm (c.symm (contraction lam t • w)) = c.symm w) ∧
  -- Full ORIGINAL normal parameters, not just the zero sphere.
  (∀ (t : ℝ) (n z : E2), ‖n‖ ≤ d → ‖z‖ ≤ d →
    let l := contraction lam t
    let np := (H.symm (l • (Γ (n,z)).1, l • z)).1
    ∃ (hz : ‖z‖ < r₃) (hlz : ‖l • z‖ < r₃)
      (_hN : ‖(Γ (n,z)).1‖ < r₂) (hlN : ‖l • (Γ (n,z)).1‖ < r₂),
    n ∈ R.target ∧ np ∈ R.target ∧ ‖np‖ ≤ ρ ∧ ‖l • z‖ ≤ ρ ∧
    (l • (Γ (n,z)).1, l • z) ∈ H.target ∧
    H.symm (l • (Γ (n,z)).1, l • z) ∈ H.source ∧
    (H.symm (l • (Γ (n,z)).1, l • z)).2 = l • z ∧
    ‖((Γ (n,z)).1, normalBlock Γ 0 z)‖ ≤ eps ∧
    normalBlock Γ 0 z ∈ ξ.target ∧ normalBlock Γ 0 (l • z) ∈ ξ.target ∧
    D t (J 1 (Ψ 1 (Ts (⟨z,hz⟩,(R.symm n).val)).val)) =
      (T₂ (⟨l • (Γ (n,z)).1,hlN⟩,ξ.symm (normalBlock Γ 0 (l • z)))).val ∧
    (D t).symm (T₂ (⟨l • (Γ (n,z)).1,hlN⟩,ξ.symm (normalBlock Γ 0 (l • z)))).val =
      J 1 (Ψ 1 (Ts (⟨z,hz⟩,(R.symm n).val)).val) ∧
    D t (J 1 (Ψ 1 (Ts (⟨z,hz⟩,(R.symm n).val)).val)) =
      J 1 (Ψ 1 (Ts (⟨l • z,hlz⟩,(R.symm np).val)).val) ∧
    (D t).symm (J 1 (Ψ 1 (Ts (⟨l • z,hlz⟩,(R.symm np).val)).val)) =
      J 1 (Ψ 1 (Ts (⟨z,hz⟩,(R.symm n).val)).val)) ∧
  -- Protection is only this honest conditional consequence; no other-cell avoidance is assumed/proved.
  (∀ Z : Set X, Disjoint Z S → ∀ t, ∀ x ∈ Z, D t x = x ∧ (D t).symm x = x)

def cornerCompressionTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O₂ T₂ ⟨0, h0⟩ y₀ = (Ts (⟨0, h03⟩, m₀)).val)
    (κ₂ κ₃ : ℝ), 0 < κ₂ → 0 < κ₃ →
    MeetTransverseAt (normalSlice O₂ T₂ ⟨0, h0⟩) (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) y₀ m₀ h₀ →
    ∃ (hv₀ : (Ts (⟨0, h03⟩, m₀)).val ∈ O₂)
      (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
        (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
      (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X)
      (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2) X (E2 × E2) ∞)
      (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ ε : ℝ),
      straighteningLaws O₂ T₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ Os h0 y₀ m₀ κ₂ hv₀
        R ξ a b Ψ Q ∧
      germLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε ∧
      ∀ W₀ : Set X, IsOpen W₀ → (Ts (⟨0, h03⟩, m₀)).val ∈ W₀ →
      ∃ (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (P V : Set X) (r₁ ρ η : ℝ)
        (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞),
        V ⊆ W₀ ∧
        correctionLaws O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ R ξ Ψ c Γ a₁ δ J P V r₁ ρ η H ∧
        (∃ (lam eps d : ℝ) (D : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (S : Set X),
          cornerCompressionLaws O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ R ξ Ψ c Γ a₁ δ J P V r₁ ρ η H
            lam eps d D S) ∧
        -- N5, visibly separate: the GLOBAL zero-section singleton is a PREMISE, never produced here
        ((∀ y m : CellBoundary 3, normalSlice O₂ T₂ ⟨0, h0⟩ y = (Ts (⟨0, h03⟩, m)).val → y = y₀ ∧ m = m₀) →
          ∃ e₂ e₃ : ℝ, overlapLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ R ξ Ψ Γ J η H e₂ e₃)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4d.3 raw consumer** on the SAME original N3/N4a witnesses: every N4d.1 mark equation retained, the local
corrected marks, and the conditional whole overlap of the ORIGINAL `Θ₂`/`Θ₃` marks. -/
def cornerCompressionRawTarget : Prop :=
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
    (Θ₂ : cutFreeFace F c₂ p₂ ≃ₜ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)) × CellBoundary (5-2)))
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    letI : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
      ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold U g A₀.smooth _
        (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
    ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
      (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2))
      (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)),
      -- RETAINED from N4d.1: the SAME N4a tube through the SAME `B₃`, and the strict radius margin
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
        B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
          (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
      handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
        9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
      -- RETAINED: the FULL N3 incoming marking at every closed original `(m, z)`, nonzero `z` included
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)),
        C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet) ∧
      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, m)).val.val) ∧
      -- RETAINED: the N1 outgoing marking of the SAME belt tube `T₂`
      (∀ (n : E2) (y : CellBoundary 3)
        (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
        (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2)),
        (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
            (⟨n, hn⟩, y)).val.val) ∧
      -- RETAINED: `Os` is physically interior
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      -- at EVERY actual transverse meeting (explicit LOCAL premise; GLOBAL N5 NOT assumed here)
      ∀ (y₀ m₀ : CellBoundary 3)
        (h₀ : normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y₀ =
          (Ts (⟨0, h0⟩, m₀)).val),
        MeetTransverseAt (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩)
          (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) y₀ m₀ h₀ →
        ∃ (hv₀ : (Ts (⟨0, h0⟩, m₀)).val ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
            (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) E2 ∞)
          (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
          (Ψ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (Q : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (c : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E2 × E2)
            (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) (E2 × E2) ∞)
          (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (a₁ δ ε : ℝ),
          straighteningLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ Os h02 y₀ m₀ (Real.sqrt (3*C₂.scales.b/4)) hv₀
            R ξ a b Ψ Q ∧
          germLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
            Os Ts h0 hσ (Real.sqrt (3*C₂.scales.b/4))
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) a b R ξ Ψ c Γ a₁ δ ε ∧
          -- RETAINED: `Ψ` fixes both physical ends
          (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
          -- RETAINED: BOTH original markings through `Γ`
          (∀ n z : E2, ‖n‖ ≤ a₁ → ‖z‖ ≤ δ →
            ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
              (hzr : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
              (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm ((R.symm n).val, ⟨z, hz⟩)).val⟩ ∈
                C₃.scales.cut.lowerSet)
              (hκ : (Γ (n, z)).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
              (hN : ‖(Γ (n, z)).1‖ < handleRadius (indexTwoChart F p₂ hk2)),
              (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨z, hzr⟩, (R.symm n).val)).val.val ∧
              Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val =
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                  (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val ∧
              (Ψ 1).symm (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                  (⟨(Γ (n, z)).1, hN⟩, ξ.symm (Γ (n, z)).2)).val = (Ts (⟨z, hzr⟩, (R.symm n).val)).val ∧
              (Ψ 1 (Ts (⟨z, hzr⟩, (R.symm n).val)).val).val =
                (H₂ (C₂.scales.cut.cellCopy
                  ⟨.inl p₂, (Θ₂.symm (⟨(Γ (n, z)).1, hκ⟩, ξ.symm (Γ (n, z)).2)).val⟩)).val) ∧
          -- N4d.3 for EVERY prescribed open room
          ∀ W₀ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), IsOpen W₀ →
            (Ts (⟨0, h0⟩, m₀)).val ∈ W₀ →
          ∃ (J : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
              FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
            (P' V : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (r₁ ρ η : ℝ)
            (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞),
            V ⊆ W₀ ∧
            correctionLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
              Os Ts h02 h0 hσ m₀ (Real.sqrt (3*C₂.scales.b/4))
              (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) R ξ Ψ c Γ a₁ δ
              J P' V r₁ ρ η H ∧
            (∃ (lam eps d : ℝ)
              (D : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
                FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
              (S : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
              cornerCompressionLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                Os Ts h02 h0 hσ m₀ (Real.sqrt (3*C₂.scales.b/4))
                (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)
                R ξ Ψ c Γ a₁ δ J P' V r₁ ρ η H lam eps d D S ∧
              ∀ (t : ℝ) (n z : E2), ‖n‖ ≤ d → ‖z‖ ≤ d →
                let l := contraction lam t
                ∃ (hz : z ∈ Metric.closedBall (0 : E2)
                    (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                  (h : C₃.scales.cut.allCellMap ⟨.inl p₃,(Θ₃.symm ((R.symm n).val,⟨z,hz⟩)).val⟩ ∈
                    C₃.scales.cut.lowerSet)
                  (hlev : g (H₂ (L.symm ⟨_,h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)
                  (hκ : l • (Γ (n,z)).1 ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4)))
                  (hbelt : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                    (Θ₂.symm (⟨l • (Γ (n,z)).1,hκ⟩,ξ.symm (normalBlock Γ 0 (l • z)))).val⟩)).val =
                    c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                let aPoint : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) :=
                  ⟨(H₂ (L.symm ⟨_,h⟩)).val,hlev⟩
                let bPoint : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) :=
                  ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                    (Θ₂.symm (⟨l • (Γ (n,z)).1,hκ⟩,ξ.symm (normalBlock Γ 0 (l • z)))).val⟩)).val,hbelt⟩
                D t (J 1 (Ψ 1 aPoint)) = bPoint ∧ (D t).symm bPoint = J 1 (Ψ 1 aPoint)) ∧
            -- `J` fixes both physical ends
            (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
              (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) →
                J t x = x ∧ (J t).symm x = x) ∧
            -- the LOCAL corrected original marks at every small `(n, z)` (no N5)
            (∀ n z : E2, ‖n‖ ≤ ρ → ‖z‖ ≤ ρ →
              ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                  (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm ((R.symm n).val, ⟨z, hz⟩)).val⟩ ∈
                  C₃.scales.cut.lowerSet)
                (hκ : (Γ (n, z)).1 ∈
                  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
                (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                (J 1 (Ψ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                    FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))).val =
                  (H₂ (C₂.scales.cut.cellCopy
                    ⟨.inl p₂, (Θ₂.symm (⟨(Γ (n, z)).1, hκ⟩, ξ.symm (normalBlock Γ 0 z))).val⟩)).val) ∧
            -- N5, visibly separate: the whole overlap and the ORIGINAL marks at every small `(N, z)`
            ((∀ y m : CellBoundary 3, normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                ⟨0, h02⟩ y = (Ts (⟨0, h0⟩, m)).val → y = y₀ ∧ m = m₀) →
              ∃ e₂ e₃ : ℝ,
                overlapLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                  (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                    (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                  Os Ts h0 hσ (Real.sqrt (3*C₂.scales.b/4))
                  (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) R ξ Ψ Γ J η H e₂ e₃ ∧
                ∀ N' z : E2, ‖N'‖ ≤ e₂ → ‖z‖ ≤ e₃ →
                  ∃ (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                    (h : C₃.scales.cut.allCellMap
                      ⟨.inl p₃, (Θ₃.symm ((R.symm (H.symm (N', z)).1).val, ⟨z, hz⟩)).val⟩ ∈
                      C₃.scales.cut.lowerSet)
                    (hκ : N' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
                    (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                    (J 1 (Ψ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                        FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))).val =
                      (H₂ (C₂.scales.cut.cellCopy
                        ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, ξ.symm (normalBlock Γ 0 z))).val⟩)).val)

end Poincare4D.ActualJointCollarNextSpec

#print axioms Poincare4D.ActualJointCollarNextSpec.cornerCompressionTarget
#print axioms Poincare4D.ActualJointCollarNextSpec.cornerCompressionRawTarget
