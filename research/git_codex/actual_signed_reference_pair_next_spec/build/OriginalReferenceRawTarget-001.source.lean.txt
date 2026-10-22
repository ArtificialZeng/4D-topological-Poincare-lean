import OriginalReferenceCapsTarget

/-! Frozen SAME-original-W consumer. This retains the prior raw statement in full
and adds signed reference-cap data after the retained signed-belt conjunct inside the SAME Fh/Eh/Hc witness scope.
The actual Θ₂ point is evaluated at Kb.symm y, explicitly recording its source
reparametrization. The old Θ₃ law remains verbatim. Only pointwise reference-cap transfer is newly required; the full relative adjunction
is NOT assumed or asserted; N5 remains an explicit upstream premise. -/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSignedReferencePairRaw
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


open ActualRelativeMarkedNormalCorrection ActualRegularCollarIsotopyExtension ActualMarkedTubeRadiusTransport

open Poincare4D.ActualAttachingHandleReparam Poincare4D.ActualMarkedAnnularComparison
open Poincare4D.ActualSignedBeltDisk
open Poincare4D.ActualSignedReferencePairNextSpec
open DifferentialGeometry.Topology.Handle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **The SAME-witness original consumer.** The frozen annular raw text word for word, with ONE retained N3 conjunct
(the `Θ₃` inverse coordinates) and ONE added conjunct inside the SAME collar scope (the attaching-handle reparametrization
of the ORIGINAL index-three handle). -/
def signedReferencePairRawTarget : Prop :=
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
      -- RETAINED from N3/N2: the ORIGINAL `IncomingParameter` inverse coordinates of `Θ₃`
      (∀ w : CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3))) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s),
        ((Θ₃.symm w).val.1 : EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
            (negTransport3 hk3).symm (w.1 : EuclideanSpace ℝ (Fin 3)) ∧
          ((Θ₃.symm w).val.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
            (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)⁻¹ • (posTransport3 hk3).symm (w.2 : EuclideanSpace ℝ (Fin (5-3)))) ∧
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
                (∀ N' z : E2, ‖N'‖ ≤ e₂ → ‖z‖ ≤ e₃ →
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
                        ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, ξ.symm (normalBlock Γ 0 z))).val⟩)).val) ∧
                -- the WHOLE closed-parameter annular comparison: the TWO single-tube radial transports and ONE isotopy `A`
                ∃ (Rr₂ : ℝ) (Φ₂ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (B₂ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
                  (K₂ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (Rr₃ : ℝ) (Φ₃ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2))
                  (B₃' : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (K₃ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
                  (A : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) (S : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
                  annularLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                    (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
                    Os Ts h0 hσ y₀ (Real.sqrt (3*C₂.scales.b/4)) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) R ξ Ψ Q Γ J P' H e₂ e₃ Rr₂ Φ₂ B₂ K₂ Rr₃ Φ₃ B₃' K₃ A S ∧
                  -- `A` fixes both physical ends
                  (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) →
                    A t x = x ∧ (A t).symm x = x) ∧
                  -- EVERY closed ORIGINAL `Θ₃` incoming point against EVERY closed ORIGINAL `Θ₂` outgoing cell point, on the level
                  (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                    (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                    (N' : E2) (y : CellBoundary 3) (hκ : N' ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4))),
                    ∃ (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))
                      (hbelt : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, y)).val⟩)).val = (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
                    (A 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
                        (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, y)).val⟩)).val, hbelt⟩ : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) ↔
                      y = ξ.symm (normalBlock Γ 0 ((e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)) ∧
                      m = (R.symm (H.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N', (e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)).1).val)) ∧
                  -- the SAME-`W` corollary: a collar from the SAME `B₃` flow, and THIS `A` extended to the original `W`
                  ∃ (α β : ℝ) (Ocol : Opens (CappedCylinder (U:Set P)))
                    (Fc : (collarInterval α β × FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) ≃ₘ⟮𝓘(ℝ,ℝ).prod (𝓡∂ 4), nativeModel⟯ Ocol),
                    lo₃ < α ∧ α < (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ∧ (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) < β ∧ β < hi₃ ∧
                    (∀ y : CappedCylinder (U:Set P), y ∈ Ocol ↔ g y ∈ Ioo α β) ∧
                    (∀ p : collarInterval α β × FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
                      (Fc p).val = B₃.dynamics.flow p.2.val ((c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) - p.1.val) ∧ g (Fc p).val = p.1.val) ∧
                    ∃ (sMinus sPlus : ℝ) (χ : ℝ → ℝ) (Hc : ℝ → (CappedCylinder (U:Set P) ≃ₘ⟮nativeModel, nativeModel⟯ CappedCylinder (U:Set P))),
                      collarExtensionLaws Ocol Fc (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) S A sMinus sPlus χ Hc ∧
                      (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), g (Hc t y) = g y) ∧
                      (∀ (t : ℝ) (y : CappedCylinder (U:Set P)), (y ∈ range (bottom (U:Set P)) ∨ y ∈ range (top (U:Set P))) →
                        Hc t y = y ∧ (Hc t).symm y = y) ∧
                      (∀ (t : ℝ) (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)), Hc t x.val = (A t x).val ∧ (Hc t).symm x.val = ((A t).symm x).val) ∧
                      -- the WHOLE ORIGINAL marked comparison, literally in the original `W`
                      (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                        (N' : E2) (y : CellBoundary 3) (hκ : N' ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4))),
                        (Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =
                            (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, y)).val⟩)).val ↔
                          y = ξ.symm (normalBlock Γ 0 ((e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)) ∧
                          m = (R.symm (H.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N', (e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)).1).val)) ∧
                      -- the SAME-witness nonlinear attaching-handle reparametrization (the sealed spec laws)
                      ∃ (Fh : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (Eh : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
                        handleReparamLaws (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) R H (Real.sqrt (3*C₂.scales.b/4)) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) e₂ e₃ Fh Eh ∧
                        -- the reparametrized source: the PRODUCT form of the whole old-radius incidence, at level `s`
                        (∀ (m : CellBoundary 3) (z : E2) (hz : ‖z‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
                          (N' : E2) (hN : ‖N'‖ < handleRadius (indexTwoChart F p₂ hk2)) (y : CellBoundary 3),
                          ‖z‖ ≤ (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) → ‖N'‖ ≤ (Real.sqrt (3*C₂.scales.b/4)) →
                          (A 1 (Ts (⟨z, hz⟩, (Fh (m, z)).1)).val = ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) (⟨N', hN⟩, y)).val ↔
                            y = ξ.symm (normalBlock Γ 0 ((e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)) ∧ m = (R.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N')).val)) ∧
                      -- NEW, in THIS SAME Fh/Eh and Hc package: signed belt normalization.
                      -- N5 is still the original explicit implication above.
                      (∃ (negative : Bool) (ell : ℝ) (Kb : CellBoundary 3 ≃ₜ CellBoundary 3)
                        (Eb : StandardHandle 2 3 ≃ₜ StandardHandle 2 3),
                        signedBeltDiskLaws ξ (normalBlock Γ 0) e₃ negative ell Kb Eb ∧
                          Metric.closedBall (0:E2) e₂ ⊆ R.target ∧
                          (∃ (Kcap₂ Kcap₃ : CellBoundary 3 ≃ₜ CellBoundary 3)
                            (Ecap₂ : StandardHandle 2 3 ≃ₜ StandardHandle 2 3)
                            (Ecap₃ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2),
                            referenceCapLaws _ ξ R ell e₂ Kcap₂ Kcap₃ ∧
                            wholeHandleCapLaws Kcap₂ Kcap₃ Ecap₂ Ecap₃) ∧
                        ∀ (m : CellBoundary 3) (w : ClosedCell 2),
                          ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0:E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                            (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                              (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                            ∀ (N' : E2) (y : CellBoundary 3)
                              (hκ : N' ∈ Metric.closedBall (0:E2) (Real.sqrt (3*C₂.scales.b/4))),
                              ((Hc 1 (H₂ (L.symm ⟨_, h⟩)).val) = (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, Kb.symm y)).val⟩)).val ↔
                                y = ξ.symm (ell • signedParameter negative (w : E2)) ∧
                                m = (R.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N')).val)) ∧
                        -- the WHOLE ORIGINAL index-three handle: EVERY standard attaching point `(m, w)`, nonzero normal included
                        ∀ (m : CellBoundary 3) (w : ClosedCell 2),
                          ∃ (hw : (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2) ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                            (h : C₃.scales.cut.allCellMap ⟨.inl p₃,
                              (Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
                            -- the reparametrized ORIGINAL cell point has EXACTLY the `Eh`-moved standard handle coordinates
                            ((Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val.1 :
                                EuclideanSpace ℝ (Fin (F.interior.k p₃.val))) =
                              (negTransport3 hk3).symm ((Eh (cellBoundaryInclusion 3 m, w)).1 : EuclideanSpace ℝ (Fin 3)) ∧
                            ((Θ₃.symm ((Fh (m, (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2))).1, ⟨(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2), hw⟩)).val.2 :
                                EuclideanSpace ℝ (Fin (5-F.interior.k p₃.val))) =
                              (posTransport3 hk3).symm ((Eh (cellBoundaryInclusion 3 m, w)).2 : EuclideanSpace ℝ (Fin 2)) ∧
                            -- and its incidence in `W` with EVERY closed ORIGINAL `Θ₂` outgoing cell point is the PRODUCT law
                            ∀ (N' : E2) (y : CellBoundary 3) (hκ : N' ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4))),
                              (Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =
                                  (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, y)).val⟩)).val ↔
                                y = ξ.symm (normalBlock Γ 0 ((e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • ((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) • (w : E2)))) ∧
                                m = (R.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N')).val))

end Poincare4D.ActualSignedReferencePairRaw

#print axioms Poincare4D.ActualSignedReferencePairRaw.signedReferencePairRawTarget
