import CorrectionTarget
import CollarTarget

/-!
# CL-ACTUAL-MARKED-ANNULAR-COMPARISON: frozen raw targets

The WHOLE closed-parameter comparison of the two ORIGINAL marked tubes, on the SAME N4d.1/N4d.3 package. These are
the full attaching tube `Ts` with the old closed radius `κ₃` (the `Θ₃` incoming face) and the full belt tube `T₂` with
the old closed radius `κ₂` (the `Θ₂` free face). The consumer is N4, the meridian reparametrization feeding the
marked 2/3 cancellation (M3/N6).

**The one comparison isotopy.**

`A t = (B₂ t)⁻¹ ∘ J t ∘ Ψ t ∘ B₃ t`

- `B₃` is the N4d.4a radial transport of the attaching tube, `κ₃ → e₃`;
- `Ψ` is the N4c straightening and `J` the N4d.3 correction;
- `(B₂)⁻¹` UNDOES the N4d.4a radial transport of the belt tube, `κ₂ → e₂`;
- `e₂, e₃` are the N4d.3 overlap radii.

The two radial transports are NEVER asserted to agree anywhere: they enter only through their own endpoint laws, on
their own tube parameters.

**The comparison (`annularLaws`).** UNDER the explicit N5 premise (the global zero-section singleton, whose Whitney/DET
producer is owned elsewhere and is NOT discharged), for EVERY old `‖z‖ ≤ κ₃`, every `m`, every old `‖N‖ ≤ κ₂` and every
`y`:

`A 1 (Ts(z, m)) = T₂(N, y)  ↔  y = ξ⁻¹(B₀((e₃/κ₃) z)) ∧ m = m((H⁻¹((e₂/κ₂) N, (e₃/κ₃) z)).1)`

So after `A 1`, the WHOLE old attaching tube meets the WHOLE old belt tube EXACTLY in the product square
`{T₂(N, ξ⁻¹(B₀ w)) : ‖N‖ ≤ κ₂, ‖w‖ ≤ e₃}`, pointwise matched to the ORIGINAL attaching parameters through the
transported sphere parameter `H⁻¹`. In particular, the attaching sphere meets the whole belt tube in EXACTLY the
meridian disk `{T₂(N, y₀)}`.

**Support.** `A` has ONE compact support `S = K₂ ∪ Q ∪ P ∪ K₃`:
- the belt-tube radial region;
- the straightening support;
- the correction support;
- the attaching-tube radial region.

Remote cells are protected ONLY conditionally: a set disjoint from `S` is fixed.

**The raw consumer** is the frozen N4d.3 raw text word for word. Inside the SAME N5 branch it adds this comparison:
- on the SAME `Θ₂`, `Θ₃`, `H₂`, `L`, for every closed ORIGINAL incoming and outgoing point;
- with both physical ends fixed;
- its SAME-`W` corollary through the SAME-`B₃` N4d.4c collar.

NOT claimed:
- N5;
- protection of other original cells (only the conditional fixing);
- the identification of the explicit square reparametrization with the reference pair model (framing);
- the cancellation itself (N6);
- the original theorem.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedAnnularComparison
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

/-- **The whole closed-parameter annular comparison laws.** -/
def annularLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ : CellBoundary 3) (κ₂ κ₃ : ℝ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
      (normalDomain O₂ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val) hσ) E2 ∞)
    (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞)
    (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X)
    (Γ : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (J : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (P : Set X)
    (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (e₂ e₃ : ℝ)
    (Rr₂ : ℝ) (Φ₂ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (B₂ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (K₂ : Set X)
    (Rr₃ : ℝ) (Φ₃ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (B₃ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (K₃ : Set X)
    (A : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (S : Set X) : Prop :=
  -- the two single-tube radial transports, EACH its own N4d.4a construction, never asserted to agree
  radialTransportLaws e₂ κ₂ r₂ Rr₂ Φ₂ ∧ nativeTransportLaws O₂ T₂ e₂ κ₂ Rr₂ Φ₂ B₂ K₂ ∧
  radialTransportLaws e₃ κ₃ r₃ Rr₃ Φ₃ ∧ nativeTransportLaws Os Ts e₃ κ₃ Rr₃ Φ₃ B₃ K₃ ∧
  -- the ONE comparison isotopy and its literal inverse
  (∀ (t : ℝ) (x : X), A t x = (B₂ t).symm (J t (Ψ t (B₃ t x)))) ∧
  (∀ (t : ℝ) (x : X), (A t).symm x = (B₃ t).symm ((Ψ t).symm ((J t).symm (B₂ t x)))) ∧
  A 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => A q.1 q.2) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × X => (A q.1).symm q.2) ∧
  -- ONE compact support; remote carriers protected ONLY conditionally
  S = ((K₂ ∪ Q) ∪ P) ∪ K₃ ∧ IsCompact S ∧
  (∀ (t : ℝ) (x : X), x ∉ S → A t x = x ∧ (A t).symm x = x) ∧
  (∀ Z : Set X, Disjoint Z S → ∀ (t : ℝ), ∀ x ∈ Z, A t x = x ∧ (A t).symm x = x) ∧
  -- the WHOLE comparison: EVERY old attaching parameter against EVERY old belt parameter
  (∀ (z : E2) (hz : ‖z‖ < r₃) (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3),
    ‖z‖ ≤ κ₃ → ‖N‖ ≤ κ₂ →
    ((e₂ / κ₂) • N, (e₃ / κ₃) • z) ∈ H.target ∧ H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z) ∈ H.source ∧
    (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).2 = (e₃ / κ₃) • z ∧
    (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1 ∈ R.target ∧ normalBlock Γ 0 ((e₃ / κ₃) • z) ∈ ξ.target ∧
    (A 1 (Ts (⟨z, hz⟩, m)).val = (T₂ (⟨N, hN⟩, y)).val ↔
      y = ξ.symm (normalBlock Γ 0 ((e₃ / κ₃) • z)) ∧
      m = (R.symm (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1).val)) ∧
  -- the attaching sphere meets the WHOLE old belt tube in EXACTLY the meridian disk
  (∀ (m : CellBoundary 3) (N : E2) (hN : ‖N‖ < r₂) (y : CellBoundary 3), ‖N‖ ≤ κ₂ →
    (A 1 (Ts (⟨0, h03⟩, m)).val = (T₂ (⟨N, hN⟩, y)).val ↔
      y = y₀ ∧ m = (R.symm (H.symm ((e₂ / κ₂) • N, 0)).1).val))

/-- **Generic.** The SAME N4d.1/N4d.3 package for every room, and, UNDER the explicit N5 premise, the whole
closed-parameter annular comparison. -/
def annularComparisonTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r₂ r₃ : ℝ} (O₂ : Opens X) (T₂ : NormalSphereProduct r₂ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O₂)
    (Os : Opens X) (Ts : NormalSphereProduct r₃ ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
    (h0 : ‖(0 : E2)‖ < r₂) (h03 : ‖(0 : E2)‖ < r₃)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h03⟩, m)).val))
    (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O₂ T₂ ⟨0, h0⟩ y₀ = (Ts (⟨0, h03⟩, m₀)).val)
    (κ₂ κ₃ : ℝ), 0 < κ₂ → 0 < κ₃ → κ₂ < r₂ → κ₃ < r₃ →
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
        -- N5, visibly separate: the GLOBAL zero-section singleton is a PREMISE, never produced here
        ((∀ y m : CellBoundary 3, normalSlice O₂ T₂ ⟨0, h0⟩ y = (Ts (⟨0, h03⟩, m)).val → y = y₀ ∧ m = m₀) →
          ∃ e₂ e₃ : ℝ, overlapLaws O₂ T₂ Os Ts h03 hσ κ₂ κ₃ R ξ Ψ Γ J η H e₂ e₃ ∧
            ∃ (Rr₂ : ℝ) (Φ₂ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (B₂ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (K₂ : Set X)
              (Rr₃ : ℝ) (Φ₃ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (B₃ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (K₃ : Set X)
              (A : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (S : Set X),
              annularLaws O₂ T₂ Os Ts h03 hσ y₀ κ₂ κ₃ R ξ Ψ Q Γ J P H e₂ e₃ Rr₂ Φ₂ B₂ K₂ Rr₃ Φ₃ B₃ K₃ A S)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **Raw consumer** on the SAME original N3/N4a witnesses: the frozen N4d.3 raw text, with the WHOLE closed-parameter
annular comparison and its SAME-`W` corollary added inside the SAME N5 branch. -/
def annularComparisonRawTarget : Prop :=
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
                      ∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : E2) (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
                        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet)
                        (N' : E2) (y : CellBoundary 3) (hκ : N' ∈ Metric.closedBall (0 : E2) (Real.sqrt (3*C₂.scales.b/4))),
                        (Hc 1 (H₂ (L.symm ⟨_, h⟩)).val =
                            (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨N', hκ⟩, y)).val⟩)).val ↔
                          y = ξ.symm (normalBlock Γ 0 ((e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)) ∧
                          m = (R.symm (H.symm ((e₂ / (Real.sqrt (3*C₂.scales.b/4))) • N', (e₃ / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z)).1).val))

end Poincare4D.ActualMarkedAnnularComparison

#print axioms Poincare4D.ActualMarkedAnnularComparison.annularComparisonTarget
#print axioms Poincare4D.ActualMarkedAnnularComparison.annularComparisonRawTarget
