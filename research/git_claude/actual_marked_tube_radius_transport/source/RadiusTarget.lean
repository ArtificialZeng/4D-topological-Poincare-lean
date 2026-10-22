import StraighteningTarget

/-!
# CL-ACTUAL-MARKED-TUBE-RADIUS-TRANSPORT (N4d.4a): frozen raw targets

Actual transport of an OLD closed normal disk of radius `κ` onto a new closed disk of radius `e < κ`. It is done by
a genuine C∞ radial isotopy of the ACTUAL `E2`, compactly supported inside `ball 0 r`, and lifted through a genuine
native normal sphere tube. The old radius is NOT renamed as the new one, and nothing is claimed at the old radius
except the exact transport formula.

- `radialTransportLaws e κ r Rr Φ` (Euclidean, for `0 < e < κ < Rr < r`). `Φ : ℝ → (E2 ≃ₘ E2)` satisfies:
  - jointly C∞, with jointly C∞ inverse, `Φ 0 = id`, and `Φ t 0 = 0` at all times;
  - the identity, forward and inverse, at all times off the compact `closedBall 0 Rr ⊆ ball 0 r`;
  - at EVERY time, a positive radial scaling `Φ t z = l • z` with `e/κ ≤ l ≤ 1` (no reflection), and the inverse
    likewise;
  - `ball 0 r` is preserved;
  - at time `1`: `Φ 1 z = (e/κ) • z` on the WHOLE closed `κ`-disk, `(Φ 1)⁻¹ w = (κ/e) • w` on the closed `e`-disk,
    and the closed `κ`-disk is mapped ONTO the closed `e`-disk.
- `nativeTransportLaws O T e κ Rr Φ Ψ K`, for a genuine tube `T : NormalSphereProduct r ≃ₘ O`. `Ψ : ℝ → (X ≃ₘ X)`
  satisfies:
  - jointly C∞, with jointly C∞ inverse, and `Ψ 0 = id`;
  - ONE compact support `K = T(closed Rr-tube) ⊆ O`;
  - at ALL times the exact native formula `Ψ t (T(n, y)) = T(Φ t n, y)` and its inverse: it acts in the normal
    factor only and preserves the WHOLE sphere factor;
  - the ENTIRE zero sphere is fixed pointwise;
  - at time `1`: `Ψ 1 (T(z, y)) = T((e/κ) • z, y)` for every `‖z‖ ≤ κ` and every `y`, the inverse formula on the closed
    `e`-tube, and the image of the WHOLE closed `κ`-tube is EXACTLY the closed `e`-tube.
- `radiusTransportRawTarget`. On the SAME N3/N4a witnesses, with every N4d.1 mark retained, EACH of the two tubes is
  transported as its own named construction:
  - the attaching tube `Ts` at its old radius `κ₃`;
  - the belt tube `T₂` at its old radius `κ₂` (with `κ₂ < r₂` PROVED from the crossing's rounding data);
  - both physical ends fixed;
  - the exact readings of EVERY old closed `Θ₃` (resp. `Θ₂`) parameter after the transport, and back.

NOT claimed:
- that the two transports can be applied simultaneously preserving their joint overlap;
- protection of other original cells;
- N5, collar reinsertion or cancellation.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMarkedTubeRadiusTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport NormalTubeParallelTransversality
open TransverseSphereIntersections ActualMeridianLocalNormalForm
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- **N4d.4a, Euclidean laws** of an actual radial transport of the closed `κ`-disk onto the closed `e`-disk. -/
def radialTransportLaws (e κ r Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) : Prop :=
  κ < Rr ∧ Rr < r ∧
  ContDiff ℝ ∞ (fun q : ℝ × E2 => Φ q.1 q.2) ∧ ContDiff ℝ ∞ (fun q : ℝ × E2 => (Φ q.1).symm q.2) ∧
  Φ 0 = Diffeomorph.refl 𝓘(ℝ,E2) E2 ∞ ∧
  (∀ t : ℝ, Φ t 0 = 0) ∧
  -- the identity, at all times, off the compact `closedBall 0 Rr ⊆ ball 0 r`
  (∀ (t : ℝ) (z : E2), Rr ≤ ‖z‖ → Φ t z = z ∧ (Φ t).symm z = z) ∧
  -- at EVERY time a positive radial scaling: no reflection
  (∀ (t : ℝ) (z : E2), ∃ l : ℝ, e / κ ≤ l ∧ l ≤ 1 ∧ Φ t z = l • z) ∧
  (∀ (t : ℝ) (z : E2), ∃ l : ℝ, 1 ≤ l ∧ l ≤ κ / e ∧ (Φ t).symm z = l • z) ∧
  -- `ball 0 r` is preserved at all times
  (∀ (t : ℝ) (z : E2), ‖z‖ < r ↔ ‖Φ t z‖ < r) ∧
  -- the endpoint: the WHOLE closed `κ`-disk is scaled by `e/κ` ONTO the closed `e`-disk
  (∀ z : E2, ‖z‖ ≤ κ → Φ 1 z = (e / κ) • z) ∧
  (∀ w : E2, ‖w‖ ≤ e → (Φ 1).symm w = (κ / e) • w) ∧
  Φ 1 '' Metric.closedBall (0 : E2) κ = Metric.closedBall (0 : E2) e

/-- **N4d.4a (Euclidean).** For EVERY real `0 < e < κ < r`. -/
def radialTransportTarget : Prop :=
  ∀ e κ r : ℝ, 0 < e → e < κ → κ < r →
    ∃ (Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)), radialTransportLaws e κ r Rr Φ

/-- **N4d.4a, native laws** of the lift of `Φ` through a genuine normal sphere tube `T`. -/
def nativeTransportLaws {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {r : ℝ}
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O) (e κ Rr : ℝ)
    (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (K : Set X) : Prop :=
  Ψ 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => Ψ z.1 z.2) ∧
  ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2) ∧
  -- ONE compact support inside `O`: the image of the closed `Rr`-normal tube
  IsCompact K ∧ K ⊆ (O : Set X) ∧
  (∀ x : X, x ∈ K ↔ ∃ w : NormalSphereProduct r, ‖w.1.val‖ ≤ Rr ∧ (T w).val = x) ∧
  (∀ (t : ℝ) (x : X), x ∉ K → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
  -- the exact native formula at ALL times, in the normal factor only
  (∀ (t : ℝ) (w : NormalSphereProduct r), ∃ h : ‖Φ t w.1.val‖ < r,
    Ψ t (T w).val = (T (⟨Φ t w.1.val, h⟩, w.2)).val) ∧
  (∀ (t : ℝ) (w : NormalSphereProduct r), ∃ h : ‖(Φ t).symm w.1.val‖ < r,
    (Ψ t).symm (T w).val = (T (⟨(Φ t).symm w.1.val, h⟩, w.2)).val) ∧
  -- `O` and the WHOLE sphere factor are preserved
  (∀ (t : ℝ) (x : X) (hx : x ∈ O), ∃ hx' : Ψ t x ∈ O, (T.symm ⟨Ψ t x, hx'⟩).2 = (T.symm ⟨x, hx⟩).2) ∧
  (∀ (t : ℝ) (x : X) (hx : x ∈ O), ∃ hx' : (Ψ t).symm x ∈ O,
    (T.symm ⟨(Ψ t).symm x, hx'⟩).2 = (T.symm ⟨x, hx⟩).2) ∧
  -- the ENTIRE zero sphere is fixed pointwise
  (∀ (t : ℝ) (y : CellBoundary 3) (h0 : ‖(0 : E2)‖ < r),
    Ψ t (T (⟨0, h0⟩, y)).val = (T (⟨0, h0⟩, y)).val ∧ (Ψ t).symm (T (⟨0, h0⟩, y)).val = (T (⟨0, h0⟩, y)).val) ∧
  -- the endpoint on the WHOLE closed `κ`-tube, and the inverse on the closed `e`-tube
  (∀ (z : E2) (hz : ‖z‖ < r) (y : CellBoundary 3), ‖z‖ ≤ κ → ∃ h : ‖(e / κ) • z‖ < r,
    Ψ 1 (T (⟨z, hz⟩, y)).val = (T (⟨(e / κ) • z, h⟩, y)).val ∧
    (Ψ 1).symm (T (⟨(e / κ) • z, h⟩, y)).val = (T (⟨z, hz⟩, y)).val) ∧
  (∀ (w : E2) (hw : ‖w‖ < r) (y : CellBoundary 3), ‖w‖ ≤ e → ∃ h : ‖(κ / e) • w‖ < r,
    (Ψ 1).symm (T (⟨w, hw⟩, y)).val = (T (⟨(κ / e) • w, h⟩, y)).val) ∧
  -- the image of the WHOLE closed `κ`-tube is EXACTLY the closed `e`-tube
  Ψ 1 '' {x | ∃ w : NormalSphereProduct r, ‖w.1.val‖ ≤ κ ∧ (T w).val = x} =
    {x | ∃ w : NormalSphereProduct r, ‖w.1.val‖ ≤ e ∧ (T w).val = x}

/-- **N4d.4a (native).** The radial transport of ANY genuine native normal sphere tube, for `0 < e < κ < r`. -/
def nativeRadiusTransportTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O) (e κ : ℝ),
    0 < e → e < κ → κ < r →
    ∃ (Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2)) (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (K : Set X),
      radialTransportLaws e κ r Rr Φ ∧ nativeTransportLaws O T e κ Rr Φ Ψ K

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4d.4a raw consumer** on the SAME original N3/N4a witnesses: each old marked tube transported separately. -/
def radiusTransportRawTarget : Prop :=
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
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os),
      -- RETAINED from N4d.1: the SAME N4a tube through the SAME `B₃`, and the strict radius margins
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
        B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
          (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
      0 < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s ∧
      handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s <
        9/8 * handleRadius (indexThreeChart F p₃ hk3) ∧
      0 < Real.sqrt (3*C₂.scales.b/4) ∧ Real.sqrt (3*C₂.scales.b/4) < handleRadius (indexTwoChart F p₂ hk2) ∧
      -- RETAINED: the FULL N3 incoming marking at every closed original `(m, z)`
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
      -- both tube regions are physically interior: they avoid both ends
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
        y ∈ beltTubeOpen U g (indexTwoChart F p₂ hk2) →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      -- (A) the ATTACHING tube, transported from its OLD radius `κ₃` as its own named construction
      (∀ e : ℝ, 0 < e → e < handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s →
        ∃ (Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2))
          (Ψ₃ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (K₃ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
          radialTransportLaws e (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)
            (9/8 * handleRadius (indexThreeChart F p₃ hk3)) Rr Φ ∧
          nativeTransportLaws Os Ts e (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) Rr Φ
            Ψ₃ K₃ ∧
          (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ₃ t x = x ∧ (Ψ₃ t).symm x = x) ∧
          -- EVERY old closed `Θ₃` parameter, after the transport
          (∀ (m : CellBoundary 3) (z : E2) (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
              (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
            (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨z, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
            ∃ (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)
              (h' : ‖(e / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z‖ <
                9/8 * handleRadius (indexThreeChart F p₃ hk3)),
              Ψ₃ 1 (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ :
                  FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
                (Ts (⟨(e / (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)) • z, h'⟩, m)).val) ∧
          -- and EVERY point of the new closed `e`-tube is an old `Θ₃` point
          (∀ (m : CellBoundary 3) (w : E2) (hwr : ‖w‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3)), ‖w‖ ≤ e →
            ∃ (hz : ((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e) • w ∈
                Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
                  (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
              (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m,
                ⟨((handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s) / e) • w, hz⟩)).val⟩ ∈
                C₃.scales.cut.lowerSet)
              (hlev : g (H₂ (L.symm ⟨_, h⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
              (Ψ₃ 1).symm (Ts (⟨w, hwr⟩, m)).val =
                (⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩ : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))) ∧
      -- (B) the BELT tube, transported from its OLD radius `κ₂` as its own named construction
      (∀ e : ℝ, 0 < e → e < Real.sqrt (3*C₂.scales.b/4) →
        ∃ (Rr : ℝ) (Φ : ℝ → (E2 ≃ₘ⟮𝓘(ℝ,E2), 𝓘(ℝ,E2)⟯ E2))
          (Ψ₂ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (K₂ : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
          radialTransportLaws e (Real.sqrt (3*C₂.scales.b/4)) (handleRadius (indexTwoChart F p₂ hk2)) Rr Φ ∧
          nativeTransportLaws (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
            e (Real.sqrt (3*C₂.scales.b/4)) Rr Φ Ψ₂ K₂ ∧
          (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ₂ t x = x ∧ (Ψ₂ t).symm x = x) ∧
          -- EVERY old closed `Θ₂` parameter, after the transport
          (∀ (n : E2) (y : CellBoundary 3)
            (hκ : n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4))),
            ∃ (hlev : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val =
                c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)
              (h' : ‖(e / Real.sqrt (3*C₂.scales.b/4)) • n‖ < handleRadius (indexTwoChart F p₂ hk2)),
              Ψ₂ 1 (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, (Θ₂.symm (⟨n, hκ⟩, y)).val⟩)).val, hlev⟩ :
                  FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) =
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                  (⟨(e / Real.sqrt (3*C₂.scales.b/4)) • n, h'⟩, y)).val) ∧
          -- and EVERY point of the new closed `e`-tube is an old `Θ₂` point
          (∀ (w : E2) (y : CellBoundary 3) (hwr : ‖w‖ < handleRadius (indexTwoChart F p₂ hk2)), ‖w‖ ≤ e →
            ∃ (hκ : (Real.sqrt (3*C₂.scales.b/4) / e) • w ∈
                Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (3*C₂.scales.b/4)))
              (hlev : g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                (Θ₂.symm (⟨(Real.sqrt (3*C₂.scales.b/4) / e) • w, hκ⟩, y)).val⟩)).val =
                c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2),
              (Ψ₂ 1).symm (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                  (⟨w, hwr⟩, y)).val =
                (⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,
                  (Θ₂.symm (⟨(Real.sqrt (3*C₂.scales.b/4) / e) • w, hκ⟩, y)).val⟩)).val, hlev⟩ :
                  FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))))

end Poincare4D.ActualMarkedTubeRadiusTransport

#print Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws
#print Poincare4D.ActualMarkedTubeRadiusTransport.nativeTransportLaws
#print Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportTarget
#print Poincare4D.ActualMarkedTubeRadiusTransport.nativeRadiusTransportTarget
#print Poincare4D.ActualMarkedTubeRadiusTransport.radiusTransportRawTarget
