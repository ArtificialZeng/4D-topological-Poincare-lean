import MeridianTarget
import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.IsotopyExtension
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-!
# CL-ACTUAL-SUPPORTED-MERIDIAN-STRAIGHTENING (N4c): frozen raw targets

A compactly supported, vector-valued, local meridian straightening on the SAME native level, from the explicit LOCAL
transverse meeting of N4b. The global N5 singleton is NOT assumed.

Write `h(n) := meridianGraph O T σ hσ R n`, the literal N4b graph coordinate: the belt-sphere coordinate of the SAME
`σ(m(n))` with `m(n) = (R⁻¹ n).val`.

- `supportedStraighteningTarget` (generic, any 4-manifold level `X` with boundary; `X` is NOT assumed boundaryless).
  Given a tube `T : NormalSphereProduct r ≃ₘ O`, a smooth `σ : S² → X`, an open `Os ∋ σ m₀`, a transverse meeting
  `normalSlice O T 0 y₀ = σ m₀` and any bound `κ > 0`, it produces:
  - N4b's `R` with all its laws;
  - a centered chart `ξ` of `S²`, with `ξ y₀ = 0`;
  - output radii `0 < a < min κ r` and `0 < b`, with `closedBall 0 a ⊆ R.target` and `h(closedBall 0 a) ⊆ ξ.source`;
  - ONE all-real C∞ isotopy `Ψ` of `X`, with jointly C∞ inverse and `Ψ 0 = id`;
  - ONE compact support `Q ⊆ O ∩ Os`, off which `Ψ` and `Ψ⁻¹` are the identity at all times;
  - the WHOLE belt zero slice fixed pointwise, forward and inverse;
  - `O` and its literal first normal coordinate preserved, forward and inverse;
  - the exact straightening law, for `‖n‖ ≤ a`, `‖z‖ ≤ b`, `t ∈ [0,1]`:
    `Ψ t (T(n, ξ⁻¹(ξ(h n) + z))) = T(n, ξ⁻¹((1−t)ξ(h n) + z))`, and the inverse law, with the chart memberships;
  - hence `Ψ 1 (σ(m(n))) = T(n, y₀)` and its inverse, also for every ORIGINAL `v ∈ R.source` with `‖ν v‖ ≤ a`.
- `supportedStraighteningRawTarget` (original-data consumer). The SAME N3 witnesses `C₂, C₃, H₂, R₃, B₃, L, Θ₃` and
  N4a's SAME `Ts` (forward law through the SAME `B₃`) feed the belt tube `T₂ = actualIndexTwoBeltTubeDiffeomorph` of
  `D₂` on the level `s`. It gives:
  - `σ(m) = H₂(L⁻¹⟨allCellMap(Θ₃⁻¹(m, 0))⟩)`;
  - `Os` avoids both physical ends;
  - at EVERY actual transverse meeting (explicit local N5 premise), the generic conclusion with `κ = κ₂ = √(3b₂/4)`;
  - `Ψ` fixes every point of `X` on either physical end;
  - the straightening of the transported N3 attaching sphere, in N3 terms.

The nonzero normal parameters of the attaching tube are NOT asserted to be `(n, n₃)`; the normal-framing/germ
comparison remains open.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSupportedMeridianStraightening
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

/-- The literal N4b graph coordinate: the belt-sphere coordinate of the SAME `σ(m(n))`, with `m(n) = (R⁻¹ n).val`. -/
def meridianGraph {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O) (σ : CellBoundary 3 → X)
    (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ)
    (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalDomain O σ hσ) E2 ∞) (n : E2) : CellBoundary 3 :=
  (T.symm ⟨σ (R.symm n).val, (R.symm n).property⟩).2

/-- **N4c (generic).** The compactly supported local meridian straightening. -/
def supportedStraighteningTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    (σ : CellBoundary 3 → X) (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ) (Os : Opens X)
    (h0 : ‖(0 : E2)‖ < r) (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O T ⟨0, h0⟩ y₀ = σ m₀),
    σ m₀ ∈ Os → ∀ κ : ℝ, 0 < κ →
    MeetTransverseAt (normalSlice O T ⟨0, h0⟩) σ y₀ m₀ h₀ →
    ∃ (hv₀ : σ m₀ ∈ O) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalDomain O σ hσ) E2 ∞)
      (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
      (Ψ : ℝ → (X ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X)) (Q : Set X),
      -- N4b retained: the SAME local inverse of the actual normal reading
      (⟨m₀, hv₀⟩ : normalDomain O σ hσ) ∈ R.source ∧
      (∀ v ∈ R.source, R v = normalReading O T σ hσ v) ∧ R ⟨m₀, hv₀⟩ = 0 ∧
      (∀ n ∈ R.target, normalReading O T σ hσ (R.symm n) = n) ∧
      (∀ v ∈ R.source, R.symm (normalReading O T σ hσ v) = v) ∧
      (∀ n ∈ R.target, ∀ hn : ‖n‖ < r,
        (T (⟨n, hn⟩, meridianGraph O T σ hσ R n)).val = σ (R.symm n).val) ∧
      (R.symm 0).val = m₀ ∧ meridianGraph O T σ hσ R 0 = y₀ ∧
      ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun n => (R.symm n).val) R.target ∧
      ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (meridianGraph O T σ hσ R) R.target ∧
      -- the centered sphere chart and the output radii
      y₀ ∈ ξ.source ∧ ξ y₀ = 0 ∧
      0 < a ∧ a < κ ∧ a < r ∧ 0 < b ∧ Metric.closedBall (0 : E2) a ⊆ R.target ∧
      (∀ n ∈ Metric.closedBall (0 : E2) a, meridianGraph O T σ hσ R n ∈ ξ.source) ∧
      -- ONE all-real native C∞ isotopy from the identity, with one compact support in `O ∩ Os`
      Ψ 0 = Diffeomorph.refl (𝓡∂ 4) X ∞ ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => Ψ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × X => (Ψ z.1).symm z.2) ∧
      IsCompact Q ∧ Q ⊆ (O : Set X) ∧ Q ⊆ (Os : Set X) ∧
      (∀ (t : ℝ) (x : X), x ∉ Q → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
      -- the WHOLE belt zero slice is fixed
      (∀ (t : ℝ) (y : CellBoundary 3), Ψ t (normalSlice O T ⟨0, h0⟩ y) = normalSlice O T ⟨0, h0⟩ y ∧
        (Ψ t).symm (normalSlice O T ⟨0, h0⟩ y) = normalSlice O T ⟨0, h0⟩ y) ∧
      -- `O` and its literal first normal coordinate are preserved
      (∀ (t : ℝ) (x : X) (hx : x ∈ O), ∃ hx' : Ψ t x ∈ O, (T.symm ⟨Ψ t x, hx'⟩).1 = (T.symm ⟨x, hx⟩).1) ∧
      (∀ (t : ℝ) (x : X) (hx : x ∈ O), ∃ hx' : (Ψ t).symm x ∈ O,
        (T.symm ⟨(Ψ t).symm x, hx'⟩).1 = (T.symm ⟨x, hx⟩).1) ∧
      -- the exact local straightening law, with the chart memberships
      (∀ (n z : E2) (t : ℝ), ‖n‖ ≤ a → ‖z‖ ≤ b → t ∈ Icc (0:ℝ) 1 → ∀ hn : ‖n‖ < r,
        ξ (meridianGraph O T σ hσ R n) + z ∈ ξ.target ∧
        (1 - t) • ξ (meridianGraph O T σ hσ R n) + z ∈ ξ.target ∧
        Ψ t (T (⟨n, hn⟩, ξ.symm (ξ (meridianGraph O T σ hσ R n) + z))).val =
          (T (⟨n, hn⟩, ξ.symm ((1 - t) • ξ (meridianGraph O T σ hσ R n) + z))).val ∧
        (Ψ t).symm (T (⟨n, hn⟩, ξ.symm ((1 - t) • ξ (meridianGraph O T σ hσ R n) + z))).val =
          (T (⟨n, hn⟩, ξ.symm (ξ (meridianGraph O T σ hσ R n) + z))).val) ∧
      -- the SAME `σ(m(n))` is straightened onto `T(n, y₀)`
      (∀ n : E2, ‖n‖ ≤ a → ∀ hn : ‖n‖ < r,
        Ψ 1 (σ (R.symm n).val) = (T (⟨n, hn⟩, y₀)).val ∧ (Ψ 1).symm (T (⟨n, hn⟩, y₀)).val = σ (R.symm n).val) ∧
      -- and for every ORIGINAL attaching parameter in the source, through its exact normal reading
      (∀ v ∈ R.source, ‖normalReading O T σ hσ v‖ ≤ a → ∀ hn : ‖normalReading O T σ hσ v‖ < r,
        Ψ 1 (σ v.val) = (T (⟨normalReading O T σ hσ v, hn⟩, y₀)).val ∧
        (Ψ 1).symm (T (⟨normalReading O T σ hσ v, hn⟩, y₀)).val = σ v.val)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4c raw consumer** on the SAME original N3/N4a witnesses, under the explicit LOCAL N5 premise. -/
def supportedStraighteningRawTarget : Prop :=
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
      -- the SAME N4a tube through the SAME `B₃`
      (∀ z : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)), (Ts z).val.val =
        B₃.dynamics.flow ((F.interior.D p₃.val).χ (attachingModelPoint ActualSmoothMorseNormalProducts.three_le_five
          (Real.sqrt (2*C₃.scales.cut.δ)) z.1.val z.2))
          (c₃ - C₃.scales.cut.δ - (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))) ∧
      -- `σ` IS the SAME downward-transported original N3 attaching sphere
      (∀ (m : CellBoundary 3) (hz : (0 : EuclideanSpace ℝ (Fin (5-3))) ∈ Metric.closedBall 0
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨0, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨0, h0⟩, m)).val.val) ∧
      -- `Os` is physically interior: it avoids both ends
      (∀ y : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2), y ∈ Os →
        y.val ∉ range (bottom (U:Set P)) ∧ y.val ∉ range (top (U:Set P))) ∧
      -- N4c at EVERY actual transverse meeting (explicit LOCAL N5 premise)
      ∀ (y₀ m₀ : CellBoundary 3)
        (h₀ : normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y₀ =
          (Ts (⟨0, h0⟩, m₀)).val),
        MeetTransverseAt (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩)
          (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) y₀ m₀ h₀ →
        ∃ (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2)
            (normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) E2 ∞)
          (ξ : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (CellBoundary 3) E2 ∞) (a b : ℝ)
          (Ψ : ℝ → (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯
            FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
          (Q : Set (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2))),
          (R.symm 0).val = m₀ ∧ y₀ ∈ ξ.source ∧ ξ y₀ = 0 ∧
          0 < a ∧ a < Real.sqrt (3*C₂.scales.b/4) ∧ a < handleRadius (indexTwoChart F p₂ hk2) ∧ 0 < b ∧
          Metric.closedBall (0 : E2) a ⊆ R.target ∧
          Ψ 0 = Diffeomorph.refl (𝓡∂ 4) _ ∞ ∧
          ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × _ => Ψ z.1 z.2) ∧
          ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun z : ℝ × _ => (Ψ z.1).symm z.2) ∧
          IsCompact Q ∧ Q ⊆ (beltTubeOpen U g (indexTwoChart F p₂ hk2) : Set _) ∧ Q ⊆ (Os : Set _) ∧
          (∀ t x, x ∉ Q → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
          -- both physical ends of `X` are fixed
          (∀ t (x : FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)),
            (x.val ∈ range (bottom (U:Set P)) ∨ x.val ∈ range (top (U:Set P))) → Ψ t x = x ∧ (Ψ t).symm x = x) ∧
          -- the WHOLE original belt zero slice is fixed
          (∀ t (y : CellBoundary 3),
            Ψ t (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y) =
              normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
                (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                  (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y) ∧
          -- the transported N3 attaching sphere at `m(n)` is straightened onto `T₂(n, y₀)`
          (∀ (n : E2), ‖n‖ ≤ a → ∀ (hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2))
            (hz : (0 : EuclideanSpace ℝ (Fin (5-3))) ∈ Metric.closedBall 0
              (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
            (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm ((R.symm n).val, ⟨0, hz⟩)).val⟩ ∈
              C₃.scales.cut.lowerSet),
            (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨0, h0⟩, (R.symm n).val)).val.val ∧
            Ψ 1 (Ts (⟨0, h0⟩, (R.symm n).val)).val =
              (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
                (⟨n, hn⟩, y₀)).val)

end Poincare4D.ActualSupportedMeridianStraightening

#print Poincare4D.ActualSupportedMeridianStraightening.supportedStraighteningTarget
#print Poincare4D.ActualSupportedMeridianStraightening.supportedStraighteningRawTarget
