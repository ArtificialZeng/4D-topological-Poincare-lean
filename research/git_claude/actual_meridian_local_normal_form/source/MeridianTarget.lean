import CutTubeTarget
import TransverseParallelSlices
import NativeTubeDiffeomorphIdentities
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-!
# CL-ACTUAL-MERIDIAN-LOCAL-NORMAL-FORM, checkpoint N4b: frozen raw targets

**The local meridian graph** of the ORIGINAL attaching sphere in the SAME original belt coordinates, under an
explicit LOCAL N5 premise: one actual meeting of the two actual zero sections, transverse in the actual native
tangent fibre (`MeetTransverseAt`, Codex `TransverseSphereIntersections`).

The GLOBAL N5 datum (Whitney/DET singleton incidence: exactly one meeting) is NOT assumed and NOT used. Only the local
meeting and its transversality are premises. No local inverse, graph, tubular matching or meridian certificate is an
input.

- `localMeridianGraphTarget` (generic). Take any 4-manifold level `X`, any open tube
  `T : NormalSphereProduct r ≃ₘ O` and any smooth `σ : S² → X`. At a transverse meeting
  `normalSlice O T a y₀ = σ m₀`, the actual normal reading `ν` of `σ` on its literal domain `normalDomain O σ` has
  invertible `mfderiv`. A genuine C∞ `PartialDiffeomorph R` of the normal-domain manifold into `E2` agrees with `ν` on
  its source, sends `m₀` to `a`, and its target contains closed balls of every small radius around `a`. On the target:
  - `m(n) := (R⁻¹ n).val` and `h(n) := (T⁻¹ (σ (m n))).2` satisfy `T (n, h n) = σ (m n)`: the graph of `σ` over its
    normal coordinate, in the SAME belt coordinates;
  - `m(a) = m₀` and `h(a) = y₀`;
  - `ν ∘ R⁻¹ = id` and `R⁻¹ ∘ ν = id`;
  - `m` and `h` are C∞.
- `meridianRawTarget` (actual-data consumer). For the actual N3 data:
  - the belt tube is `T₂ = actualIndexTwoBeltTubeDiffeomorph` of `D₂ = indexTwoChart F p₂ hk2`, and its zero slice
    is the ORIGINAL belt sphere;
  - `σ` is the zero slice of N4a's `Ts`, which equals N3's transported attaching sphere pointwise;
  - for EVERY actual transverse meeting `(y₀, m₀)`, the local meridian graph exists on a disk of radius `ρ` below
    N1's belt radius `κ₂ = √(3b₂/4)`, without asserting `ρ = κ₂`.

This is a LOCAL leaf. It does not identify the whole `A₃ ∩ T₂` at the fixed radii `κ₂, κ₃`, and it does not flatten
the normal variable of the attaching tube.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier RegularLevelSmoothTransport
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualRegularMiddleLevelBoundary ActualCommonLevelPair RelativeMarkedTrace ActualTubeCorrection
open FiniteCommonCriticalAttachments ActualPointwiseMarkedCrossing ActualIndexThreeIncomingMarking
open ActualTwoCriticalComposition FramedSphereTransport NormalTubeParallelTransversality
open TransverseSphereIntersections
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- **N4b, the local meridian graph** at an actual transverse meeting. -/
def localMeridianGraphTarget : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    (σ : CellBoundary 3 → X) (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ)
    (a : NormalBall r) (y₀ m₀ : CellBoundary 3) (h₀ : normalSlice O T a y₀ = σ m₀),
    MeetTransverseAt (normalSlice O T a) σ y₀ m₀ h₀ →
    ∃ (hv₀ : σ m₀ ∈ O) (R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalDomain O σ hσ) E2 ∞),
      (⟨m₀, hv₀⟩ : normalDomain O σ hσ) ∈ R.source ∧
      (∀ v ∈ R.source, R v = normalReading O T σ hσ v) ∧
      R ⟨m₀, hv₀⟩ = a.val ∧
      (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T σ hσ) ⟨m₀, hv₀⟩).IsInvertible ∧
      (∀ ε > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ Metric.closedBall a.val ρ ⊆ R.target) ∧
      (∀ n ∈ R.target, normalReading O T σ hσ (R.symm n) = n) ∧
      (∀ v ∈ R.source, R.symm (normalReading O T σ hσ v) = v) ∧
      -- the graph of the ORIGINAL `σ` over its normal coordinate, in the SAME tube coordinates
      (∀ n ∈ R.target, ∀ hn : ‖n‖ < r,
        (T (⟨n, hn⟩, (T.symm ⟨σ (R.symm n).val, (R.symm n).property⟩).2)).val = σ (R.symm n).val) ∧
      (R.symm a.val).val = m₀ ∧
      (T.symm ⟨σ (R.symm a.val).val, (R.symm a.val).property⟩).2 = y₀ ∧
      ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun n => (R.symm n).val) R.target ∧
      ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞
        (fun n => (T.symm ⟨σ (R.symm n).val, (R.symm n).property⟩).2) R.target

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4b raw consumer** on the actual N3/N4a data, under the explicit LOCAL N5 premise. -/
def meridianRawTarget : Prop :=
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
    (lo₃ hi₃ : ℝ) (R₃ : RegularBand U g lo₃ hi₃)
    (L : C₂.scales.cut.adjunction ≃ₜ C₃.scales.cut.lowerSet)
    (Θ₃ : incomingFace F c₃ p₃ ≃ₜ (CellBoundary 3 × Metric.closedBall (0 : EuclideanSpace ℝ (Fin (5-3)))
      (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)))
    (hs : c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ∈ Icc lo₃ hi₃),
    letI := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
    ∃ (Os : Opens (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)))
      (Ts : NormalSphereProduct (9/8 * handleRadius (indexThreeChart F p₃ hk3)) ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os)
      (h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3))
      (h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2))
      (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val)),
      -- `σ` IS the SAME downward-transported original N3 attaching sphere
      (∀ (m : CellBoundary 3) (hz : (0 : EuclideanSpace ℝ (Fin (5-3))) ∈ Metric.closedBall 0
          (handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s))
        (h : C₃.scales.cut.allCellMap ⟨.inl p₃, (Θ₃.symm (m, ⟨0, hz⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),
        (H₂ (L.symm ⟨_, h⟩)).val = (Ts (⟨0, h0⟩, m)).val.val) ∧
      -- the belt zero slice IS the original belt sphere
      (∀ y : CellBoundary 3, (normalSlice (beltTubeOpen U g (indexTwoChart F p₂ hk2))
          (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
            (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)) ⟨0, h02⟩ y).val =
        (beltTubeMap (indexTwoChart F p₂ hk2) (⟨0, h02⟩, y)).val) ∧
      -- N4b at EVERY actual transverse meeting (explicit LOCAL N5 premise)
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
              (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) E2 ∞) (ρ : ℝ),
          (⟨m₀, hv₀⟩ : normalDomain (beltTubeOpen U g (indexTwoChart F p₂ hk2))
              (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ) ∈ R.source ∧
          (∀ w ∈ R.source, R w = normalReading (beltTubeOpen U g (indexTwoChart F p₂ hk2))
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
            (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ w) ∧
          R ⟨m₀, hv₀⟩ = 0 ∧
          0 < ρ ∧ ρ < Real.sqrt (3*C₂.scales.b/4) ∧ Metric.closedBall (0 : E2) ρ ⊆ R.target ∧
          (∀ n ∈ R.target, ∀ hn : ‖n‖ < handleRadius (indexTwoChart F p₂ hk2),
            (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)
              (⟨n, hn⟩, ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
                (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).symm
                  ⟨(Ts (⟨0, h0⟩, (R.symm n).val)).val, (R.symm n).property⟩).2)).val =
              (Ts (⟨0, h0⟩, (R.symm n).val)).val) ∧
          (R.symm 0).val = m₀ ∧
          ((actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
              (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs)).symm
            ⟨(Ts (⟨0, h0⟩, (R.symm 0).val)).val, (R.symm 0).property⟩).2 = y₀ ∧
          ContMDiffOn 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (fun n => (R.symm n).val) R.target

end Poincare4D.ActualMeridianLocalNormalForm

#print Poincare4D.ActualMeridianLocalNormalForm.localMeridianGraphTarget
#print Poincare4D.ActualMeridianLocalNormalForm.meridianRawTarget
