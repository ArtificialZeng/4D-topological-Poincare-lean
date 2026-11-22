import H345Joint
import R10FCorrectedReturn

/-! Corrected H4 returns on the original H3 slots, levels and marked collars. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345.R2

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2R5Port H2R5PortBridge
open H3 ThreadingContract FiniteBranchingPlumbingTower

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree}

/-- The stage changes at the H4 request. Its two marked frames, flow, protected
set and radius are retained. This asks for no comparison of the two stage types. -/
structure CorrectedRequestRead (ρ : ThreadingRequestR3 R S₀ S₁ Q) where
  corrected : R10F.Corrected.Request R S₀ S₁ Q
  flow_eq : corrected.flow = ρ.flow
  protected_eq : corrected.protectedSet = ρ.protectedSet
  radius_eq : corrected.radius = ρ.radius
  source_cut : corrected.sourceFrame.framed.cut = ρ.sourceFrame.framed.cut
  target_cut : corrected.targetFrame.framed.cut = ρ.targetFrame.framed.cut
  source_mark : ∀ z : OpenCollar Q ρ.sourceFrame.framed.cut,
    corrected.sourceFrame.framed.frame ⟨z.val, source_cut.symm ▸ z.property⟩ =
      ρ.sourceFrame.framed.frame z
  target_mark : ∀ z : OpenCollar Q ρ.targetFrame.framed.cut,
    corrected.targetFrame.framed.frame ⟨z.val, target_cut.symm ▸ z.property⟩ =
      ρ.targetFrame.framed.frame z

structure CorrectedReturnRead (ρ : ThreadingRequestR3 R S₀ S₁ Q) (Z : Set S₀) where
  request : CorrectedRequestRead ρ
  witness : R10F.Corrected.ReturnedRequest request.corrected Z

variable {ρ : ThreadingRequestR3 R S₀ S₁ Q} {Z : Set S₀}

abbrev CorrectedReturnRead.Coordinates (H : CorrectedReturnRead ρ Z) :=
  CompactHandle Q H.request.corrected.radius

def CorrectedReturnRead.point (H : CorrectedReturnRead ρ Z) : C(H.Coordinates, W U) :=
  ⟨fun z => (H.witness.chart.returned.chart z).val,
    continuous_subtype_val.comp (H.witness.chart.returned.chart.continuous)⟩

def CorrectedReturnRead.track (H : CorrectedReturnRead ρ Z) : Set (W U) :=
  H.witness.towerTube.tube.box.target

theorem correctedReturn_of_leaves (A : CorrectedRequestRead ρ)
    {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : R10F.Corrected.Leaves A.corrected.sourceFrame.framed hQ)
    (T : ∃ τ : R10F.Corrected.TowerTube A.corrected, Z ⊆ τ.tube.source) :
    Nonempty (CorrectedReturnRead ρ Z) := by
  obtain ⟨H⟩ := R10F.Corrected.returnedRequest_of (R10F.Corrected.threading_of_leaves L) T
  exact ⟨⟨A, H⟩⟩

variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}

structure H4Read (Pk : PackageR3 B F) where
  plus : ∀ i j, CorrectedReturnRead (Pk.J.Brequest i j) (range (Pk.d.base.plus_pushed i j).collar)
  x : ∀ i j, CorrectedReturnRead (Pk.J.Xrequest i j) (range (Pk.X.attachment i j).shadow)
  minus : ∀ i j, CorrectedReturnRead (Pk.d.base.minusRequest i j) (range (Pk.d.base.minus_pushed i j).collar)

end Poincare4D.H345.R2
