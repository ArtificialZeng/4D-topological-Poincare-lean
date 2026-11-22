import I3CLocalAmbientExtension
import I3CFieldGluing
import H1I3InitialStripRank
import H1I3OriginalMarkedAnnulusFilling

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MarkedAmbient
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3RelativeNormal
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
  {D : EmbeddedLowerMiddle T}
  {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}

theorem original_marked_local_ambient_lift
    (S : OriginalMarkedNormalField E K) (z : Circle) :
    Nonempty (LocalAmbientLift (I := nativeModel) (diskBoundaryRead E K) S.field
      (diskBoundaryRead E K z)) := by
  have hPhase : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ markedPhase :=
    markedCircleParam.contMDiff.comp AddCircle.contMDiff_coe
  have hOpen : IsOpenMap markedPhase :=
    markedCircleParam.toHomeomorph.isOpenMap.comp circleParam_open
  have hOnto : Surjective markedPhase :=
    markedCircleParam.surjective.comp QuotientAddGroup.mk_surjective
  obtain ⟨t,rfl⟩ := hOnto z
  have hEq : diskBoundaryRead E K ∘ markedPhase = actualAngular E K := by
    funext t
    unfold diskBoundaryRead markedPhase
    rw [Function.comp_apply,Function.comp_apply,markedCircleParam.symm_apply_apply]
    rfl
  have hInj : Injective (mfderiv 𝓘(ℝ) nativeModel (diskBoundaryRead E K ∘ markedPhase) t) := by
    rw [hEq]
    exact angular_derivative_injective E K t
  exact local_ambient_lift_of_parameter (diskBoundaryRead_smooth E K)
    (diskBoundaryRead_embedding E K) hPhase hOpen S.field S.smooth S.base t hInj

/-- Exact extension of the supplied original marked normal field. Its
ambient support is compact in the original strict band. -/
theorem original_marked_ambient_extension (S : OriginalMarkedNormalField E K) :
    ∃ (V : ∀ y : W U, TangentSpace nativeModel y) (C : Set (W U)),
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun y => (⟨y,V y⟩ : TangentBundle nativeModel (W U))) ∧
      IsCompact C ∧ C ⊆ H1.band R m b ∧ (∀ y ∉ C, V y = 0) ∧
      ∀ z : Circle, V (diskBoundaryRead E K z) = (S.field z).2 := by
  have hK : IsCompact (range (diskBoundaryRead E K)) :=
    isCompact_range (diskBoundaryRead_smooth E K).continuous
  apply finite_ambient_field_extension hK (fun z => (S.field z).2)
    (original_band_open R m b)
  · rintro _ ⟨z,rfl⟩
    exact diskBoundaryRead_band E K z
  · intro z
    obtain ⟨d⟩ := original_marked_local_ambient_lift S z
    exact ⟨d.region,d.field,d.region_open,d.center_mem,d.smooth,d.on_trace⟩

end Poincare4D.H1.Handle.I3MarkedAmbient
