import UnitCircleRatioTarget
import UnitCapBottomJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCircleRatioTrace
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualUnitCapNativeBottomCoordinates

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

theorem bottomTheta_continuous (L : UnitCapIntegerInsertionData E m caller) :
    Continuous (bottomTheta L) := (bottomSource_continuous L).subtype_mk _

theorem bottomTheta_injective (L : UnitCapIntegerInsertionData E m caller) :
    Injective (bottomTheta L) := by
  intro u v huv
  have hS : L.sourceChart ((u : ℝ),0)=L.sourceChart ((v : ℝ),0) := by
    simpa only [bottom_source_chart,bottomTheta] using congrArg (fun z : Circle=>(z : ℂ)) huv
  have hq := L.sourceChart.toOpenPartialHomeomorph.injOn
    (L.V_source (L.rectangle_in (bottom_rectangle u)))
    (L.V_source (L.rectangle_in (bottom_rectangle v))) hS
  exact Subtype.ext (congrArg Prod.fst hq)

theorem circle_source_iff (L : UnitCapIntegerInsertionData E m caller) (theta : Circle) :
    (theta : ℂ)∈L.sourceChart '' patchInterior ↔
      ∃ u : Arc,0<(u : ℝ) ∧ (u : ℝ)<1 ∧ bottomTheta L u=theta := by
  constructor
  · rintro ⟨q,hq,hqt⟩
    have hrect : q∈ClosedBoundaryTwistPatch.rectangle :=
      ⟨⟨hq.1.le,hq.2.1.le⟩,⟨hq.2.2.1,hq.2.2.2.le⟩⟩
    have hv : q∈L.V := L.rectangle_in hrect
    have ht : L.sourceChart q∈sphere (0 : ℂ) 1 := by
      rw [hqt]
      exact theta.property
    have hqv : q.2=0 := (L.source_boundary_iff q hv).mp ht
    let u : Arc := ⟨q.1,⟨hq.1.le,hq.2.1.le⟩⟩
    refine ⟨u,hq.1,hq.2.1,?_⟩
    apply Subtype.ext
    change bottomSource L u=(theta : ℂ)
    rw [←bottom_source_chart L u]
    have heq : ((u : ℝ),(0 : ℝ))=q := by
      apply Prod.ext
      · rfl
      · exact hqv.symm
    rw [heq,hqt]
  · rintro ⟨u,hu0,hu1,rfl⟩
    refine ⟨((u : ℝ),0),?_,bottom_source_chart L u⟩
    exact ⟨hu0,hu1,le_rfl,by norm_num⟩

theorem circle_source_unique (L : UnitCapIntegerInsertionData E m caller) (theta : Circle)
    (ht : (theta : ℂ)∈L.sourceChart '' patchInterior) :
    ∃! u : Arc,0<(u : ℝ) ∧ (u : ℝ)<1 ∧ bottomTheta L u=theta := by
  obtain ⟨u,hu⟩ := (circle_source_iff L theta).mp ht
  refine ⟨u,hu,?_⟩
  intro v hv
  exact bottomTheta_injective L (hv.2.2.trans hu.2.2.symm)

theorem bottom_zero_outside (L : UnitCapIntegerInsertionData E m caller) :
    (bottomTheta L 0 : ℂ)∉L.sourceChart '' patchInterior := by
  intro h
  obtain ⟨u,hu0,_,hu⟩ := (circle_source_iff L (bottomTheta L 0)).mp h
  have he : u=0 := bottomTheta_injective L hu
  subst u
  norm_num at hu0

theorem bottom_one_outside (L : UnitCapIntegerInsertionData E m caller) :
    (bottomTheta L 1 : ℂ)∉L.sourceChart '' patchInterior := by
  intro h
  obtain ⟨u,_,hu1,hu⟩ := (circle_source_iff L (bottomTheta L 1)).mp h
  have he : u=1 := bottomTheta_injective L hu
  subst u
  norm_num at hu1

end Poincare4D.ActualUnitCapCircleRatioTrace
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.circle_source_iff
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.circle_source_unique
