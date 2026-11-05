import RetainedCocoreFinishTarget
import ModelZeroCocoreAxisTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRetainedCocoreFinishHomotopy

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment ActualOriginalSelectedCellCollapse
open NativeComparisonTransport NativeJointSuspension ActualOriginalUpperSelectedRead
open ActualOriginalUpperLevelNormalProduct ActualOriginalHandleBoundary
open ActualModelZeroCocoreAxis ActualSuspensionZeroFinish
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Composition through literal final Hzero, using only SAME retained
constructor equations and actual geometric model-axis data. The actual
generic/original suppliers below obtain those geometric data internally. -/
theorem retainedSphereFinish_of_model
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ) (hg : Continuous g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P))
    (hE : E=S.endpointHomeomorph)
    (e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U : Set P))) ≃ₜ
      ({x : CappedCylinder (U : Set P) | g x≤c+A.b/4} : Set _))
    (hevalue : ∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val)
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U : Set P) | g x≤c+A.b/4} : Set _))
    (ha : ∀z, (a z).val=(e (A.cut.unionHomeomorph hg z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (haxis : modelZeroCocoreAxisProperty F A hg p h₂) :
    retainedSphereFinishProperty F A a S p h₂ := by
  obtain ⟨γ,_hradius,hcoord,hzero,hstart,hend,_hvalue⟩ := haxis
  obtain ⟨b₀,b₁,hb₀,hb₁,K,hK⟩ :=
    axisFinishHomotopyProperty_holds S γ (fun s z => hzero (s,z))
  have hlevel (y : {y : CappedCylinder (U : Set P) | normalizedFamily A (y,1)=0}) :
      g y.val=c+A.b/4 := by
    have h := y.property
    change normalizedFamily A (y.val,1)=0 at h
    rw [normalizedFamily_one] at h
    linarith
  let ψ : C({y : CappedCylinder (U : Set P) | normalizedFamily A (y,1)=0},
      FullLevel U g (c+A.b/4)) :=
    ⟨fun y => ⟨y.val,hlevel y⟩,continuous_subtype_val.subtype_mk hlevel⟩
  let b₀' : C(CoreSphere,FullLevel U g (c+A.b/4)) := ψ.comp b₀
  let b₁' : C(CoreSphere,FullLevel U g (c+A.b/4)) := ψ.comp b₁
  let K' : b₀'.Homotopy b₁' :=
    { toContinuousMap := ψ.comp K.toContinuousMap
      map_zero_left := by intro z; exact congrArg ψ (K.map_zero_left z)
      map_one_left := by intro z; exact congrArg ψ (K.map_one_left z) }
  have hbuild (z : A.cut.adjunction) :
      (a z).val=S.endpointHomeomorph
        (controlledAllStrataPastingHomeomorph A (A.cut.unionHomeomorph hg z)).val := by
    rw [ha z,hevalue,hE]
  dsimp only [retainedSphereFinishProperty]
  refine ⟨γ,?_,(fun s z => hzero (s,z)),b₀',b₁',?_,?_,K',?_⟩
  · intro s z
    exact hcoord (s,z)
  · intro z
    change (b₀ z).val=(a (selectedPoint A.cut p h₂
      ((⟨0,by simp⟩ : ClosedCell 2),closedPositiveSphere z))).val
    rw [hb₀ z,hstart z]
    exact (hbuild _).symm
  · intro z
    change (b₁ z).val=_
    rw [hb₁ z,hend z]
  · intro s z
    change (K (s,z)).val=_
    exact hK s z

#print axioms retainedSphereFinish_of_model

end Poincare4D.ActualRetainedCocoreFinishHomotopy
