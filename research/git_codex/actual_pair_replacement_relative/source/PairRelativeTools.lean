import PairReplacementMain
import PairRelativeDef
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


namespace Poincare4D.ActualPairReplacementRelative
open Set Function

/-- CommonCrossing end marking agrees with the literal untransported union. -/
theorem crossing_ends {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Euclidean4 P] {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
    {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}
    (C : CommonCrossing F c η) (hg : Continuous g) (z : C.scales.cut.adjunction) :
    (C.homeo z).val ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) ↔
      (C.scales.cut.unionHomeomorph hg z).val ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
  exact ((C.ends z).1.trans (C.scales.cut.unionHomeomorph_trace hg _ z).symm).or
    ((C.ends z).2.trans (C.scales.cut.unionHomeomorph_trace hg _ z).symm)

theorem crossing_lower_ends {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Euclidean4 P] {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
    {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}
    (C : CommonCrossing F c η) (hg : Continuous g) (x : C.scales.cut.lowerSet) :
    (C.homeo (C.scales.cut.lowerCopy x)).val ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) ↔
      x.val ∈ range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
  simpa only [C.scales.cut.unionHomeomorph_lower] using crossing_ends C hg (C.scales.cut.lowerCopy x)

theorem crossing_interior_avoids_ends {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace Euclidean4 P] {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
    {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ}
    (C : CommonCrossing F c η) (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p)) :
    (C.homeo (C.scales.cut.cellCopy ⟨.inl p,q⟩)).val ∉
      range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
  intro h
  exact C.scales.cut.interior_cell_avoids_ends p q
    ((crossing_ends C hg (C.scales.cut.cellCopy ⟨.inl p,q⟩)).mp h)

theorem symm_mem_iff_of_fixes {W : Type} [TopologicalSpace W]
    (e : W ≃ₜ W) (E : Set W) (hfix : ∀ x ∈ E, e x = x) (y : W) :
    e.symm y ∈ E ↔ y ∈ E := by
  constructor
  · intro h
    have he : e.symm y = y := (hfix _ h).symm.trans (e.apply_symm_apply y)
    exact he ▸ h
  · intro h
    have he : e.symm y = y := (congrArg e.symm (hfix y h)).symm.trans (e.symm_apply_apply y)
    exact he.symm ▸ h

/-- Compact support, not compactness of the whole ambient space, yields one common
lower threshold for forward and inverse identity. -/
theorem relative_of_avoid {W L : Type} [TopologicalSpace W] [TopologicalSpace L]
    (S : Set W) (g : W → ℝ) (E : Set W) {Z : Set W}
    (ΨZ : Z ≃ₜ ActualBoxCP3Transfer.Body)
    (Ψlow : L ≃ₜ ActualBoxCP3Transfer.Box) (jl : L → W)
    (hg : Continuous g) (hZ : IsCompact Z) (hZE : ∀ z ∈ Z, z ∉ E)
    (h : ActualPairExteriorReplacement.exteriorReplacementConclusion S ΨZ Ψlow jl) :
    relativeReplacementConclusion S g E ΨZ Ψlow jl := by
  obtain ⟨r,hb,hrb,hro,J,hJ,hJb,hJo,hJw,K,hKZ,hKoff⟩ := h
  have hinv (y : ({x : S | x.val ∉ Z ∨ x.val ∈ range jl} : Set S))
      (hy : y.val.val ∉ Z) : (K.symm y).val = y.val.val := by
    have he : K y.val = y := Subtype.ext (Subtype.ext (hKoff y.val hy))
    exact congrArg (fun x : S => x.val) ((congrArg K.symm he).symm.trans (K.symm_apply_apply y.val))
  obtain ⟨b,hb⟩ := (hZ.image hg).bddBelow
  have hdeep (x : W) (hx : g x ≤ b-1) : x ∉ Z := by
    intro hz
    have := hb ⟨x,hz,rfl⟩
    linarith
  refine ⟨hZE,r,‹_›,hrb,hro,J,hJ,hJb,hJo,hJw,K,hKZ,hKoff,?_,?_,b-1,?_,?_⟩
  · intro x hx
    exact hKoff x (fun hz => hZE x.val hz hx)
  · intro y hy
    exact hinv y (fun hz => hZE y.val.val hz hy)
  · intro x hx
    exact hKoff x (hdeep x.val hx)
  · intro y hy
    exact hinv y (hdeep y.val.val hy)

end Poincare4D.ActualPairReplacementRelative
