import FixedRoundingRadialComparisonTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFixedRoundingRadialComparison

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualSmallNativeBeltBandShell ActualModelZeroCocoreAxis
open NormalTubeParallelTransversality FramedSphereTransport ActualOriginalParallelCollapseHomotopy
open ActualOriginalSameBandSmallNativeBelt ActualSuspensionChoiceIsotopy
open ActualTubeCorrection RelativeMarkedTrace ActualFreeFaceLevelIsotopy
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

omit [T2Space P] in
/-- The actual closed H-strip is contained in the compact support of the
CURRENT S cutoff, since chi is literally one on every strip point. -/
theorem actualCompactStrip {H : CappedCylinder (U:Set P)×ℝ→ℝ} {ε : ℝ}
    (S : GeneralComparisonSuspension U H ε) :
    IsCompact {z : CappedCylinder (U:Set P)×ℝ | |H z|≤2*ε ∧ z.2∈Icc (0:ℝ) 1} := by
  have hc : IsClosed {z : CappedCylinder (U:Set P)×ℝ | |H z|≤2*ε ∧ z.2∈Icc (0:ℝ) 1} :=
    (isClosed_le S.H_smooth.continuous.abs continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)
  apply S.χ_compact.of_isClosed_subset hc
  intro z hz
  apply subset_closure
  change S.χ z≠0
  rw [S.χ_one z hz.1 hz.2]
  exact one_ne_zero

/-- Genuine radial suspension for the caller's SAME fixed A/H/epsilon.
The current S supplies its real smooth H, normalized field and compact strip;
no successful radial law, new A or externally successful field is input. -/
theorem exists_fixed_radial_suspension
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    ∃T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
tsupport T.χ ⊆ {z : CappedCylinder (U:Set P)×ℝ | c-A.b<g z.1} ∧
  (∀x,g x≤c-A.b → x∉T.active) ∧
  (∀x,g x≤c-A.b → T.endpointHomeomorph x=x ∧ T.endpointHomeomorph.symm x=x) ∧
  (∀q∈cutFreeFace F c p,
    T.endpointHomeomorph ((A.DI p).χ (freeFaceModel A p q))=(A.DI p).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) •
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*
          ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2+2*(A.qI p).ε) •
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) := by
  let _ : SigmaCompactSpace (CappedCylinder (U:Set P)) :=
    ActualGlobalSpatialFamilyField.sigmaCompactSpace_of_compact_sublevels hsub
  have hint : ∀x∈(A.DI p).χ.target,nativeModel.IsInteriorPoint x := by
    intro x hx
    rw [(A.sameI p).1] at hx
    exact F.interior.interior p.val x hx
  let O : Set (CappedCylinder (U:Set P)×ℝ) := {z | c-A.b<g z.1}
  have hO : IsOpen O := isOpen_lt continuous_const (hg.continuous.comp continuous_fst)
  have hKO : {z : CappedCylinder (U:Set P)×ℝ |
      |normalizedFamily A z|≤2*(A.b/200) ∧ z.2∈Icc (0:ℝ) 1} ⊆ O :=
    fun z hz => ActualJointDeepTransport.normalized_strip_above_deep A z hz
  obtain ⟨T,hTO,hend⟩ := radial_suspension_endpoint h₂ (A.DI p) (A.qI p)
    A.positive (A.ratiosI p) hint (normalizedFamily A) S.H_smooth
    (normalizedFamily_chart_formula A p) (div_pos A.positive (by norm_num))
    (actualCompactStrip S) S.normalized O hO hKO
  have hactive (x : CappedCylinder (U:Set P)) (hx : g x≤c-A.b) : x∉T.active := by
    rw [T.active_eq]
    rintro ⟨z,hz,hzx⟩
    have h := hTO hz
    change c-A.b<g z.1 at h
    rw [hzx] at h
    exact (not_lt_of_ge hx) h
  refine ⟨T,hTO,hactive,?_,?_⟩
  · intro x hx
    exact ⟨T.dynamics.spatial_stationary_outside x (hactive x hx) 0 1,
      T.dynamics.spatial_stationary_outside x (hactive x hx) 1 (-1)⟩
  · intro q hq
    exact hend q.1 q.1.2 q.2 hq

#print axioms actualCompactStrip
#print axioms exists_fixed_radial_suspension
end Poincare4D.ActualFixedRoundingRadialComparison
