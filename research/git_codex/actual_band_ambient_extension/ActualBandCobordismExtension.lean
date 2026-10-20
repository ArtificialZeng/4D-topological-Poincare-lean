import SupportedBandExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology TopologicalSpace
open scoped Classical Manifold ContDiff

namespace Poincare4D.ActualBandAmbientExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport OriginalSmoothSphereTubes
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ActualTubeParallelAmbientIsotopy

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ}
  {R : RegularBand U g a b} {c : ℝ}
  (D : MorseChart 5 2 two_le_five c fiveModel g)
  (hs : c+(handleRadius D)^2/2∈Icc a b)
  (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t∈Icc a b)

/-- The actual level-tube perturbation is realized in the SAME original W.
The cutoff, compact band support, inverse, level preservation and both
physical-end identities are proved internally. -/
theorem exists_actual_band_belt_extension
    (htstrict : t∈Ioo a b)
    (hD : ∀w : NormalSphereProduct (handleRadius D),
      nativeModel.IsInteriorPoint (beltTubeMap D w).val)
    (a' : NormalBall (handleRadius D)) (ha' : ‖a'.val‖<handleRadius D/4) :
    let _ := bandLevelChartedSpace R hg t ht
    ∃G : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
      ∃C : Set (CappedCylinder (U:Set P)),
        IsCompact C ∧ C⊆g ⁻¹' Ioo a b ∧
        (∀x,x∉C→G x=x) ∧ (∀x,g (G x)=g x) ∧
        (∀x : FullLevel U g t,
          G x.val=(actualBandAmbientBeltDiffeomorph D hs B t ht a' 1 x).val) ∧
        (∀u : CellBoundary 3,
          G (bandBeltSphere D hs B t ht u).val=
            (actualBandParallelBeltSphere D hs B t ht a' u).val) ∧
        ∀x,x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))→G x=x := by
  let _ := bandLevelChartedSpace R hg (c+(handleRadius D)^2/2) hs
  let _ := bandLevelChartedSpace R hg t ht
  let O := transportedTubeOpen (B.maps _ hs t ht) (beltTubeOpen U g D)
  let T := bandBeltTube D hs B t ht
  let E : ℝ → FullLevel U g t ≃ₜ FullLevel U g t :=
    fun τ => (actualBandAmbientBeltDiffeomorph D hs B t ht a' τ).toHomeomorph
  have hE : Continuous (fun p : FullLevel U g t × ℝ => E p.2 p.1) :=
    (actualBandAmbientBelt_joint_smooth D hs B t ht a').continuous
  have hinv (τ : ℝ) (x : FullLevel U g t) : (E τ).symm x=E (-τ) x :=
    actualTubeAmbientDiffeomorph_inverse O T (beltNormalRadius_pos D) a'.val x τ
  have hEi : Continuous (fun p : FullLevel U g t × ℝ => (E p.2).symm p.1) := by
    have heq : (fun p : FullLevel U g t × ℝ => (E p.2).symm p.1)=
        (fun p : FullLevel U g t × ℝ => E (-p.2) p.1) := by
      funext p
      exact hinv p.2 p.1
    rw [heq]
    have hneg : Continuous (fun p : FullLevel U g t × ℝ => (p.1,-p.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    exact hE.comp (f := fun p : FullLevel U g t × ℝ => (p.1,-p.2)) hneg
  have hzero (x : FullLevel U g t) : E 0 x=x :=
    actualTubeAmbientDiffeomorph_zero O T (beltNormalRadius_pos D) a'.val x
  have hfix (τ : ℝ) (x : FullLevel U g t) (hx : x∉tubeCore O T) : E τ x=x :=
    actualTubeAmbientDiffeomorph_stationary O T (beltNormalRadius_pos D) a'.val x hx τ
  let A : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P)) ∪ range (top (U:Set P))
  have hFA (x : CappedCylinder (U:Set P)) (τ : ℝ) (hx : x∈A) :
      (actualHeightFlow B.dynamics).flow x τ∈A := by
    rcases hx with hx|hx
    · exact Or.inl ((B.dynamics.ends x τ).1.mpr hx)
    · exact Or.inr ((B.dynamics.ends x τ).2.mpr hx)
  have hEA (τ : ℝ) (x : FullLevel U g t) (hx : x.val∈A) : E τ x=x :=
    actualBandAmbientBelt_fixes_ends D hs B t ht hD a' τ x hx
  obtain ⟨G,C,hC,hCb,hCoff,hGvalue,hGlevel,hGends⟩ :=
    exists_supported_band_extension (actualHeightFlow B.dynamics) hg.continuous htstrict E
      hE hEi hzero (tubeCore O T) (tubeCore_compact O T (beltNormalRadius_pos D)) hfix A hFA hEA
  refine ⟨G,C,hC,hCb,hCoff,hGvalue,hGlevel,?_,hGends⟩
  intro u
  rw [hGlevel]
  exact congrArg Subtype.val (actualBandAmbientBelt_endpoint D hs B t ht a' ha' u)

end Poincare4D.ActualBandAmbientExtension
