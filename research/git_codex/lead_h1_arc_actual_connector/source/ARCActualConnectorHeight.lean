import ARCEndpointPreparation
import ARCConnectorLocal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {A : ArcRequest X} {N : NeatFrontier U X}

def connectorPoint {E : Type*} [SMul ℝ E] (χ : ℝ → ℝ) (v : E) (s : ℝ) : E × ℝ :=
  (χ s • v, s)

theorem connectorPoint_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : E) :
    ContDiff ℝ ∞ (connectorPoint χ v) :=
  (hχ.smul contDiff_const).prodMk contDiff_id

def connectorHeight (C : TargetCollar N A) :
    (EuclideanSpace ℝ (Fin C.dim) × ℝ) → ℝ :=
  fun z => N.ρ (C.chart.symm z).val

def connectorSlope (C : TargetCollar N A) (χ : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin C.dim)) (s : ℝ) : ℝ :=
  fderiv ℝ (connectorHeight C) (connectorPoint χ v s) (deriv χ s • v, 1)

theorem connectorHeight_smooth (C : TargetCollar N A) :
    ContDiffOn ℝ ∞ (connectorHeight C) C.chart.target :=
  contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn C.smooth_inverse)

theorem axis_height_fderiv (C : TargetCollar N A) {s : ℝ}
    (hs : s ∈ Icc 0 (4*C.ε)) :
    fderiv ℝ (connectorHeight C) (0,s) (0,1) = -1 := by
  let E := EuclideanSpace ℝ (Fin C.dim)
  have hp : ((0,s) : E × ℝ) ∈ C.chart.target :=
    C.axis_in s ⟨by linarith [hs.1, C.positive], by linarith [hs.2, C.positive]⟩
  have hF := ((connectorHeight_smooth C).contDiffAt (C.chart.open_target.mem_nhds hp)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have haxis : HasDerivAt (fun t : ℝ => ((0,t) : E × ℝ)) (0,1) s :=
    (hasDerivAt_const s (0:E)).prodMk (hasDerivAt_id s)
  have hgeom := (hF.hasFDerivAt.comp_hasDerivAt s haxis).hasDerivWithinAt
    (s := Icc 0 (4*C.ε))
  have hreading : HasDerivWithinAt (connectorHeight C ∘ fun t : ℝ => ((0,t) : E × ℝ))
      (-1) (Icc 0 (4*C.ε)) s := by
    apply ((hasDerivAt_id s).const_sub N.c).hasDerivWithinAt.congr
    · intro t ht
      exact C.level t ht
    · exact C.level s hs
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 4*C.ε by linarith [C.positive]) s hs
  exact (hgeom.derivWithin hu).symm.trans (hreading.derivWithin hu)

theorem connector_graph_height_hasDerivAt (C : TargetCollar N A) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (v : EuclideanSpace ℝ (Fin C.dim)) (s : ℝ)
    (hs : connectorPoint χ v s ∈ C.chart.target) :
    HasDerivAt (connectorHeight C ∘ connectorPoint χ v) (connectorSlope C χ v s) s := by
  have hH := (connectorHeight_smooth C).contDiffAt (C.chart.open_target.mem_nhds hs)
  have hdχ := (hχ.differentiable (by simp)) s
  have hg : HasDerivAt (connectorPoint χ v) (deriv χ s • v,1) s :=
    (hdχ.hasDerivAt.smul_const v).prodMk (hasDerivAt_id s)
  exact (hH.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hg

theorem connector_height_tube (C : TargetCollar N A) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    ∃ r > 0, ∃ V : Set ℝ, IsOpen V ∧ Icc 0 (3*C.ε) ⊆ V ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin C.dim)) r, ∀ s ∈ V,
        connectorPoint χ v s ∈ C.chart.target ∧
        (C.chart.symm (connectorPoint χ v s)).val ∈ A.support ∧
        connectorSlope C χ v s < 0 := by
  let E := EuclideanSpace ℝ (Fin C.dim)
  let S := C.chart.target ∩ (fun z => (C.chart.symm z).val) ⁻¹' A.support
  have hS : IsOpen S := C.smooth_inverse.continuousOn.isOpen_inter_preimage
    C.chart.open_target A.open_support
  let p : E × ℝ → E × ℝ := fun z => connectorPoint χ z.1 z.2
  have hp : Continuous p :=
    ((hχ.continuous.comp continuous_snd).smul continuous_fst).prodMk continuous_snd
  let Ω := p ⁻¹' S
  have hΩ : IsOpen Ω := hS.preimage hp
  have hdir : Continuous (fun z : E × ℝ => ((deriv χ z.2 • z.1,1) : E × ℝ)) :=
    (((hχ.continuous_deriv (by simp)).comp continuous_snd).smul continuous_fst).prodMk
      continuous_const
  have hF := (connectorHeight_smooth C).continuousOn_fderiv_of_isOpen
    C.chart.open_target (by simp)
  have hcomp : ContinuousOn (fderiv ℝ (connectorHeight C) ∘ p) Ω :=
    hF.comp hp.continuousOn (fun z hz => hz.1)
  have hg : ContinuousOn (fun z : E × ℝ => connectorSlope C χ z.1 z.2) Ω :=
    hcomp.clm_apply hdir.continuousOn
  let T := Ω ∩ (fun z : E × ℝ => connectorSlope C χ z.1 z.2) ⁻¹' Iio 0
  have hT : IsOpen T := hg.isOpen_inter_preimage hΩ isOpen_Iio
  have hslice : ({0} : Set E) ×ˢ Icc 0 (3*C.ε) ⊆ T := by
    rintro ⟨v,s⟩ ⟨hv,hs⟩
    have hv0 : v = 0 := hv
    subst v
    have hs' : s ∈ Icc 0 (4*C.ε) := ⟨hs.1, by linarith [hs.2,C.positive]⟩
    have hChart := C.axis_in s ⟨by linarith [hs.1,C.positive],
      by linarith [hs.2,C.positive]⟩
    have hSupport := C.support s hs'
    refine ⟨?_,?_⟩
    · change connectorPoint χ (0:E) s ∈ S
      simpa only [connectorPoint,smul_zero] using (show ((0,s) : E × ℝ) ∈ S from
        ⟨hChart,hSupport⟩)
    · change connectorSlope C χ (0:E) s < 0
      simp only [connectorSlope,connectorPoint,smul_zero,axis_height_fderiv C hs']
      norm_num
  obtain ⟨B,V,hB,hV,h0,hI,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hT hslice
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hB (0:E) (h0 (by simp))
  refine ⟨r,hr,V,hV,hI,?_⟩
  intro v hv s hs
  have h : (v,s) ∈ T := hprod ⟨hrB hv, hs⟩
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem connector_height_strictAnti (C : TargetCollar N A) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (v : EuclideanSpace ℝ (Fin C.dim))
    (h : ∀ s ∈ Icc 0 (3*C.ε), connectorPoint χ v s ∈ C.chart.target ∧
      connectorSlope C χ v s < 0) :
    StrictAntiOn (connectorHeight C ∘ connectorPoint χ v) (Icc 0 (3*C.ε)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    ((connectorHeight_smooth C).continuousOn.comp
      (connectorPoint_contDiff hχ v).continuous.continuousOn (fun s hs => (h s hs).1))
  intro s hs
  have h' := h s (interior_subset hs)
  rw [(connector_graph_height_hasDerivAt C hχ v s h'.1).deriv]
  exact h'.2

end Poincare4D.H1.Handle.H1I2.ARCTransport
