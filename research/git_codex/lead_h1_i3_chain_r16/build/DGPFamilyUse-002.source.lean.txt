import DGPAtlasSmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem smooth_slice_on_disk {V : Set A} {F : A × ℂ → W U}
    (hF : ContMDiffOn 𝓘(ℝ,A × ℂ) nativeModel ∞ F (V ×ˢ ball 0 1))
    {f : ℂ → W U} (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    {K : Set ℂ} (hK : IsClosed K) (hKd : K ⊆ ball 0 1)
    {p : A} (hp : p ∈ V) (hFix : ∀ z ∉ K, F (p,z) = f z) :
    ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (fun z => F (p,z)) (closedBall 0 1) := by
  have hEmbedding : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A × ℂ) ∞ (fun z : ℂ => (p,z)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hball : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (fun z => F (p,z)) (ball 0 1) :=
    hF.comp hEmbedding.contMDiffOn (fun _ h => ⟨hp,h⟩)
  intro z hz
  by_cases h : z ∈ ball (0 : ℂ) 1
  · exact ((hball z h).contMDiffAt (isOpen_ball.mem_nhds h)).contMDiffWithinAt
  · have hE : (fun w => F (p,w)) =ᶠ[𝓝 z] f := by
      filter_upwards [hK.isOpen_compl.mem_nhds (show z ∈ Kᶜ from fun hz => h (hKd hz))] with w hw
      exact hFix w hw
    exact (hf z hz).congr_of_eventuallyEq_of_mem (hE.filter_mono nhdsWithin_le_nhds) hz

def diskMotion_of_parameter_segment {F : A × ℂ → W U} {f : ℂ → W U}
    {K : Set ℂ} {Q : Set (ℂ × W U)} {ε : ℝ} {p : A} (hp : ‖p‖ < ε)
    (hC : ContinuousOn F (ball 0 ε ×ˢ closedBall 0 1))
    (h0 : ∀ z, F (0,z) = f z) (hFix : ∀ v z, z ∉ K → F (v,z) = f z)
    (hGraph : ∀ v ∈ ball 0 ε, ∀ z ∈ ball (0 : ℂ) 1, (z,F (v,z)) ∈ Q) :
    DiskMotion Q Kᶜ f (fun z => F (p,z)) := by
  let path (q : unitInterval × DiskDomain ℂ) : A × ℂ := ((q.1:ℝ) • p,q.2.val)
  have hPathC : Continuous path :=
    ((continuous_subtype_val.comp continuous_fst).smul continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hT (t : unitInterval) : (t:ℝ) • p ∈ ball (0 : A) ε := by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hp
  refine ⟨⟨F ∘ path,hC.comp_continuous hPathC (fun q => ⟨hT q.1,q.2.property⟩)⟩,
    ?_,?_,?_,?_⟩
  · intro z
    change F ((0:ℝ) • p,z.val) = f z.val
    rw [zero_smul]
    exact h0 z.val
  · intro z
    change F ((1:ℝ) • p,z.val) = F (p,z.val)
    rw [one_smul]
  · intro t z hz
    exact hFix _ _ hz
  · intro t z hz
    exact hGraph _ (hT t) _ hz

end Poincare4D.H1.Handle.DGP
