import DGPEmbeddedStability
import HLFMain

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

/-- The actual native level collars give a common time interval respecting
any prescribed open control neighborhood of the compact move. -/
theorem compact_native_level_window {X : Set (W U)} (N : NeatFrontier U X)
    {K V : Set (W U)} (hK : IsCompact K) (hLevel : K ⊆ {w | N.ρ w = N.c})
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ (O : Set (W U)) (ε : ℝ) (F : W U × ℝ → W U),
      IsOpen O ∧ K ⊆ O ∧ 0 < ε ∧
      ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ F (O ×ˢ Ioo (-ε) ε) ∧
      (∀ w ∈ O, F (w,0) = w) ∧
      (∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (F (w,t)) = N.ρ w + t) ∧
      MapsTo F (O ×ˢ Ioo (-ε) ε) V := by
  obtain ⟨D,hD,hKD,η,hη,⟨C⟩⟩ := hcCompactLevelCollarsTarget_holds X N K hK hLevel
  let T := D ×ˢ Ioo (-η) η
  let G := T ∩ C.fflow ⁻¹' V
  have hG : IsOpen G :=
    C.fflow_smooth.continuousOn.isOpen_inter_preimage (hD.prod isOpen_Ioo) hV
  have hK₀ : K ×ˢ ({0} : Set ℝ) ⊆ G := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    have ht' : t = 0 := mem_singleton_iff.mp ht
    subst t
    refine ⟨⟨hKD hw,neg_lt_zero.mpr hη,hη⟩,?_⟩
    change C.fflow (w,0) ∈ V
    rw [C.fflow_zero w (hKD hw)]
    exact hKV hw
  obtain ⟨O,J,hO,hJ,hKO,h0,hOJ⟩ := generalized_tube_lemma hK isCompact_singleton hG hK₀
  obtain ⟨ε,hε,hεJ⟩ := Metric.isOpen_iff.mp hJ (0 : ℝ) (h0 (mem_singleton _))
  have hIn (w : W U) (hw : w ∈ O) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (w,t) ∈ G := by
    apply hOJ
    refine ⟨hw,hεJ ?_⟩
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  have hOsub (w : W U) (hw : w ∈ O) : w ∈ D := (hIn w hw 0 ⟨neg_lt_zero.mpr hε,hε⟩).1.1
  have hs : O ×ˢ Ioo (-ε) ε ⊆ T := fun q hq => (hIn q.1 hq.1 q.2 hq.2).1
  exact ⟨O,ε,C.fflow,hO,hKO,hε,C.fflow_smooth.mono hs,
    fun w hw => C.fflow_zero w (hOsub w hw),
    fun w hw t ht => C.fflow_level w (hOsub w hw) t (hIn w hw t ht).1.2,
    fun q hq => (hIn q.1 hq.1 q.2 hq.2).2⟩

end Poincare4D.H1.Handle.DGP
