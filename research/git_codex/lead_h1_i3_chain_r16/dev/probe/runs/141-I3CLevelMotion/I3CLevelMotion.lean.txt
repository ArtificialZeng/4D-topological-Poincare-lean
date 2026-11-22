import I3CMarkedInteriorPush
import HLFMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The actual compact disk read supplies a uniform native level motion near
all of its frontier hits. It changes the defining function by exactly its
time and stays in the same proper band and physical stratum. -/
theorem levelMotion_near_disk_frontier (R : OriginalRealization U) (m b : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (F : C(ClosedDisk,W U))
    (hF : ∀ z, F z ∈ H1.band R m b) :
    ∃ (O : Set (W U)) (ε : ℝ) (flow : W U × ℝ → W U), IsOpen O ∧ 0 < ε ∧
      (∀ z, N.ρ (F z) = N.c → F z ∈ O) ∧
      ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ flow (O ×ˢ Ioo (-ε) ε) ∧
      (∀ w ∈ O, flow (w,0) = w) ∧
      (∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, N.ρ (flow (w,t)) = N.ρ w + t) ∧
      (∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, flow (w,t) ∈ H1.band R m b) ∧
      ∀ w ∈ O, ∀ t ∈ Ioo (-ε) ε, ∀ s : Side,
        flow (w,t) ∈ sideSet U s ↔ w ∈ sideSet U s := by
  let K := range F ∩ {w | N.ρ w = N.c}
  have hK : IsCompact K := (isCompact_range F.continuous).inter_right
    (isClosed_eq N.smooth.continuous continuous_const)
  obtain ⟨D,hD,hKD,η,hη,⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N K hK inter_subset_right
  let V := D ×ˢ Ioo (-η) η
  let G := V ∩ C.fflow ⁻¹' H1.band R m b
  have hBand : IsOpen (H1.band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  have hG : IsOpen G :=
    C.fflow_smooth.continuousOn.isOpen_inter_preimage (hD.prod isOpen_Ioo) hBand
  have hK₀ : K ×ˢ ({0} : Set ℝ) ⊆ G := by
    rintro ⟨w,t⟩ ⟨hw,ht⟩
    have ht' : t = 0 := mem_singleton_iff.mp ht
    subst t
    refine ⟨⟨hKD hw,neg_lt_zero.mpr hη,hη⟩,?_⟩
    change C.fflow (w,0) ∈ H1.band R m b
    rw [C.fflow_zero w (hKD hw)]
    obtain ⟨z,rfl⟩ := hw.1
    exact hF z
  obtain ⟨O,J,hO,hJ,hKO,h0,hOJ⟩ :=
    generalized_tube_lemma hK isCompact_singleton hG hK₀
  obtain ⟨ε,hε,hεJ⟩ := Metric.isOpen_iff.mp hJ (0 : ℝ) (h0 (by simp))
  have hIn (w : W U) (hw : w ∈ O) (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      (w,t) ∈ G := by
    apply hOJ
    refine ⟨hw,hεJ ?_⟩
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_lt]
  have hOsub (w : W U) (hw : w ∈ O) : w ∈ D :=
    (hIn w hw 0 ⟨neg_lt_zero.mpr hε,hε⟩).1.1
  have hs : O ×ˢ Ioo (-ε) ε ⊆ V := fun q hq => (hIn q.1 hq.1 q.2 hq.2).1
  exact ⟨O,ε,C.fflow,hO,hε,fun z hz => hKO ⟨mem_range_self z,hz⟩,
    C.fflow_smooth.mono hs,fun w hw => C.fflow_zero w (hOsub w hw),
    fun w hw t ht => C.fflow_level w (hOsub w hw) t (hIn w hw t ht).1.2,
    fun w hw t ht => (hIn w hw t ht).2,
    fun w hw t ht s => C.fflow_strata w (hOsub w hw) t (hIn w hw t ht).1.2 s⟩

end Poincare4D.H1.Handle.I3C
