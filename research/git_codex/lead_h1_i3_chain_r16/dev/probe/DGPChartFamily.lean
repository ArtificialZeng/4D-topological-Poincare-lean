import DGPAtlasSmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Topology.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Extend a small supported source-parameter update in one target chart.
The result is jointly smooth away from the fixed outer collar. -/
theorem small_supported_chart_family (d : NativeChart U) (f : ℂ → W U)
    (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hDisk : O ⊆ ball 0 1) (hChart : MapsTo f O d.source)
    (Q : Set (ℂ × W U)) (hQ : IsOpen Q) (hQf : ∀ z ∈ ball (0 : ℂ) 1, (z,f z) ∈ Q)
    (u : A × ℂ → nativeCoords) (hu : ContDiff ℝ ∞ u)
    (hZero : ∀ z, u (0,z) = 0) (hSupp : ∀ p z, z ∉ K → u (p,z) = 0) :
    ∃ (ε : ℝ) (F : A × ℂ → W U), 0 < ε ∧
      ContinuousOn F (ball 0 ε ×ˢ closedBall 0 1) ∧
      ContMDiffOn 𝓘(ℝ,A × ℂ) nativeModel ∞ F (ball 0 ε ×ˢ ball 0 1) ∧
      (∀ z, F (0,z) = f z) ∧ (∀ p z, z ∉ K → F (p,z) = f z) ∧
      (∀ p ∈ ball 0 ε, ∀ z ∈ O, F (p,z) = d.symm (d (f z) + u (p,z)) ∧
        d (F (p,z)) = d (f z) + u (p,z)) ∧
      ∀ p ∈ ball 0 ε, ∀ z ∈ ball (0 : ℂ) 1, (z,F (p,z)) ∈ Q := by
  classical
  let c := d ∘ f
  have hc : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,nativeCoords) ∞ c O :=
    d.contMDiffOn.comp (hf.mono (hDisk.trans ball_subset_closedBall)) hChart
  let next (q : A × ℂ) := c q.2 + u q
  have hNext : ContMDiffOn 𝓘(ℝ,A × ℂ) 𝓘(ℝ,nativeCoords) ∞ next
      ((univ : Set A) ×ˢ O) := by
    have hs : ContMDiff 𝓘(ℝ,A × ℂ) 𝓘(ℝ,ℂ) ∞ (Prod.snd : A × ℂ → ℂ) :=
      contDiff_snd.contMDiff
    exact (hc.comp hs.contMDiffOn (fun _ h => h.2)).add hu.contMDiff.contMDiffOn
  let R := ((univ : Set ℂ) ×ˢ d.target) ∩ (fun q => (q.1,d.symm q.2)) ⁻¹' Q
  have hR : IsOpen R :=
    (continuousOn_fst.prodMk (d.symm.contMDiffOn.continuousOn.comp continuous_snd.continuousOn
      (fun _ h => h.2))).isOpen_inter_preimage (isOpen_univ.prod d.open_target) hQ
  have hR₀ (z : ℂ) (hz : z ∈ O) : (z,c z) ∈ R := by
    refine ⟨⟨mem_univ _,d.map_source (hChart hz)⟩,?_⟩
    change (z,d.symm (d (f z))) ∈ Q
    rw [show d.symm (d (f z)) = f z from d.left_inv (hChart hz)]
    exact hQf z (hDisk hz)
  let T := ((univ : Set A) ×ˢ O) ∩ (fun q : A × ℂ => (q.2,next q)) ⁻¹' R
  have hT : IsOpen T :=
    (continuousOn_snd.prodMk hNext.continuousOn).isOpen_inter_preimage (isOpen_univ.prod hO) hR
  have hT₀ : ({0} : Set A) ×ˢ K ⊆ T := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have he : p = 0 := mem_singleton_iff.mp hp
    subst p
    refine ⟨⟨mem_univ _,hKO hz⟩,?_⟩
    change (z,next (0,z)) ∈ R
    rw [show next (0,z) = c z by simp [next,hZero]]
    exact hR₀ z (hKO hz)
  obtain ⟨V,W',hV,_,hV₀,hK',hVW⟩ := generalized_tube_lemma isCompact_singleton hK hT hT₀
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV 0 (hV₀ (mem_singleton _))
  have hAt (p : A) (hp : p ∈ ball 0 ε) (z : ℂ) (hz : z ∈ O) : (z,next (p,z)) ∈ R := by
    by_cases h : z ∈ K
    · exact (show (p,z) ∈ T from hVW ⟨hεV hp,hK' h⟩).2
    · rw [show next (p,z) = c z by simp [next,hSupp p z h]]
      exact hR₀ z hz
  let F (q : A × ℂ) := if q.2 ∈ O then d.symm (next q) else f q.2
  have hFix (p : A) (z : ℂ) (hz : z ∉ K) : F (p,z) = f z := by
    by_cases h : z ∈ O
    · exact (ite_eq_left h).trans (by
        rw [show next (p,z) = c z by simp [next,hSupp p z hz]]
        exact d.left_inv (hChart h))
    · exact ite_eq_right h
  have hF0 (z : ℂ) : F (0,z) = f z := by
    by_cases h : z ∈ O
    · exact (ite_eq_left h).trans (by
        rw [show next (0,z) = c z by simp [next,hZero]]
        exact d.left_inv (hChart h))
    · exact ite_eq_right h
  have hOn : ContMDiffOn 𝓘(ℝ,A × ℂ) nativeModel ∞ F (ball 0 ε ×ˢ O) :=
    (d.symm.contMDiffOn.comp (hNext.mono (Set.prod_mono (subset_univ _) Subset.rfl))
      (fun q h => (hAt q.1 h.1 q.2 h.2).1.2)).congr fun _ h => ite_eq_left h.2
  have hB : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hFixN (p : A) (z : ℂ) (hz : z ∉ K) :
      F =ᶠ[𝓝 (p,z)] f ∘ (Prod.snd : A × ℂ → ℂ) := by
    filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (p,z) ∈ (Prod.snd : A × ℂ → ℂ) ⁻¹' Kᶜ from hz)] with q hq
    exact hFix q.1 q.2 hq
  refine ⟨ε,F,hε,?_,?_,hF0,hFix,?_,?_⟩
  · intro q hq
    by_cases h : q.2 ∈ O
    · exact ((hOn.continuousOn q ⟨hq.1,h⟩).continuousAt
        ((isOpen_ball.prod hO).mem_nhds ⟨hq.1,h⟩)).continuousWithinAt
    · have hRef : ContinuousWithinAt (f ∘ (Prod.snd : A × ℂ → ℂ))
          (ball 0 ε ×ˢ closedBall 0 1) q :=
        (hf.continuousOn q.2 hq.2).comp continuous_snd.continuousWithinAt (fun _ h => h.2)
      exact hRef.congr_of_eventuallyEq_of_mem
        ((hFixN q.1 q.2 (fun hKz => h (hKO hKz))).filter_mono nhdsWithin_le_nhds) hq
  · intro q hq
    by_cases h : q.2 ∈ O
    · exact ((hOn q ⟨hq.1,h⟩).contMDiffAt
        ((isOpen_ball.prod hO).mem_nhds ⟨hq.1,h⟩)).contMDiffWithinAt
    · have hs : ContMDiff 𝓘(ℝ,A × ℂ) 𝓘(ℝ,ℂ) ∞ (Prod.snd : A × ℂ → ℂ) :=
        contDiff_snd.contMDiff
      have hN : closedBall (0 : ℂ) 1 ∈ 𝓝 q.2 := mem_of_superset (isOpen_ball.mem_nhds hq.2) hB
      exact (((hf q.2 (hB hq.2)).contMDiffAt hN).comp q hs.contMDiffAt
        |>.congr_of_eventuallyEq (hFixN q.1 q.2 (fun hKz => h (hKO hKz)))).contMDiffWithinAt
  · intro p hp z hz
    have he : F (p,z) = d.symm (d (f z) + u (p,z)) := ite_eq_left hz
    exact ⟨he,(congrArg d he).trans (d.right_inv (hAt p hp z hz).1.2)⟩
  · intro p hp z hz
    by_cases h : z ∈ O
    · exact (hAt p hp z h).2 |> (fun H => by
        change (z,F (p,z)) ∈ Q
        have he : F (p,z) = d.symm (next (p,z)) := ite_eq_left h
        rwa [he])
    · rw [hFix p z (fun hzK => h (hKO hzK))]
      exact hQf z hz

end Poincare4D.H1.Handle.DGP
