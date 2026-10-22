import JointNormalParameters
import FiniteMasterJointSmooth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame FiniteNativePatchFamily

theorem compact_source_normal_radius (S : Set ℂ) (hS : IsCompact S)
    (U : Set (ℂ × ℂ)) (hU : IsOpen U) (hzero : ∀ z ∈ S, (z,0) ∈ U) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧ ∃ r : ℝ, 0 < r ∧ Ω ×ˢ ball (0 : ℂ) r ⊆ U := by
  obtain ⟨Ω,V,hΩ,hV,hSΩ,h0V,hprod⟩ :=
    generalized_tube_lemma hS (isCompact_singleton : IsCompact ({0} : Set ℂ)) hU
      (by
        rintro ⟨z,w⟩ ⟨hz,hw⟩
        have hw0 : w = 0 := mem_singleton_iff.mp hw
        subst w
        exact hzero z hz)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton 0)))
  exact ⟨Ω,hΩ,hSΩ,r,hr,(prod_mono subset_rfl hrV).trans hprod⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] {n : ℕ}

/-- Actual finite native chart-composition map from supported native frame
coordinates. The chart/bump atlas is explicit geometric input to THIS leaf;
it has not yet been produced from the frozen full target's raw data. The map
and its joint smoothness are constructed here, not supplied as success inputs. -/
theorem constructed_normal_family_smooth
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S)
    (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (O : Set ℂ) (hO : IsOpen O)
    (hv : ∀ j, ContMDiffOn IPlane (JFour.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z, v j z⟩ : TangentBundle JFour X)) O)
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ : Fin n → ℂ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφsupp : ∀ i, tsupport (φ i) ⊆ O ∩ d ⁻¹' (e i).source)
    (q : Fin n → ℂ → ℝ) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (K : Fin n → Set ℂ) (hK : ∀ i, IsCompact (K i))
    (hqsupp : ∀ i, tsupport (q i) ⊆ K i)
    (hchart : ∀ i, MapsTo d (K i) (e i).source) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧ ∃ r : ℝ, 0 < r ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p => masterFamily e q d (weightedNormalParameters d v e φ p) p.1)
        (Ω ×ˢ ball (0 : ℂ) r) ∧
      (∀ z, masterFamily e q d (weightedNormalParameters d v e φ (z,0)) z = d z) := by
  obtain ⟨V,hV,h0V,hfamily⟩ := exists_ordered_joint_smooth e q d hd hq K hK hqsupp hchart
    (List.finRange n)
  have hP := weighted_normal_parameters_joint_smooth d v O hO hv e φ hφ hφsupp
  let U := weightedNormalParameters d v e φ ⁻¹' V
  have hU : IsOpen U := hV.preimage hP.continuous
  have hPzero : ∀ z ∈ S, (z,0) ∈ U := by
    intro z _
    change weightedNormalParameters d v e φ (z,0) ∈ V
    rw [weighted_normal_parameters_zero]
    exact h0V
  obtain ⟨Ω,hΩ,hSΩ,r,hr,hroom⟩ := compact_source_normal_radius S hS U hU hPzero
  refine ⟨Ω,hΩ,hSΩ,r,hr,?_,?_⟩
  · have hF : ContMDiff (IPlane.prod IPlane) (JointModel n) ∞
        (fun p : ℂ × ℂ => (weightedNormalParameters d v e φ p,p.1)) :=
      by
        rw [show IPlane.prod IPlane = 𝓘(ℝ,ℂ × ℂ) from modelWithCornersSelf_prod.symm]
        rw [chartedSpaceSelf_prod]
        exact (hP.prodMk contDiff_fst).contMDiff
    exact hfamily.comp hF.contMDiffOn (fun p hp => ⟨hroom hp,mem_univ _⟩)
  · intro z
    rw [weighted_normal_parameters_zero]
    exact congrFun (ordered_zero e q d (List.finRange n)) z

end Poincare4D.ActualImmersedNormalThickening
