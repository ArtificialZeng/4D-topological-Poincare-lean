import ManifoldRelativeTarget

/-! The actual Euclidean C1-smallness supplier is consumed with the OLD
compact immersed locus A, separately from the new compact repair locus K. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition
open CoreReembedding.RelativeWhitneyImmersion CoreReembedding.RelativeWhitneyFilling

theorem euclidean_repair_preserving_compact
    (c : ℂ→Ambient) (hc : ContDiff ℝ ∞ c)
    {K A U : Set ℂ} (hK : IsCompact K) (hA : IsCompact A) (hU : IsOpen U) (hKU : K⊆U)
    (himmA : ∀ z∈A, Injective (fderiv ℝ c z)) {ε : ℝ} (hε : 0<ε) :
    ∃ g : ℂ→Ambient, ContDiff ℝ ∞ g ∧
      (∀ z∈K∪A, Injective (fderiv ℝ g z)) ∧ (∀ z, ‖g z-c z‖<ε) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧ ∀ z, z∉C → g=ᶠ[𝓝 z] c := by
  let Q := K ∩ {z | ¬Injective (fderiv ℝ c z)}
  have hD := hc.fderiv_right (by simp : ∞+1≤(∞:ℕ∞ω))
  have hQ : IsCompact Q := hK.inter_right
    (ContinuousLinearMap.isOpen_injective.preimage hD.continuous).isClosed_compl
  obtain ⟨ρ,hρ,hsupp,hsuppU,hbounds,hplateau⟩ :=
    exists_interior_cutoff hQ hU (fun z hz=>hKU hz.1)
  obtain ⟨ηA,hηA,hstableA⟩ := exists_small_preserving_compact c ρ hc hρ hA himmA
  obtain ⟨R,hR,hRbound⟩ := hsupp.isBounded.exists_pos_norm_le
  let η := ε/(2*(R+1))
  have hη : 0<η := div_pos hε (by positivity)
  obtain ⟨v,w,hv,hw,hg,hnew,hfixed⟩ := exists_relative_immersion c ρ hc hρ hsupp hK.isClosed
    (fun z hz hn=>by by_contra hc; exact hn ⟨hz,hc⟩) hplateau (lt_min hη hηA)
  refine ⟨cutoffAffine c ρ v w,hg,?_,?_,tsupport ρ,hsupp,hsuppU,hfixed⟩
  · intro z hz
    rcases hz with hz|hz
    · exact hnew z hz
    · exact hstableA v w (hv.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) z hz
  · intro z
    by_cases hz : z∈tsupport ρ
    · calc
        ‖cutoffAffine c ρ v w z-c z‖ ≤ ‖z‖*(‖v‖+‖w‖) := norm_cutoffAffine_sub_le c ρ v w z (hbounds z)
        _ ≤ R*(‖v‖+‖w‖) := mul_le_mul_of_nonneg_right (hRbound z hz) (by positivity)
        _ < R*(η+η) := mul_lt_mul_of_pos_left
          (add_lt_add (hv.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _))) hR
        _ < ε := by dsimp [η]; field_simp; nlinarith
    · rw [(hfixed z hz).self_of_nhds,sub_self,norm_zero]
      exact hε

end Poincare4D.ManifoldRelativeImmersion
