import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16F_CaseAOwnEntryClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_16D_CaseAParentModelEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The fixed-band entry is compatible with the chosen Voronoi chart
and with the actual glued-family exterior part. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- For any preselected injective chart neighborhood, the expansion
ceiling can be chosen to keep the entire wide shell in that very chart.
This avoids choosing two unrelated injective neighborhoods. -/
theorem cdx25p1_wide_shell_ceiling_in_open
    (V : Set Euc4) (hV : IsOpen V) (hMod : modelPuncturedTorus4D ⊆ V) :
    ∃ a : ℝ, 0 < a ∧ ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
      S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
      |τ|+(5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
      ∀ sgn : Bool,
        cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V := by
  obtain ⟨a,ha,hSub⟩ := s2b_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hV hMod
  refine ⟨a,ha,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp ht hsmall sgn
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ :=
    cdxUltra25_widePinchedA_repr hp sgn ht (swarmFullThickTorus4D_subset_openDom hz)
  let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
  obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ:=Θ) (φ:=Φ) hp.hεs0.le hv.le
  apply hSub
  rw [show cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z = torusThickMap Θ.1 Φ.1 v from hEq]
  refine Metric.mem_thickening_iff.mpr ⟨_,?_,hd.trans_lt hsmall⟩
  exact ⟨((Θ,Φ),⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩),⟨by
    change (1/16:ℝ) ≤ ‖Θ.1-torusBaseE0‖^2+‖Φ.1-torusBaseE0‖^2
    linarith only [hQ],trivial⟩,rfl⟩

/-- The analogous claim for the original narrow angular bump. -/
theorem cdx25p1_bumped_shell_ceiling_in_open
    (V : Set Euc4) (hV : IsOpen V) (hMod : modelPuncturedTorus4D ⊆ V) :
    ∃ a : ℝ, 0 < a ∧ ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
      S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
      |τ|+(5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
      ∀ sgn : Bool,
        cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D ⊆ V := by
  obtain ⟨a,ha,hSub⟩ := s2b_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hV hMod
  refine ⟨a,ha,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp ht hsmall sgn
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ :=
    cdxUltra25_bumpedPinchedA_repr hp sgn ht (swarmFullThickTorus4D_subset_openDom hz)
  let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  have hQ := cdxUltra25_bumpedAngle_exterior hδ Φ.1 v
  obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ:=Θ) (φ:=Φ) hp.hεs0.le hv.le
  apply hSub
  rw [show cdxUltra25_bumpedPinchedA τ φ s ε_s ε_t0 ε_t1 sgn z = torusThickMap Θ.1 Φ.1 v from hEq]
  refine Metric.mem_thickening_iff.mpr ⟨_,?_,hd.trans_lt hsmall⟩
  exact ⟨((Θ,Φ),⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩),⟨by
    change (1/16:ℝ) ≤ ‖Θ.1-torusBaseE0‖^2+‖Φ.1-torusBaseE0‖^2
    linarith only [hQ],trivial⟩,rfl⟩

section Glued
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {Ψ F_start : Euc4 → M} {T_end : Bool → Euc4 → M}
  {L R_cap ε_cap r_H : ℝ}

/-- The actual glued-family exterior property supplies the precise
raw-shell containment used by the own-body collar theorem. -/
theorem cdx25p1_glued_exterior_sub_shell
    (GN : SwarmV5.SwarmGluedNeckFamily Ψ F_start T_end L R_cap ε_cap r_H)
    {ρ : ℝ} (hρ : 0 < ρ) (hρm : ρ ≤ GN.ρ_max)
    (z : Euc4) (hz : z ∈ modelPuncturedTorus4D)
    (hout : ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5/16)) :
    GN.torusMap ρ z ∈ T_end GN.sgnV1 '' swarmFullThickTorus4D := by
  rcases GN.houter_torus_sub hρ hρm z hz hout with h | h
  · exact (Set.image_mono inter_subset_left) h
  · obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := h
    have hq : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 := hw.2.1.trans (by norm_num)
    have hv := hw.2.2.trans (hρm.trans GN.hρ_le_one)
    refine ⟨torusChordMap w,?_,he⟩
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D hq hv

end Glued

#print axioms cdx25p1_wide_shell_ceiling_in_open
#print axioms cdx25p1_bumped_shell_ceiling_in_open
#print axioms cdx25p1_glued_exterior_sub_shell
end Poincare4DModern.Core
