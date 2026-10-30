import PlanarProtectedRooms
import PlanarRefBallChartPalaisTransport

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Filter Topology

/-- A compactly supported motion with an exact affine translation germ. -/
def TranslationMotion (U : Set ℂ) (p q : ℂ) : Prop :=
  ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K⊆U ∧
    (∀ z∉K, F z=z ∧ F.symm z=z) ∧ F =ᶠ[𝓝 p] (fun z => z+(q-p))

theorem TranslationMotion.point {U : Set ℂ} {p q : ℂ} (h : TranslationMotion U p q) :
    ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K⊆U ∧
      (∀ z∉K, F z=z ∧ F.symm z=z) ∧ F p=q ∧
      F =ᶠ[𝓝 p] (fun z => z+(q-p)) := by
  obtain ⟨F,K,hK,hKU,hfix,hg⟩ := h
  refine ⟨F,K,hK,hKU,hfix,?_,hg⟩
  exact hg.eq_of_nhds.trans (by abel)

/-- Existing dimension-generic full closed-ball translation supplies local motions. -/
theorem local_translation_motion (U : Set ℂ) (hU : IsOpen U) (p : ℂ) (hp : p∈U) :
    ∃ V∈𝓝 p, V⊆U ∧ ∀ q∈V, TranslationMotion U p q := by
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  refine ⟨ball p (ε/4),ball_mem_nhds p (by positivity),?_,?_⟩
  · exact (ball_subset_ball (by linarith)).trans hεU
  · intro q hq
    have hqp : ‖q-p‖<ε/4 := by simpa only [mem_ball,dist_eq_norm] using hq
    obtain ⟨D,hD,hfix⟩ := DifferentialGeometry.Analysis.exists_compact_diffeomorph_translate_on_closedBall
      p q (r:=ε/4) (R:=ε/2) (by positivity) (by linarith)
    refine ⟨D.toHomeomorph,closedBall p (ε/2),isCompact_closedBall _ _,?_,hfix,?_⟩
    · exact (closedBall_subset_ball (by linarith)).trans hεU
    · filter_upwards [closedBall_mem_nhds p (by positivity : 0<ε/4)] with z hz
      exact hD z hz

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.local_translation_motion
