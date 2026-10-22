import SupportedPath
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
theorem small_track (C : TriangularChange) (U : Set Ambient) (hU : IsOpen U)
    (h0 : (0:Ambient) ∈ U) :
    ∃ ε > 0, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closedPolydisk ε,
      triangularPath C t x ∈ U := by
  have hopen : IsOpen ((fun p : ℝ × Ambient => triangularPath C p.1 p.2) ⁻¹' U) :=
    hU.preimage (triangularPath_joint_smooth C).1.continuous
  have hsub : Icc (0:ℝ) 1 ×ˢ ({0} : Set Ambient) ⊆
      (fun p : ℝ × Ambient => triangularPath C p.1 p.2) ⁻¹' U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    simp only [mem_singleton_iff] at hx
    change triangularPath C t x ∈ U
    rw [hx,map_zero]
    exact h0
  obtain ⟨T,V,_,hV,hT,hzero,hprod⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp hV 0 (hzero (mem_singleton 0))
  refine ⟨r/2,by linarith,?_⟩
  intro t ht x hx
  change (t,x) ∈ (fun p : ℝ × Ambient => triangularPath C p.1 p.2) ⁻¹' U
  apply hprod
  refine ⟨hT ht,hrV ?_⟩
  have hx1 : ‖x.1‖ ≤ r/2 := by simpa [closedPolydisk,Metric.mem_closedBall] using hx.1
  have hx2 : ‖x.2‖ ≤ r/2 := by simpa [closedPolydisk,Metric.mem_closedBall] using hx.2
  change dist x 0 < r
  rw [dist_zero_right,Prod.norm_def]
  exact lt_of_le_of_lt (max_le hx1 hx2) (by linarith)

end Poincare4D.ActualSupportedPlumbingIsotopy
