import SourceRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy

theorem finite_positive_bound {J : Type*} [Fintype J] (r : J → ℝ)
    (hr : ∀ j, 0 < r j) : ∃ ε > 0, ∀ j, ε ≤ r j := by
  classical
  have h : ∀ s : Finset J, ∃ ε > 0, ∀ j ∈ s, ε ≤ r j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨ε,hε,hs⟩ := ih
      refine ⟨min ε (r a),lt_min hε (hr a),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs j hj)
  obtain ⟨ε,hε,hεr⟩ := h Finset.univ
  exact ⟨ε,hε,fun j => hεr j (Finset.mem_univ j)⟩

theorem closedPolydisk_mono {ε η : ℝ} (h : ε ≤ η) : closedPolydisk ε ⊆ closedPolydisk η :=
  Set.prod_mono (Metric.closedBall_subset_closedBall h) (Metric.closedBall_subset_closedBall h)

def SourceNormalization.shrink {C : TriangularChange} {R : Set Ambient} {ε η : ℝ}
    (N : SourceNormalization C R η) (h : ε ≤ η) : SourceNormalization C R ε :=
  { N with core_sub := (closedPolydisk_mono h).trans N.core_sub }

theorem finite_source_rooms {J : Type*} [Fintype J] (C : J → TriangularChange)
    (R : Set Ambient) (hR : IsOpen R) (h0 : (0:Ambient) ∈ R) :
    ∃ ε > 0, ∀ j, Nonempty (SourceNormalization (C j) R ε) := by
  classical
  have h : ∀ j, ∃ ε > 0, Nonempty (SourceNormalization (C j) R ε) :=
    fun j => sourceRoomTarget_holds (C j) R hR h0
  choose r hr hN using h
  obtain ⟨ε,hε,he⟩ := finite_positive_bound r hr
  exact ⟨ε,hε,fun j => ⟨(Classical.choice (hN j)).shrink (he j)⟩⟩

theorem SourceNormalization.inverse_matching {C : TriangularChange} {R : Set Ambient}
    {ε : ℝ} (N : SourceNormalization C R ε) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (p : Ambient) (hp : p ∈ N.V) :
    (N.Psi t).symm (C.Lambda.symm (triangularPath C t p)) = p := by
  rw [← N.matching t ht p hp]
  exact (N.Psi t).symm_apply_apply p

theorem SourceNormalization.outside_room {C : TriangularChange} {R : Set Ambient}
    {ε : ℝ} (N : SourceNormalization C R ε) (t : ℝ) :
    EqOn (N.Psi t) id Rᶜ ∧ EqOn (N.Psi t).symm id Rᶜ := by
  have h : Rᶜ ⊆ N.Qᶜ := compl_subset_compl.mpr N.Q_sub
  exact ⟨(N.outside t).1.mono h,(N.outside t).2.mono h⟩

end Poincare4D.ActualSupportedPlumbingIsotopy
