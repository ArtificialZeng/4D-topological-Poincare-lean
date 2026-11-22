import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

/-! Connectedness after a circle-surgery cut. A path to the old tube can
be stopped at its first frontier point, then run along the frontier.
The exact H2 surgery decomposition is a separate geometric input. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.H3X

private theorem joined_to_frontier {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClosed S) {x y : X}
    (γ : Path x y) (hx : x ∈ (interior S)ᶜ) (hy : y ∈ S) :
    ∃ z ∈ frontier S, JoinedIn (interior S)ᶜ x z := by
  let times := Icc (0 : ℝ) 1 ∩ γ.extend ⁻¹' S
  have ht : IsCompact times :=
    isCompact_Icc.inter_right (hS.preimage γ.continuous_extend)
  have ht₁ : (1 : ℝ) ∈ times := ⟨by norm_num, by simpa using hy⟩
  obtain ⟨a, ha, hmin⟩ := ht.exists_isMinOn ⟨1,ht₁⟩ continuous_id.continuousOn
  have ha₀ : 0 ≤ a := ha.1.1
  have ha₁ : a ≤ 1 := ha.1.2
  have hfirst {t : ℝ} (ht₀ : 0 ≤ t) (hta : t < a) : γ.extend t ∉ S := by
    intro htS
    have hmem : t ∈ times := ⟨⟨ht₀, hta.le.trans ha₁⟩,htS⟩
    exact (not_le_of_gt hta) (hmin hmem)
  have hbound : γ.extend a ∈ (interior S)ᶜ := by
    by_cases hz : a = 0
    · simpa [hz] using hx
    · have hac : a ∈ closure (Ioo (0 : ℝ) a) := by
        rw [closure_Ioo (Ne.symm hz)]
        exact ⟨ha₀,le_rfl⟩
      have haim := mem_closure_image γ.continuous_extend.continuousAt hac
      have hsca : γ.extend '' Ioo (0 : ℝ) a ⊆ Sᶜ := by
        rintro _ ⟨t,ht',rfl⟩
        exact hfirst ht'.1.le ht'.2
      have hc := closure_mono hsca haim
      rwa [closure_compl] at hc
  have hfront : γ.extend a ∈ frontier S := by
    rw [frontier, hS.closure_eq]
    exact ⟨ha.2,hbound⟩
  refine ⟨γ.extend a,hfront,?_⟩
  have hj : JoinedIn (interior S)ᶜ (γ.extend 0) (γ.extend a) := by
    refine ⟨γ.truncateOfLE ha₀,fun t => ?_⟩
    change γ.extend (min (max t.val 0) a) ∈ (interior S)ᶜ
    by_cases he : min (max t.val 0) a = a
    · rwa [he]
    · have hle := min_le_right (max t.val 0) a
      have hnn : 0 ≤ min (max t.val 0) a := le_min (le_max_right _ _) ha₀
      exact fun hi => hfirst hnn (lt_of_le_of_ne hle he) (interior_subset hi)
  simpa only [γ.extend_zero] using hj

theorem circle_surgery_cut_connected {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {S : Set X} (hS : IsClosed S) (hfront : IsPathConnected (frontier S)) :
    IsPathConnected (interior S)ᶜ := by
  obtain ⟨b,hb⟩ := hfront.nonempty
  have hsub : frontier S ⊆ (interior S)ᶜ := fun _ hp => hp.2
  refine ⟨b,hsub hb,fun x hx => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined x b
  have hbS : b ∈ S := hS.closure_eq ▸ hb.1
  obtain ⟨z,hz,hxz⟩ := joined_to_frontier hS γ hx hbS
  exact ((hfront.joinedIn b hb z hz).mono hsub).trans hxz.symm

/-- After identifying the untouched part of the old level with its image in
the new level, the replacement handle part attaches along a nonempty frontier. -/
theorem circle_surgery_glue_connected {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
    {S : Set X} (hS : IsClosed S) (hfront : IsPathConnected (frontier S))
    (keep : C(((interior S)ᶜ : Set X),Y)) {filling : Set Y} (hf : IsPathConnected filling)
    (hmeet : (range keep ∩ filling).Nonempty) :
    IsPathConnected (range keep ∪ filling) := by
  letI := isPathConnected_iff_pathConnectedSpace.mp (circle_surgery_cut_connected hS hfront)
  exact (isPathConnected_range keep.continuous).union hf hmeet

#print axioms circle_surgery_cut_connected
#print axioms circle_surgery_glue_connected
end Poincare4D.H3X
