import LensSourceRetraction

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
namespace Poincare4D.ActualCollarImmersionBridge
open WholeWhitneyCollar CollarFillingInsertion
universe u

/-- Genuine global extension by a source clamp and two source cutoffs.
The open target condition is retained globally. No extension into X is an input. -/
theorem lens_global_extension {X : Type u} [TopologicalSpace X]
    (F : C(Lens,X)) (c : Plane→X) (N : Set Plane)
    (hN : IsOpen N) (hfront : frontier lens⊆N) (hc : ContinuousOn c N)
    (hag : ∀ z : Lens, z.val∈N → F z=c z.val)
    (I : Set X) (hI : IsOpen I) (hFI : ∀ z : Lens, F z∈I) :
    ∃ (δ : C(Plane,X)) (V : Set Plane), IsOpen V ∧ frontier lens⊆V ∧ V⊆N ∧
      (∀ z : Lens, δ z.val=F z) ∧ (∀ z∈V, δ z=c z) ∧
      (∀ z, δ z∈I) ∧ ∃ x₀ : X, ∀ z, 3<‖z‖ → δ z=x₀ := by
  classical
  let M : Set Plane := N∩c ⁻¹' I
  have hMo : IsOpen M := hc.isOpen_inter_preimage hN hI
  have hMf : frontier lens⊆M := by
    intro z hz
    have hm : z∈lens := isClosed_lens.closure_eq ▸ hz.1
    refine ⟨hfront hz,?_⟩
    change c z∈I
    rw [←hag ⟨z,hm⟩ (hfront hz)]
    exact hFI _
  have hcover : lens⊆interior lens∪M := by
    intro z hz
    by_cases hi : z∈interior lens
    · exact Or.inl hi
    · exact Or.inr (hMf ⟨subset_closure hz,hi⟩)
  obtain ⟨ε,hε,hεsub⟩ := isCompact_lens.exists_cthickening_subset_open
    (isOpen_interior.union hMo) hcover
  let K : Set Plane := cthickening ε lens
  let H : Plane→X := fun z => F (lensClamp z)
  have hH : Continuous H := F.continuous.comp continuous_lensClamp
  let G : Plane→X := fun z => if z∈lens then H z else c z
  have hG : ContinuousOn G K := by
    apply ContinuousOn.if
    · intro z hz
      have hmem : z∈lens := isClosed_lens.closure_eq ▸ hz.2.1
      change F (lensClamp z)=c z
      rw [lensClamp_eq ⟨z,hmem⟩]
      exact hag _ (hfront hz.2)
    · exact hH.continuousOn
    · apply hc.mono
      intro z hz
      have hh : z∈closure lensᶜ := hz.2
      rw [closure_compl] at hh
      rcases hεsub hz.1 with hi | hm
      · exact False.elim (hh hi)
      · exact hm.1
  have hGc : ∀ z∈N, G z=c z := by
    intro z hz
    dsimp [G,H]
    split_ifs with hm
    · rw [lensClamp_eq ⟨z,hm⟩]
      exact hag _ hz
    · rfl
  have hGI : ∀ z∈K, G z∈I := by
    intro z hz
    dsimp [G,H]
    split_ifs with hm
    · exact hFI _
    · rcases hεsub hz with hi | hi
      · exact False.elim (hm (interior_subset hi))
      · exact hi.2
  have hδcont : Continuous (G ∘ nearRetraction ε ∘ farFold) := by
    rw [←continuousOn_univ]
    exact hG.comp ((continuous_nearRetraction ε hε).comp continuous_farFold).continuousOn
      (fun z _ => nearRetraction_mem ε hε (farFold z))
  let δ : C(Plane,X) := ⟨_,hδcont⟩
  let W : Set Plane := {z | ‖z-(lensClamp z).val‖<ε}
  have hWo : IsOpen W := isOpen_lt
    (continuous_id.sub (continuous_subtype_val.comp continuous_lensClamp)).norm continuous_const
  let V : Set Plane := M∩(W∩ball 0 2)
  have hVo : IsOpen V := hMo.inter (hWo.inter isOpen_ball)
  have hVf : frontier lens⊆V := by
    intro z hz
    have hm : z∈lens := isClosed_lens.closure_eq ▸ hz.1
    refine ⟨hMf hz,?_,?_⟩
    · change ‖z-(lensClamp z).val‖<ε
      rw [lensClamp_eq ⟨z,hm⟩,sub_self,norm_zero]
      exact hε
    · simpa only [mem_ball,dist_zero_right] using
        (lens_norm_le ⟨z,hm⟩).trans_lt (by norm_num : (1:ℝ)<2)
  refine ⟨δ,V,hVo,hVf,fun _ hz=>hz.1.1,?_,?_,?_,?_⟩
  · intro z
    change G (nearRetraction ε (farFold z.val))=F z
    rw [farFold_eq z.val ((lens_norm_le z).trans (by norm_num : (1:ℝ)≤2))]
    have hr : ‖z.val-(lensClamp z.val).val‖≤ε := by
      rw [lensClamp_eq z,sub_self,norm_zero]; exact hε.le
    rw [nearRetraction_eq ε hε z.val hr]
    simp only [G,H,ite_eq_left z.property,lensClamp_eq z]
  · intro z hz
    change G (nearRetraction ε (farFold z))=c z
    have hb : ‖z‖≤2 := by
      have hh : dist z 0<2 := hz.2.2
      simpa only [dist_zero_right] using hh.le
    rw [farFold_eq z hb,nearRetraction_eq ε hε z hz.2.1.le]
    exact hGc z hz.1.1
  · intro z
    exact hGI _ (nearRetraction_mem ε hε (farFold z))
  · refine ⟨G (nearRetraction ε 0),?_⟩
    intro z hz
    change G (nearRetraction ε (farFold z))=G (nearRetraction ε 0)
    rw [farFold_zero z hz.le]

end Poincare4D.ActualCollarImmersionBridge
