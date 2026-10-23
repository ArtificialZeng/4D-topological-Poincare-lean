import TwoDimensionalSourceArcsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace Poincare4D.ActualTwoDimensionalSourceArcs
open CleanSphereArcs
open CoreReembedding.GeometricDualMeridian CoreReembedding.NormalCrossingMeridians

/-- Restrict the same physical-radius normal disk to a smaller closed disk.
Every point of the new disk avoids K, with the literal original coordinates. -/
theorem restrict_normal_disk_avoiding {X : Type} [TopologicalSpace X]
    (r : ℝ) (a : Radius r) (σ : C(Disk a.val,SphereTwo)) (hσ : Injective σ)
    (p : SphereTwo) (hcenter : σ (diskCenter a.property.1) = p)
    (dual : C(SphereTwo,X)) (c : OpenPartialHomeomorph (ℂ × ℂ) X)
    (hpatch : ∀ w, dual (σ w) = c (0,(w:ℂ)))
    (K : Set SphereTwo) (hK : IsCompact K) (hp : p ∉ K) :
    ∃ a' : Radius r, ∃ hle : a'.val ≤ a.val,
    ∃ σ' : C(Disk a'.val,SphereTwo),
      (∀ w, σ' w = σ ⟨w.val,closedBall_subset_closedBall hle w.property⟩) ∧
      Injective σ' ∧ σ' (diskCenter a'.property.1) = p ∧
      (∀ w, dual (σ' w) = c (0,(w:ℂ))) ∧
      IsCompact (range σ') ∧ IsClosed (range σ') ∧ range σ' ⊆ Kᶜ := by
  have hpre : σ ⁻¹' Kᶜ ∈ 𝓝 (diskCenter a.property.1) :=
    σ.continuous.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds (by simpa [hcenter] using hp))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hpre
  let a' : Radius r := ⟨min a.val (ε/2),
    lt_min a.property.1 (by linarith), (min_le_left _ _).trans_lt a.property.2⟩
  have hle : a'.val ≤ a.val := min_le_left _ _
  let j : C(Disk a'.val,Disk a.val) :=
    ⟨fun w => ⟨w.val,closedBall_subset_closedBall hle w.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let σ' : C(Disk a'.val,SphereTwo) := σ.comp j
  have hj : Injective j := by
    intro u v huv
    exact Subtype.ext (congrArg (fun z : Disk a.val => (z:ℂ)) huv)
  have hσ' : Injective σ' := hσ.comp hj
  have hrange : range σ' ⊆ Kᶜ := by
    rintro x ⟨w,rfl⟩
    apply hball
    change dist (w:ℂ) 0 < ε
    rw [dist_zero_right]
    have hw : ‖(w:ℂ)‖ ≤ a'.val := mem_closedBall_zero_iff.mp w.property
    have haε : a'.val ≤ ε/2 := min_le_right _ _
    linarith
  refine ⟨a',hle,σ',(fun _ => rfl),hσ',?_,?_,?_,?_,hrange⟩
  · exact hcenter
  · intro w
    exact hpatch (j w)
  · exact isCompact_range σ'.continuous
  · exact (isCompact_range σ'.continuous).isClosed

end Poincare4D.ActualTwoDimensionalSourceArcs

#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.restrict_normal_disk_avoiding
