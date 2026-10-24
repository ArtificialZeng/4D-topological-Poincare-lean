import RelativeAnnularFullFeetRaw

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeAnnularFullFeet
open Set Metric Topology

/-- A uniform positive closed normal radius is derived, not supplied. The compact
parameter may include the entire circle, the entire clock interval, or both ends. -/
theorem exists_normal_radius {X E M : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [TopologicalSpace M] (R : ℝ) (hR : 0 < R)
    (F : X × closedBall (0 : E) R → M) (hF : Continuous F)
    (C : Set M) (hC : IsClosed C)
    (hzero : ∀ x, F (x, ⟨0, by simpa using hR.le⟩) ∉ C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ (x : X) (w : closedBall (0 : E) R), ‖(w : E)‖ ≤ δ → F (x,w) ∉ C := by
  let w0 : closedBall (0 : E) R := ⟨0,by simpa using hR.le⟩
  have hopen : IsOpen (F ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hF
  have hinc : (univ : Set X) ×ˢ {w0} ⊆ F ⁻¹' Cᶜ := by
    rintro ⟨x,w⟩ ⟨_,hw⟩
    rcases Set.mem_singleton_iff.mp hw with rfl
    exact hzero x
  obtain ⟨u,v,_,hv,hu,hv0,huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set X)) isCompact_singleton hopen hinc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv0 (show w0 ∈ {w0} from rfl)))
  refine ⟨min (R/2) (ε/2), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith),?_⟩
  intro x w hw
  apply huv
  refine ⟨hu (mem_univ x),hball ?_⟩
  change dist w w0 < ε
  have hd : dist w w0 = ‖(w : E)‖ := by simp [w0, Subtype.dist_eq]
  rw [hd]
  exact hw.trans_lt ((min_le_right _ _).trans_lt (by linarith))

end Poincare4D.ActualRelativeAnnularFullFeet
