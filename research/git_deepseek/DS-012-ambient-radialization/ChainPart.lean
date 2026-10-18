import OriginalCenterCompression
import WholeOriginalFamily
import LFBackward

/-! The first stage of the full original-center chain: the punctured chart cell and the
coordinate function for points moved into it. -/

open Set

namespace DSCenterChain

variable {M : Type*} [MetricSpace M] [ChartedSpace DSTubeModel.E4 M] [ContractibleSpace M]
  [T2Space M] {u : DSTubeModel.E4 → M}

/-- The punctured chart cell: the image of the small punctured ball. -/
def cell : Set M :=
  u '' (Metric.ball (0 : DSTubeModel.E4) DSTubeModel.bound ∩ ({0}ᶜ : Set DSTubeModel.E4))

theorem isOpen_cell (hu : Topology.IsOpenEmbedding u) : IsOpen (cell (u := u)) :=
  hu.isOpenMap _ (Metric.isOpen_ball.inter isOpen_compl_singleton)

theorem cell_nonempty (hu : Topology.IsOpenEmbedding u) : (cell (u := u)).Nonempty := by
  refine ⟨u ((DSTubeModel.bound / 2) • DSTubeModel.e0), ?_⟩
  refine ⟨(DSTubeModel.bound / 2) • DSTubeModel.e0, ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith [DSTubeModel.bound_pos]), DSTubeModel.e0_norm, mul_one]
    linarith [DSTubeModel.bound_pos]
  · intro h
    rcases smul_eq_zero.mp h with h3 | h3
    · linarith [DSTubeModel.bound_pos]
    · exact DSTubeModel.e0_ne_zero h3

/-- A point of the cell, as an element of `P0` (its coordinates avoid the origin). -/
noncomputable def coordsOfCell (y : M) (hy : y ∈ cell (u := u)) : DSTubeModel.P0 :=
  ⟨Classical.choose hy, by
    have h : Classical.choose hy ∈
        (Metric.ball (0 : DSTubeModel.E4) DSTubeModel.bound ∩ ({0}ᶜ : Set DSTubeModel.E4)) :=
      (Classical.choose_spec hy).1
    exact h.2⟩


theorem coordsOfCell_mem_ball (y : M) (hy : y ∈ cell (u := u)) :
    ‖((coordsOfCell y hy : DSTubeModel.P0) : DSTubeModel.E4)‖ < DSTubeModel.bound := by
  have h : Classical.choose hy ∈
      (Metric.ball (0 : DSTubeModel.E4) DSTubeModel.bound ∩ ({0}ᶜ : Set DSTubeModel.E4)) :=
    (Classical.choose_spec hy).1
  simpa [coordsOfCell, Metric.mem_ball, dist_zero_right] using h.1

theorem coordsOfCell_val (y : M) (hy : y ∈ cell (u := u)) :
    u ((coordsOfCell y hy : DSTubeModel.P0) : DSTubeModel.E4) = y :=
  (Classical.choose_spec hy).2

end DSCenterChain
