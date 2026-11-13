import SBA5ResidualR2Choice
import SBaseChildCompat
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage)
open SmoothStageLead SSLeafCarrier
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index)

/-- Exact reduction to SAME-BLOCK raw transition compatibility. Other blocks
are disjoint after the off-seam restriction; no shape certificate is invented. -/
theorem raw_transition_to_base (T : LevelTree) (m : ℕ)
    (A : ∀ d (v : Vertex T d), RawAtlas (T.sign d v))
    (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (e : SBase.Chart (T.sign d v))
    (hU : Nonempty (BaseR2.offBlock T m d hd v))
    (hc : ∀ j, Compat e ((A d v).chart j)) (j : BaseR2.BaseIndex T m A) :
    Compat (transport (BaseR2.offBlock T m d hd v) hU (offSeamMap T m d hd v)
      (isOpenEmbedding_offSeamMap T m d hd v) e) (BaseR2.baseChart T m A j) := by
  rcases j with ⟨d',hd',v',j,hV⟩
  by_cases hi : (⟨d,v⟩ : Index T) = ⟨d',v'⟩
  · cases hi
    exact transport_compat _ _ _ _ _ _ (hc j)
  · apply compat_of_disjoint
    apply disjoint_left.mpr
    rintro x ⟨p,hp,rfl⟩ ⟨q,hq,hx⟩
    exact p.property (block_meet_seam T m hd hd' v v' p.val q.val hi hx.symm)

theorem raw_transition_to_selected_base (hA1 : SBase.A1) (T : LevelTree) (m d : ℕ)
    (hd : d ≤ m) (v : Vertex T d) (e : SBase.Chart (T.sign d v))
    (hU : Nonempty (BaseR2.offBlock T m d hd v))
    (hc : ∀ j, Compat e ((BaseR2.rawOfA1 T hA1 d v).chart j))
    (j : (BaseR2.baseOfA1 T m hA1).ι) :
    Compat (transport (BaseR2.offBlock T m d hd v) hU (offSeamMap T m d hd v)
      (isOpenEmbedding_offSeamMap T m d hd v) e) ((BaseR2.baseOfA1 T m hA1).chart j) :=
  raw_transition_to_base T m (BaseR2.rawOfA1 T hA1) d hd v e hU hc j

/-- The proved A4 normal-chart compatibility transports without any additional
geometric assumption. It does not assert that every selected base chart is normal. -/
theorem child_normal_transport_compat (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ cθ η : ℝ) (c : ℂ) (e : SBase.Chart (T.sign d v))
    (hη : η < GlobalSelfPlumbing.normalRadius) (he : SBase.NormalChart (T.sign d v) c cθ η e)
    (hU : Nonempty (BaseR2.offBlock T m d hd v)) :
    Compat
      (transport (BaseR2.offBlock T m d hd v) hU (offSeamMap T m d hd v)
        (isOpenEmbedding_offSeamMap T m d hd v) (SBase.childChart (T.sign d v) hδ hε0 hε τ θ))
      (transport (BaseR2.offBlock T m d hd v) hU (offSeamMap T m d hd v)
        (isOpenEmbedding_offSeamMap T m d hd v) e) :=
  transport_compat _ _ _ _ _ _ (SBase.childChart_normal_compat (T.sign d v) hδ hε0 hε τ θ cθ η c e hη he)
end Poincare4D.SBA5.R2
