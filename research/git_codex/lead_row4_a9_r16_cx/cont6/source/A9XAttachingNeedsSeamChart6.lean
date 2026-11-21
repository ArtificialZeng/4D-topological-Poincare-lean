import A9XAttachingResidue6
import A9XLiteralContact5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockSum)

/-- At the finite attachment the fixed core value has representatives in
two different blocks. No block-interior chart can read that point. -/
theorem joinedCore_attaching_not_blockInterior {Q : LevelTree} (a : PortIndex Q 1)
    (x : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (d : ℕ) (hd : d ≤ 2) (v : Vertex Q d)
    (q : ThreeStageSmoothAtlas.blockInterior (Q.sign d v)) :
    blockIn Q 2 d hd v q.val ≠ (joinedCore a x.val).val := by
  intro h
  obtain ⟨hD,hC⟩ := joinedCore_attaching_value a x
  let w := (Q.children 1).symm a
  let p := connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (x,1)
  let e : FiniteKinkCore.SourceDisk (childCount Q 1 a) :=
    ⟨x.val,mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp x.property).le⟩
  let t := FiniteKinkCore.coreDisk (Q.sign 2 w) e
  have e1 : blockIn Q 2 d hd v q.val = blockIn Q 2 1 one_le_two a.1 p := h.trans hC
  have e2 : blockIn Q 2 d hd v q.val = blockIn Q 2 2 le_rfl w t := h.trans hD
  have h1 := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val e1)
  have h2 := SmoothStageLead.nodeBlock_eq_of_interior Q q.property (congrArg Subtype.val e2)
  have hd₁ : d = 1 := congrArg (fun b : BlockSum Q => b.1.1) h1
  have hd₂ : d = 2 := congrArg (fun b : BlockSum Q => b.1.1) h2
  exact (by decide : (1 : ℕ) ≠ 2) (hd₁.symm.trans hd₂)

theorem joinedCore_attaching_not_blockChart {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1)
    (x : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (childCount Q 1 a)))
    (d : ℕ) (hd : d ≤ 2) (v : Vertex Q d) (i : Option (FiniteKinkPorts.Label (Q.kinkCount d v))) :
    letI := S.charts
    ∀ (φ : PartialDiffeomorph 𝓘(ℝ,FourSpace) (𝓡∂ 4) FourSpace (Stage Q 2) ∞)
      (hsrc : φ.source = ThreeStageSmoothAtlas.blockSrc i),
      (∀ p hp, φ p = blockIn Q 2 d hd v (ThreeStageSmoothAtlas.blockMap (Q.sign d v) i ⟨p,hp⟩).val) →
      (joinedCore a x.val).val ∉ φ.target := by
  letI := S.charts
  intro φ hsrc hread hz
  let e := φ.toOpenPartialHomeomorph
  let p := e.symm (joinedCore a x.val).val
  have hp : p ∈ φ.source := e.map_target hz
  let q := ThreeStageSmoothAtlas.blockMap (Q.sign d v) i ⟨p,hsrc ▸ hp⟩
  have h : blockIn Q 2 d hd v q.val = (joinedCore a x.val).val :=
    (hread p (hsrc ▸ hp)).symm.trans (e.right_inv hz)
  exact joinedCore_attaching_not_blockInterior a x d hd v q h

end Poincare4D.A9X
