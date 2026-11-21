import R3CB8AttachmentTop
import R3CB4CoreBoundary
import R3CB7R31Witness

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1024
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle BlockPin EmbeddedShadowAnnulus EmbeddedShadowCollar)
open PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Row34R3 (last_torus_physicalBoundary nodeBlock_same_depth_vertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open Row4Design (theorem41Strong embeddedShadowStrong)

/-- Endpoint equations are between the literal marked attaching generator
and the tori of the old stage. -/
structure ShadowTopRead (Q : LevelTree) (a : PortIndex Q 3) where
  meet : AnnulusCircle Q a × (S1 × S1)
  own : ∀ z p, blockIn Q 3 3 le_rfl a.1 (generatorCircle Q 3 a z) = distinguishedTorus Q 3 3 le_rfl a.1 a.2 p ↔
    z = meet.1 ∧ p = meet.2
  other : ∀ b : PortIndex Q 3, a ≠ b → ∀ z p,
    blockIn Q 3 3 le_rfl a.1 (generatorCircle Q 3 a z) ≠ distinguishedTorus Q 3 3 le_rfl b.1 b.2 p

private theorem shadow_torus_block_hit {Q : LevelTree} {v : FiniteBranchingPlumbingTower.Vertex Q 3}
    (k l : Fin (Q.kinkCount 3 v)) (z : AnnulusCircle Q ⟨v,k⟩) (p : S1 × S1) :
    blockIn Q 3 3 le_rfl v (generatorCircle Q 3 ⟨v,k⟩ z) = distinguishedTorus Q 3 3 le_rfl v l p ↔
      k = l ∧ z = topGeneratorMark (Q.sign 3 v) (fun j => childCount Q 3 ⟨v,j⟩) k ∧
        p = topContactAngle (Q.sign 3 v k) := by
  change blockIn Q 3 3 le_rfl v (generatorCircle Q 3 ⟨v,k⟩ z) =
    blockIn Q 3 3 le_rfl v (FiniteKinkPlumbing.localInclusion (Q.sign 3 v) l (torusPatch (Q.sign 3 v l) p)) ↔ _
  rw [(SmoothStageLead.blockIn_injective Q 3 3 le_rfl v).eq_iff]
  exact center_torus_hit_iff (Q.sign 3 v) (fun j => childCount Q 3 ⟨v,j⟩) k l z p

/-- Every actual top generator has exactly its prescribed contact, for either kink sign. -/
def actualShadowTopRead (Q : LevelTree) (a : PortIndex Q 3) : ShadowTopRead Q a := by
  rcases a with ⟨v,k⟩
  refine ⟨(topGeneratorMark (Q.sign 3 v) (fun j => childCount Q 3 ⟨v,j⟩) k,
    topContactAngle (Q.sign 3 v k)),fun z p => ?_,?_⟩
  · simpa only [true_and,eq_self] using shadow_torus_block_hit k k z p
  · rintro ⟨w,l⟩ hab z p h
    have H : nodeBlock Q 3 v (generatorCircle Q 3 ⟨v,k⟩ z) =
        nodeBlock Q 3 w (FiniteKinkPlumbing.localInclusion (Q.sign 3 w) l
          (torusPatch (Q.sign 3 w l) p)) := congrArg (fun x : Stage Q 3 => x.val) h
    have hv : v = w := nodeBlock_same_depth_vertex (Q := Q) (d := 3) H
    subst w
    have hk := (shadow_torus_block_hit k l z p).mp h
    exact hab (by cases hk.1; rfl)

def unaryTerminalPort : PortIndex unary 3 := ⟨(0 : Fin 1),(0 : Fin 1)⟩

/-- The unary pinned host uses the same occupied top contact, before an
inner reembedding is selected. -/
theorem unary_terminal_top_contact :
    ∃ z : AnnulusCircle unary unaryTerminalPort, ∃ p : S1 × S1,
      blockIn unary 3 3 le_rfl unaryTerminalPort.1 (generatorCircle unary 3 unaryTerminalPort z) =
        distinguishedTorus unary 3 3 le_rfl unaryTerminalPort.1 unaryTerminalPort.2 p := by
  let H := actualShadowTopRead unary unaryTerminalPort
  exact ⟨H.meet.1,H.meet.2,(H.own _ _).2 ⟨rfl,rfl⟩⟩

end Poincare4D.Row34R31
