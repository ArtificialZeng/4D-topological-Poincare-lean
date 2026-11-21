import R3CB4CoreBoundary
import R3CCollarPushWitness

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle)
open PlacementContractR3 SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open Row34R3 (nodeBlock_distant_ne nodeBlock_same_depth_vertex
  blockIn_off_physical_of_off_block last_generator_physicalBoundary)

private abbrev center {Q : LevelTree} (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    Block (Q.sign 3 a.1) := generatorCircle Q 3 a z

theorem shadowCenter_on_block_boundary {Q : LevelTree} (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    center a z ∈ FiniteKinkBoundary.boundarySet (Q.sign 3 a.1) :=
  CoreFramedTubeBridge.explicitAttachMap_mem_boundary (Q.sign 3 a.1)
    (fun k => childCount Q 3 ⟨a.1,k⟩) a.2 (z,GlobalPlumbingCore.normalZero)

theorem shadowCenter_not_outer {Q : LevelTree} (a : PortIndex Q 3) (z : AnnulusCircle Q a)
    (w : FiniteKinkPorts.OuterTorus (Q.kinkCount 3 a.1)) :
    center a z ≠ FiniteKinkPlumbing.outerMark (Q.sign 3 a.1) w :=
  ThreeStageMeridian.explicitAttach_ne_outerMark (Q.sign 3 a.1)
    (childCount Q 3 a) a.2 (z,GlobalPlumbingCore.normalZero) w

def shadowBlockRay (Q : LevelTree) (a : PortIndex Q 3) :
    C(AnnulusCircle Q a × unitInterval, Block (Q.sign 3 a.1)) := by
  let f : C(AnnulusCircle Q a × unitInterval,Block (Q.sign 3 a.1)) :=
    (generatorCircle Q 3 a).comp ⟨Prod.fst,continuous_fst⟩
  exact ⟨fun p => FiniteKinkRetraction.homotopyFun (Q.sign 3 a.1) (unitInterval.symm p.2, f p),
    (FiniteKinkRetraction.continuous_homotopyFun (Q.sign 3 a.1)).comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk f.continuous)⟩

/-- The actual block retraction run backwards from the marked generator. -/
def shadowRay (Q : LevelTree) (a : PortIndex Q 3) :
    C(AnnulusCircle Q a × unitInterval, Stage Q 3) :=
  (blockIn Q 3 3 le_rfl a.1).comp (shadowBlockRay Q a)

theorem shadowRay_read (Q : LevelTree) (a : PortIndex Q 3)
    (p : AnnulusCircle Q a × unitInterval) :
    shadowRay Q a p = blockIn Q 3 3 le_rfl a.1 (FiniteKinkRetraction.homotopyFun
      (Q.sign 3 a.1) (unitInterval.symm p.2,generatorCircle Q 3 a p.1)) := rfl

theorem shadowRay_top (Q : LevelTree) (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    shadowRay Q a (z,1) = blockIn Q 3 3 le_rfl a.1 (generatorCircle Q 3 a z) := by
  rw [shadowRay_read,unitInterval.symm_one,FiniteKinkRetraction.homotopyFun_zero]

theorem shadowRay_top_outside {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) (z : AnnulusCircle Q a) : shadowRay Q a (z,1) ∉ range I.into := by
  rw [shadowRay_top]
  intro hi
  have hb := last_generator_physicalBoundary Q 3 a z
  have hm : blockIn Q 3 3 le_rfl a.1 (generatorCircle Q 3 a z) ∈
      range (rootMark Q 3) := by
    rw [← I.boundary_meet]
    exact ⟨hi,hb⟩
  obtain ⟨w,hw⟩ := hm
  exact nodeBlock_distant_ne (d := 0) (e := 3) (by decide) (rootVertex Q) _ a.1 _
    (congrArg (fun x : Stage Q 3 => x.val) hw)

theorem shadowRay_off_boundary (Q : LevelTree) (a : PortIndex Q 3)
    (p : AnnulusCircle Q a × unitInterval) (ht : (p.2 : ℝ) < 1) :
    shadowRay Q a p ∉ physicalBoundary Q 3 := by
  change blockIn Q 3 3 le_rfl a.1 (shadowBlockRay Q a p) ∉ physicalBoundary Q 3
  apply blockIn_off_physical_of_off_block le_rfl a.1
  have h₀ : (0 : ℝ) < ((unitInterval.symm p.2) : ℝ) := by
    change 0 < 1 - (p.2 : ℝ)
    linarith
  exact (ThreeStageMeridian.track_props _ _ (shadowCenter_on_block_boundary a p.1)
    (shadowCenter_not_outer a p.1) (unitInterval.symm p.2)).2 h₀

/-- The shell exists in every actual collar, even before the lower cut is chosen. -/
theorem shadowRay_outside_shell {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    (a : PortIndex Q 3) :
    ∃ U : Set unitInterval, IsOpen U ∧ 1 ∈ U ∧
      ∀ z (t : unitInterval), t ∈ U → shadowRay Q a (z,t) ∉ range I.into := by
  let V := shadowRay Q a ⁻¹' (range I.into)ᶜ
  have hV : IsOpen V := (isCompact_range I.into.continuous).isClosed.isOpen_compl.preimage
    (shadowRay Q a).continuous
  have htop : (univ : Set (AnnulusCircle Q a)) ×ˢ ({1} : Set unitInterval) ⊆ V := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    have e : t = 1 := ht
    subst t
    exact shadowRay_top_outside I a z
  obtain ⟨W,U,_,hU,hW,hOne,hWU⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hV htop
  exact ⟨U,hU,hOne (mem_singleton 1),fun z t ht => hWU ⟨hW (mem_univ z),ht⟩⟩

end Poincare4D.Row34R31
