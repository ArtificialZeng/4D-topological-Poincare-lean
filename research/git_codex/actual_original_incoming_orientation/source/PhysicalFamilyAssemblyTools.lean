import IncomingPositivePhysicalChangesTarget
import PositiveCompatibilityCompositionCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

/-- Pull the SAME positive transition witnesses back along actual intersection equations. -/
theorem positiveCompatOn_of_actual_equations {S₁ S₂ : Set Ambient} {X Y : Type*}
    (f : S₁ → X) (g : S₂ → X) (f' : S₁ → Y) (g' : S₂ → Y)
    (hEq : ∀ (p : S₁) (q : S₂), f p=g q → f' p=g' q)
    (h : positiveCompatOn f' g') : positiveCompatOn f g := by
  obtain ⟨τ,hτ,he,hp⟩ := h
  have hSub : {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g} ⊆
      {p | ∃ hp : p ∈ S₁, f' ⟨p,hp⟩ ∈ range g'} := by
    rintro p ⟨hs,q,hq⟩
    exact ⟨hs,q,(hEq ⟨p,hs⟩ q hq.symm).symm⟩
  exact ⟨τ,hτ.mono hSub,fun p q hh => he p q (hEq p q hh),fun p hh => hp p (hSub hh)⟩

theorem positive_physical_block_maps (T : FiniteBranchingPlumbingTower.LevelTree) (l : ℕ)
    (v : FiniteBranchingPlumbingTower.Vertex T l)
    (b b' : Option (FiniteKinkPorts.Label (T.kinkCount l v))) :
    positiveCompatOn (physicalBlockMap T l v b) (physicalBlockMap T l v b') := by
  apply positiveCompatOn_of_actual_equations _ _ (blockMap (T.sign l v) b) (blockMap (T.sign l v) b')
  · intro p q h
    exact Subtype.ext ((DistinguishedTorus.isEmbedding_blockIn T l v).injective h)
  · exact ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds _ (T.sign l v) b b'

theorem positiveCompatOn_identity_of_injective {S : Set Ambient} {X : Type*} (f : S → X) (hf : Injective f) :
    positiveCompatOn f f := by
  apply positiveCompatOn_of_pointwise id
  intro p q h
  exact ⟨contDiffAt_id,congrArg Subtype.val (hf h).symm,by simp⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn_of_actual_equations
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_physical_block_maps
