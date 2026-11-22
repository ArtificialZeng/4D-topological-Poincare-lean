import R11FLeavesR2

namespace Poincare4D.R11F.R2

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open OriginalCountableMorseDecomposition
open Section10Skeleton H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/-- The repaired row 11 frame. Every final belt is indexed by the extension
of the SAME marked disks on the original H4 returns. -/
theorem h5TargetAt_of_leaves (disks : SelectedDisks Pk Ho)
    (moves : CompatibleExtensions Pk Ho disks)
    (belts : finalBeltsLeaf Pk Ho moves.b.side moves.x.side) : H5TargetAt Pk Ho := by
  obtain ⟨L,he,hl,hp⟩ := belts
  exact ⟨⟨moves.b.side,moves.x.side,L,he,hl,hp⟩⟩

/-- Old witnesses, if present, canonically forget to the revised output.
This checks that the entire change is in the two deleted fixation equations. -/
def H5Output.ofFrozen (I : H5OutputR4 Pk.toR3 Ho) : H5Output Pk Ho where
  b := I.b
  x := I.x
  belts := ⟨I.belts.belt,I.belts.honest,I.belts.plus,I.belts.minus⟩
  belt_embedding := I.belt_embedding
  belt_level := I.belt_level
  final_pairing := by
    intro i k a
    rcases a with a | (a | a) <;> exact I.final_pairing i k _

/-- The frozen complex delta and actual belt identification still give the
same final H6 crossing data in every column. -/
theorem H5Output.final_delta (I : H5Output Pk Ho)
    (i : ℕ) (k : Fin (B.core.raw.Xhandles i).three) (a : AIndex Pk.toR3.T i) :
    (Pk.toR3.N.matching i k = a → ∃ p,
      movedD Pk.toR3 I.x.Xmove i k ∩ range (I.belts.belt i a) = {p} ∧
      Nonempty (Section10SkeletonR2.StandardTransversePointR2 (Pk.toR3.T.M2 i)
        (range (I.belts.belt i a)) (movedD Pk.toR3 I.x.Xmove i k) p)) ∧
    (Pk.toR3.N.matching i k ≠ a →
      Disjoint (movedD Pk.toR3 I.x.Xmove i k) (range (I.belts.belt i a))) := by
  have hp := I.final_pairing i k a
  constructor
  · intro hm
    obtain ⟨p,he,_⟩ := (I.x.delta i k a).1 hm
    exact ⟨p,hp.1.trans he,hp.2 hm p he⟩
  · intro hm
    rw [Set.disjoint_iff_inter_eq_empty, hp.1]
    exact Set.disjoint_iff_inter_eq_empty.mp ((I.x.delta i k a).2 hm)

end Poincare4D.R11F.R2
