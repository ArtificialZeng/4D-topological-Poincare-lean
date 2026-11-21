import H345MotionR2

/-! Compare the two presentations of the repaired Row 11 data. The live
master route uses corrected returns directly. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H345.R2

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge
open H3 H45 H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} {Pk : PackageR4 B Q} {Ho : H4OutputR4 Pk}
  {H : H4Read Pk.toR3}

def beltData_of_row11 (I : R11F.R2.H5Output Pk Ho)
    (b : BSide Pk.toR3 H) (hb : I.b.Bmove = b.Bmove) : BeltData b where
  belt := I.belts.belt
  honest := I.belts.honest
  plus := I.belts.plus
  minus := by rw [← hb]; exact I.belts.minus

theorem repairedBelts_of_row11 (I : R11F.R2.H5Output Pk Ho)
    (b : BSide Pk.toR3 H) (x : XSide Pk.toR3 H b.Bmove)
    (hb : I.b.Bmove = b.Bmove) (hx : I.x.Xmove = x.Xmove) :
    FinalBeltsLeaf b x := by
  refine ⟨beltData_of_row11 I b hb, I.belt_embedding, I.belt_level, ?_⟩
  intro i k a
  have h := I.final_pairing i k a
  dsimp only [FinalPairing, R11F.R2.FinalPairing, beltData_of_row11] at *
  simpa only [hb, hx] using h

/-- The support equation itself is unchanged under a reindexing of the
same track targets. This comparison is external to the corrected route. -/
theorem support_agrees_with_BsupportR2
    (move : ℕ → Section10SkeletonR2.AmbientIsotopyR2 U)
    (hp : ∀ i j, (H.plus i j).track = (Ho.H.Bchosen i j).tube.box.target)
    (hm : ∀ i j, (H.minus i j).track = (Ho.Hm.chosen i j).tube.box.target) :
    Bsupport Pk.toR3 H move ↔ BsupportR2 Pk.toR3.d.base Ho.H Ho.Hm move := by
  unfold Bsupport BsupportR2
  simp_rw [hp, hm]
  rfl

end Poincare4D.H345.R2
