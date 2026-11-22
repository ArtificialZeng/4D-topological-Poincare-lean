import H2FChosenReadoutsR31
import H2FCompareR2

noncomputable section
set_option autoImplicit false
open Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

variable (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F)

/-- The joint H345 leaf reads the exact R3.1 exports, including their
same canonical B and X. This is a consumer check for the open leaf. -/
theorem frame_joint_readout_R31 (hJ : JointExportTargetR2 (blueprintR31 F h)) :
    ∃ J : JointExportR4 (blueprintR31 F h),
      CompareTargetR2 J ∧ ∀ i,
        ((blueprintR31 F h).Bexport i).canonical = (chosenSlidesR31 F i).core.canonical ∧
        ((blueprintR31 F h).Xexport i).canonical = (chosenReorderingR31 F i).core.canonical := by
  obtain ⟨J,hN⟩ := hJ
  exact ⟨J,hN,fun i => ⟨chosen_Bexport_R31 F h i,chosen_Xexport_R31 F h i⟩⟩

end Poincare4D.H2F
