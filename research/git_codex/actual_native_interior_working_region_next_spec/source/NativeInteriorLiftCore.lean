import NativeInteriorWorkingCore
import NativeInteriorLiftTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion

theorem nativeInteriorLiftTarget_holds : nativeInteriorLiftTarget := by
  intro X _ _ _ E H Z _ _ _ _ _ I f hf hinterior
  let D := DifferentialGeometry.Manifold.interiorAtlasDiffeomorph JFour ∞
    (M := nativeInteriorOpen X)
  have hold : ContMDiff I JFour ∞ (nativeInteriorLift f hinterior) :=
    (ContMDiff.subtypeVal_comp_iff (nativeInteriorOpen X) _).mp hf
  letI := nativeInteriorAtlas X
  let fI := nativeInteriorLift f hinterior
  have hs : ContMDiff I IFour ∞ fI := D.contMDiff.comp hold
  have hi := native_interior_inclusion_localDiffeomorph X
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro z
    have hchain := mfderiv_comp z ((hi (fI z)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    change mfderiv I JFour f z =
      (mfderiv IFour JFour (Subtype.val : nativeInteriorOpen X → X) (fI z)).comp
        (mfderiv I IFour fI z) at hchain
    have hinj : Injective (mfderiv IFour JFour
        (Subtype.val : nativeInteriorOpen X → X) (fI z)) :=
      ((hi (fI z)).isInvertible_mfderiv (by simp)).injective
    rw [hchain]
    constructor
    · exact hinj.comp
    · intro h a b hab
      apply h
      exact congrArg (mfderiv IFour JFour (Subtype.val : nativeInteriorOpen X → X) (fI z)) hab
  · intro z
    exact (IsDiffImmersionAt.comp_isLocalDiffeomorphAt_right_iff
      hs.continuous.continuousAt (hi (fI z)) (by simp))
  · intro hp
    exact isProperMap_of_comp_of_inj hs.continuous continuous_subtype_val hp Subtype.val_injective

#print axioms nativeInteriorLiftTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
