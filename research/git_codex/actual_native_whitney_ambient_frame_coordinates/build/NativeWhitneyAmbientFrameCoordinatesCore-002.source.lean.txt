import NativeWhitneyAmbientFrameCoordinatesTarget
import ExteriorIsolation
import Mathlib.Topology.TietzeExtension

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyAmbientFrameCoordinates
open ActualNativeWhitneyTwistNormalFrame (prescribedDiskCoordinate)
open ActualNativeWhitneyTwistPrescribedTube (prescribedTubeParameter)
open ActualIntegerFramingObstruction (diskForward_continuous)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)

theorem nativeWhitneyAmbientFrameCoordinatesTarget_holds : nativeWhitneyAmbientFrameCoordinatesTarget := by
  intro X ι _ _ _ _ S g R E i j D C F
  let c := prescribedDiskCoordinate C.coordinates C.extension
  have hc : Continuous c :=
    ((diskForward_continuous C.coordinates).comp C.extension_continuous).snd
  have hne (z : complexLens) : c z ≠ 0 := by
    intro h
    have hM := F.change_mul z 1
    rw [show prescribedDiskCoordinate C.coordinates C.extension z = 0 from h, zero_mul,
      ← map_zero (F.complexChange z)] at hM
    exact one_ne_zero ((F.complexChange z).injective hM)
  let _ : TietzeExtension ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨a,ha⟩ := (⟨c,hc⟩ : C(complexLens,ℂ)).exists_restrict_eq compact_complexLens.isClosed
  have ha' (z : complexLens) : a z = c z := DFunLike.congr_fun ha z
  let O : Set ℂ := {z | a z ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun a.continuous continuous_const
  have hSO : complexLens ⊆ O := by
    intro z hz
    change a z ≠ 0
    rw [ha' ⟨z,hz⟩]
    exact hne ⟨z,hz⟩
  let H : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := fun p => (p.1,a p.1 * p.2)
      invFun := fun p => (p.1,p.2 / a p.1)
      source := O ×ˢ univ
      target := O ×ˢ univ
      map_source' := fun _ hp => ⟨hp.1,mem_univ _⟩
      map_target' := fun _ hp => ⟨hp.1,mem_univ _⟩
      left_inv' := by
        intro p hp
        exact Prod.ext rfl (mul_div_cancel_left₀ p.2 hp.1)
      right_inv' := by
        intro p hp
        change (p.1,a p.1 * (p.2 / a p.1)) = p
        rw [mul_comm (a p.1),div_mul_cancel₀ _ hp.1]
      open_source := hO.prod isOpen_univ
      open_target := hO.prod isOpen_univ
      continuousOn_toFun :=
        (continuous_fst.prodMk ((a.continuous.comp continuous_fst).mul continuous_snd)).continuousOn
      continuousOn_invFun :=
        continuous_fst.continuousOn.prodMk
          (continuous_snd.continuousOn.div (a.continuous.comp continuous_fst).continuousOn
            (fun _ hp => hp.1)) }
  refine ⟨a,ha',O,hO,hSO,(fun _ hz => hz),H,rfl,rfl,(fun _ => rfl),(fun _ => rfl),?_⟩
  intro p
  exact Prod.ext rfl ((congrArg (fun v : ℂ => v * p.2) (ha' p.1)).trans
    (F.change_mul p.1 p.2).symm)

end Poincare4D.ActualNativeWhitneyAmbientFrameCoordinates
#print axioms Poincare4D.ActualNativeWhitneyAmbientFrameCoordinates.nativeWhitneyAmbientFrameCoordinatesTarget_holds
