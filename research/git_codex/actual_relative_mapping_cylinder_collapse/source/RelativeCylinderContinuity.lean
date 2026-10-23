import RelativeCylinderScalar
import FixedParameterSelectionCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.RelativeMappingCylinderCollapse
open Set Topology ContinuousMap unitInterval

universe u
variable {B : Type u} [TopologicalSpace B] {A : Set B}

theorem continuous_cylinderMotion (D : NDRData B A) : Continuous (cylinderMotion D) := by
  apply Continuous.prodMk
  · apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hd : D.distance p.2.1 = 0
    · apply CompactFixedParameterSelection.continuousAt_arbitrary_compact_selection
        D.motion (fun k => D.fixed k _ ((D.zero_iff _).mp hd))
        (continuous_fst.comp continuous_snd).continuousAt rfl
    · have hne : (D.distance p.2.1 : ℝ) ≠ 0 := fun h => hd (Subtype.ext h)
      have hq : ContinuousAt
          (fun q : I × (B × I) => motionTime q.1 q.2.2 (D.distance q.2.1)) p := by
        apply tendsto_subtype_rng.mpr
        exact ((((continuous_subtype_val.comp continuous_fst).continuousAt).mul
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt)).div
            ((continuous_subtype_val.comp (D.distance.continuous.comp
              (continuous_fst.comp continuous_snd))).continuousAt) hne).min continuousAt_const
      exact D.motion.continuous.continuousAt.comp
        (hq.prodMk (continuous_fst.comp continuous_snd).continuousAt)
  · exact continuous_cylinderHeight.comp
      (continuous_fst.prodMk
        ((continuous_snd.comp continuous_snd).prodMk
          (D.distance.continuous.comp (continuous_fst.comp continuous_snd))))

theorem relativeCylinderTarget_holds : relativeCylinderTarget.{u} := by
  intro B _ A D
  exact ⟨continuous_cylinderMotion D, cylinderMotion_start D,
    cylinderMotion_fixed D, cylinderMotion_finish D⟩

end Poincare4D.RelativeMappingCylinderCollapse
