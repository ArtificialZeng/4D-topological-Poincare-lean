import Submission.P4D.Port436
import Submission.P4D.VerticalCoordinates
import Submission.P4D.VerticalDisplacement

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Poincare4D LashofHandleContract
open scoped ContinuousMap

namespace LashofVerticalCoordinates

/-- The free-coordinate isotopy on the SAME original Euclidean4 collar.
Both whole protected radial regions are fixed, so in particular the outer
attaching band and a neighborhood of the inner seam are fixed. The full
closed transverse disk of the inner cross-section escapes the given compact
obstacle. No isotopy, displacement or avoidance certificate is assumed. -/
theorem exists_collar_displacement (K : Set collar) (hK : IsCompact K) :
    ∃ q : (unitInterval × collar) ≃ₜ (unitInterval × collar),
      (∀ t x, (q (t,x)).1 = t) ∧
      (∀ t x, ((q (t,x)).2.val) 0 = x.val 0) ∧
      (∀ x, q (0,x) = (0,x)) ∧
      (∀ t x, |x.val 0| ≤ 11 / 16 ∨ 13 / 16 ≤ |x.val 0| → q (t,x) = (t,x)) ∧
      (∀ x, |x.val 0| = 3 / 4 → ‖transverse x.val‖ ≤ 5 / 4 → (q (1,x)).2 ∉ K) := by
  let χ : C(Axis,ℝ) := ⟨radialCutoff,continuous_radialCutoff⟩
  let L : Set Axis := {a | |a.val| = 3 / 4}
  let R : Set Axis := {a | |a.val| ≤ 11 / 16 ∨ 13 / 16 ≤ |a.val|}
  have hL : EqOn χ (fun _ => 1) L := fun a ha => radialCutoff_eq_one a ha
  have hR : EqOn χ (fun _ => 0) R := by
    intro a ha
    rcases ha with ha | ha
    · exact radialCutoff_eq_zero_inner a ha
    · exact radialCutoff_eq_zero_outer a ha
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by
    intro he
    have he0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) he
    norm_num [v, EuclideanSpace.single] at he0
  obtain ⟨d,_hd,hfixed,hescape⟩ :=
    LashofVerticalDisplacement.exists_transferred_vertical_displacement
      fiberChart χ L R hL hR innerDisk isCompact_innerDisk
      (collarCoordinates '' K) (hK.image collarCoordinates.continuous) v hv
  let A := LashofVerticalDisplacement.transferredFamily fiberChart χ d v
  let E := (Homeomorph.refl unitInterval).prodCongr collarCoordinates
  let q : (unitInterval × collar) ≃ₜ (unitInterval × collar) :=
    (E.trans A).trans E.symm
  have hcoordinates (t : unitInterval) (x : collar) :
      E (q (t,x)) = A (t,collarCoordinates x) := by
    exact E.apply_symm_apply _
  refine ⟨q,?_,?_,?_,?_,?_⟩
  · intro t x
    exact congrArg Prod.fst (hcoordinates t x)
  · intro t x
    have he := congrArg (fun z : unitInterval × (Axis × Fiber) => z.2.1.val)
      (hcoordinates t x)
    exact he
  · intro x
    apply E.injective
    rw [hcoordinates]
    exact LashofVerticalDisplacement.transferredFamily_zero fiberChart χ d v _ _
  · intro t x hx
    apply E.injective
    rw [hcoordinates]
    exact hfixed t (collarCoordinates x).1 hx (collarCoordinates x).2
  · intro x hx hy hk
    apply hescape (collarCoordinates x).1 hx (collarCoordinates x).2 hy
    have he := congrArg Prod.snd (hcoordinates 1 x)
    exact he ▸ Set.mem_image_of_mem collarCoordinates hk

end LashofVerticalCoordinates
