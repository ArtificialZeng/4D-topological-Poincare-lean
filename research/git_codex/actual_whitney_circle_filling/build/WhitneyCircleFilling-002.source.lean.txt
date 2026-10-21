import WhitneyCircleGeometry
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import PoincareLib.Topology.Homotopy.Sphere.SphereDiskExtension
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric ContinuousMap
open scoped unitInterval

namespace Poincare4D.ActualWhitneyCircle
universe u
open DifferentialGeometry.Topology

/-- Actual circle maps are nullhomotopic in the given simply connected piece;
the proof does not replace that piece by its ambient W. -/
theorem circle_nullhomotopic {V : Type u} [TopologicalSpace V]
    [SimplyConnectedSpace V] (f : C(Circle,V)) : f.Nullhomotopic := by
  let e : loopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let g : C(loopCircle,V) := f.comp (e : C(loopCircle,Circle))
  let b : basedCircleLoop (g 0) := ⟨g,rfl⟩
  let p := circleToPath b
  have he : pathToCircle p = g :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (g 0)).apply_symm_apply b)
  have hn : (pathToCircle p).Nullhomotopic :=
    (pathToCircle_nullhomotopic_iff p).mpr
      ((simply_connected_iff_loops_nullhomotopic.mp inferInstance).2 _ p)
  rw [he] at hn
  have hn' := hn.comp_left (e.symm : C(Circle,loopCircle))
  have hback : g.comp (e.symm : C(Circle,loopCircle)) = f := by
    ext z
    exact congrArg f (e.apply_symm_apply z)
  exact hback ▸ hn'

/-- Exact circle-boundary filling; its interior is allowed to be singular. -/
theorem circleMap_exists_disk {V : Type u} [TopologicalSpace V]
    [SimplyConnectedSpace V] (A : CleanArcPair V) :
    ∃ D : C(ClosedDisk,V),
      ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ = circleMap A z :=
  Poincare.Topology.exists_disk_extension_of_nullhomotopic
    (circleMap A) (circle_nullhomotopic (circleMap A))

theorem whitneyCircleFillingTarget_holds : whitneyCircleFillingTarget.{u} := by
  intro V _ _ _ A
  exact ⟨circleMap A,circleMap_isClosedEmbedding A,(fun _ => rfl),
    circleMap_range A,circleMap_exists_disk A⟩

/-- For a specified normalized section in a specified oriented normal
trivialization, extension is equivalent to vanishing of its homotopy class.
This does not infer vanishing from simple connectivity of the ambient. -/
theorem boundaryFrameExtensionTarget_holds : boundaryFrameExtensionTarget := by
  intro γ
  constructor
  · rintro ⟨F,hF⟩
    let _ : ContractibleSpace ClosedDisk :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,by simp⟩
    let j : C(Circle,ClosedDisk) :=
      ⟨fun z => ⟨z.val,sphere_subset_closedBall z.property⟩,
        continuous_subtype_val.subtype_mk _⟩
    have hnull : F.Nullhomotopic := (id_nullhomotopic ClosedDisk).comp_right F
    have hcomp : F.comp j = γ := ContinuousMap.ext hF
    exact hcomp ▸ hnull.comp_left j
  · exact Poincare.Topology.exists_disk_extension_of_nullhomotopic γ

/-- Both frozen raw targets, with every geometric residual still explicit. -/
theorem whitneyCircleCoreTarget_holds : whitneyCircleCoreTarget.{u} :=
  ⟨whitneyCircleFillingTarget_holds,boundaryFrameExtensionTarget_holds⟩

/-- The obstruction is not vacuous: the once-turning normalized section
does not extend, even though the disk on which a normal bundle is trivialized
is contractible. -/
theorem identity_boundary_frame_does_not_extend :
    ¬BoundaryFrameExtends (ContinuousMap.id Circle) := by
  intro hext
  have hn := (boundaryFrameExtensionTarget_holds (ContinuousMap.id Circle)).mp hext
  let _ : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic Circle).mpr hn
  let e := fundamentalGroupCircleEquivInt
  have he := congrArg e
    (Subsingleton.elim (e.symm 1) (e.symm (Multiplicative.ofAdd (1 : ℤ))))
  simp only [MulEquiv.apply_symm_apply] at he
  have h := congrArg Multiplicative.toAdd he
  norm_num at h

end Poincare4D.ActualWhitneyCircle
