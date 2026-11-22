import I5XCollarCircleRead
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Metric Topology
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology

abbrev CollarSphere := sphere (0 : Disk 2) 1

private def complexToCollarSphere : Circle ≃ₜ CollarSphere :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (by
    intro z
    change z ∈ sphere (0 : ℂ) 1 ↔ Complex.orthonormalBasisOneI.repr z ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm,mem_sphere_zero_iff_norm,Complex.orthonormalBasisOneI.repr.norm_map])

def collarCircleToSphere : CollarCircle ≃ₜ CollarSphere :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).trans complexToCollarSphere

theorem collarCircleToSphere_turn (t : unitInterval) :
    (collarCircleToSphere (collarTurn t)).val = I5C.circlePoint t := by
  have h : AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (collarTurn t) =
      Circle.exp (2 * Real.pi * t.val) := by
    rw [AddCircle.homeomorphCircle_apply]
    change AddCircle.toCircle ((t : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.toCircle_apply_mk]
    simp
  change Complex.orthonormalBasisOneI.repr (AddCircle.homeomorphCircle _ (collarTurn t) : ℂ) = _
  rw [h]
  apply PiLp.ext
  intro i
  fin_cases i
  all_goals
    simp [I5C.circlePoint,Circle.exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

private def coneRadius (t : unitInterval) : ℝ := 1 - t.val

private theorem coneRadius_nonneg (t : unitInterval) : 0 ≤ coneRadius t :=
  sub_nonneg.mpr t.property.2

private def diskCone (p : unitInterval × CollarSphere) : DGP.DiskDomain (Disk 2) :=
  ⟨coneRadius p.1 • p.2.val, by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (coneRadius_nonneg p.1),
      mem_sphere_zero_iff_norm.mp p.2.property,mul_one]
    exact sub_le_self _ p.1.property.1⟩

private theorem diskCone_norm (t : unitInterval) (q : CollarSphere) :
    ‖(diskCone (t,q)).val‖ = coneRadius t := by
  change ‖coneRadius t • q.val‖ = coneRadius t
  rw [norm_smul,Real.norm_of_nonneg (coneRadius_nonneg t),
    mem_sphere_zero_iff_norm.mp q.property,mul_one]

private theorem diskCone_continuous : Continuous diskCone := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd)

private theorem diskCone_surjective : Surjective diskCone := by
  intro x
  by_cases hx : x.val = 0
  · refine ⟨(1,I5C.circleBase),Subtype.ext ?_⟩
    rw [hx]
    change (1 - 1 : ℝ) • I5C.circleBase.val = 0
    simp
  · have hn : 0 < ‖x.val‖ := norm_pos_iff.mpr hx
    have hx₁ : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    let t : unitInterval := ⟨1 - ‖x.val‖,sub_nonneg.mpr hx₁,sub_le_self _ hn.le⟩
    let q : CollarSphere := ⟨‖x.val‖⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne'])⟩
    refine ⟨(t,q),Subtype.ext ?_⟩
    change (1 - (1 - ‖x.val‖)) • (‖x.val‖⁻¹ • x.val) = x.val
    rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]

/-- The closed disk fills a free contraction of its boundary. The proof uses
the compact cone quotient, which includes continuity at its collapsed tip. -/
theorem fill_collar_sphere_of_homotopy {T : Type*} [TopologicalSpace T]
    {f : C(CollarSphere,T)} {p : T} (H : f.Homotopy (ContinuousMap.const CollarSphere p)) :
    ∃ F : C(DGP.DiskDomain (Disk 2),T), ∀ q : CollarSphere,
      F ⟨q.val,sphere_subset_closedBall q.property⟩ = f q := by
  classical
  have hEq (a b : unitInterval × CollarSphere) (h : diskCone a = diskCone b) : H a = H b := by
    obtain ⟨t,q⟩ := a
    obtain ⟨s,w⟩ := b
    have hv := congrArg Subtype.val h
    have hr := congrArg (fun x : DGP.DiskDomain (Disk 2) => ‖x.val‖) h
    rw [diskCone_norm,diskCone_norm] at hr
    have he : t = s := Subtype.ext (by unfold coneRadius at hr; linarith)
    subst s
    by_cases ht : t = 1
    · subst t
      rw [H.apply_one,H.apply_one]
      rfl
    · have hpos : 0 < coneRadius t := sub_pos.mpr
        (lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he)))
      have he : q = w := by
        apply Subtype.ext
        change coneRadius t • q.val = coneRadius t • w.val at hv
        have eq := congrArg (fun x : Disk 2 => (coneRadius t)⁻¹ • x) hv
        simpa only [smul_smul,inv_mul_cancel₀ hpos.ne',one_smul] using eq
      rw [he]
  choose s hs using diskCone_surjective
  let F : DGP.DiskDomain (Disk 2) → T := H ∘ s
  have hComp : F ∘ diskCone = H := funext fun a => hEq _ _ (hs (diskCone a))
  have hF : Continuous F :=
    (diskCone_continuous.isClosedMap.isQuotientMap diskCone_continuous diskCone_surjective).continuous_iff.mpr
      (hComp.symm ▸ H.continuous)
  refine ⟨⟨F,hF⟩,fun q => ?_⟩
  have hzero : diskCone (0,q) = ⟨q.val,sphere_subset_closedBall q.property⟩ := by
    apply Subtype.ext
    change (1 - 0 : ℝ) • q.val = q.val
    simp
  change F _ = _
  rw [← hzero]
  exact (congrFun hComp (0,q)).trans (H.apply_zero q)

end Poincare4D.H1.Handle.I5X
