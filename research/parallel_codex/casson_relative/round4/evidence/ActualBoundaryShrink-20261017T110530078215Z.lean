import ActualSurgeryBoundary
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import DifferentialGeometry.Topology.Homeomorph.ExtensionByIdentity

/-! Immediate consumer: pulling a narrow outside phase-graph page back to
the SAME parent boundary so its strip contains the ENTIRE existing actual
finite tube's real diameter. No alternate filled quotient is used. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round4ActualBoundaryShrink
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

private def homothety (k : ℝ) (hk : 0 < k) : Plane ≃ₜ Plane where
  toFun w := k • w
  invFun w := (k⁻¹ : ℝ) • w
  left_inv w := by
    change (k⁻¹ : ℝ) • (k • w) = w
    rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  right_inv w := by
    change k • ((k⁻¹ : ℝ) • w) = w
    rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/- Immediate consumers: `squeeze_inner`, `squeeze_outer`. -/
private def squeeze {r d R : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hdr : d < r) (hrR : r < R) : Plane ≃ₜ Plane :=
  ((homothety (d / r) (div_pos hd hr)).trans
    (radialStretchHomeomorph d ((R-d)*r/(d*(R-r))) hd
      (div_pos (mul_pos (sub_pos.mpr (hdr.trans hrR)) hr)
        (mul_pos hd (sub_pos.mpr hrR))))).trans
    (radialStretchHomeomorph R ((R-r)/(R-d)) (hr.trans hrR)
      (div_pos (sub_pos.mpr hrR) (sub_pos.mpr (hdr.trans hrR))))

private theorem squeeze_inner {r d R : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hdr : d < r) (hrR : r < R) (w : Plane) (hw : ‖w‖ ≤ r) :
    squeeze hr hd hdr hrR w = (d/r) • w := by
  have hn : ‖(d/r) • w‖ ≤ d := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hd hr).le]
    exact (mul_le_mul_of_nonneg_left hw (div_pos hd hr).le).trans_eq
      (div_mul_cancel₀ d hr.ne')
  change radialStretch R ((R-r)/(R-d))
    (radialStretch d ((R-d)*r/(d*(R-r))) ((d/r) • w)) = _
  rw [radialStretch_of_norm_le hd hn,
    radialStretch_of_norm_le (hr.trans hrR) (hn.trans (hdr.trans hrR).le)]

private theorem squeeze_outer {r d R : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hdr : d < r) (hrR : r < R) (w : Plane) (hw : R ≤ ‖w‖) :
    squeeze hr hd hdr hrR w = w := by
  have hR : 0 < R := hr.trans hrR
  have hRd : 0 < R-d := sub_pos.mpr (hdr.trans hrR)
  have hRr : 0 < R-r := sub_pos.mpr hrR
  have hn : 0 < ‖w‖ := hR.trans_le hw
  have hk : 0 < d/r := div_pos hd hr
  have ha : d ≤ ‖(d/r) • w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk.le]
    have h := mul_le_mul_of_nonneg_left (hrR.le.trans hw) hk.le
    rwa [div_mul_cancel₀ d hr.ne'] at h
  have hn₁ : ‖radialStretch d ((R-d)*r/(d*(R-r))) ((d/r) • w)‖ =
      d + ((R-d)/(R-r)) * (‖w‖-r) := by
    rw [norm_radialStretch_of_le_norm hd (div_pos (mul_pos hRd hr)
      (mul_pos hd hRr)) ha, norm_smul, Real.norm_of_nonneg hk.le]
    field_simp
    <;> ring
  have hb : R ≤ ‖radialStretch d ((R-d)*r/(d*(R-r))) ((d/r) • w)‖ := by
    rw [hn₁]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hw r)
      (div_pos hRd hRr).le
    rw [div_mul_cancel₀ (R-d) hRr.ne'] at h
    linarith
  change radialStretch R ((R-r)/(R-d))
    (radialStretch d ((R-d)*r/(d*(R-r))) ((d/r) • w)) = w
  rw [radialStretch_of_le_norm hb, hn₁, radialStretch_of_le_norm ha,
    norm_smul, Real.norm_of_nonneg hk.le, smul_smul, smul_smul]
  have he : (R + (R-r)/(R-d) * (d+(R-d)/(R-r)*(‖w‖-r)-R)) /
      (d+(R-d)/(R-r)*(‖w‖-r)) *
      ((d+(R-d)*r/(d*(R-r))*((d/r)*‖w‖-d))/((d/r)*‖w‖)) * (d/r) = 1 := by
    have hnum : R + (R-r)/(R-d) * (d+(R-d)/(R-r)*(‖w‖-r)-R) = ‖w‖ := by
      field_simp
      <;> ring
    have hmid : d+(R-d)*r/(d*(R-r))*((d/r)*‖w‖-d) =
        d+(R-d)/(R-r)*(‖w‖-r) := by
      field_simp
      <;> ring
    have hA : 0 < d+(R-d)/(R-r)*(‖w‖-r) := by
      rw [← hn₁]
      exact hR.trans_le hb
    rw [hnum, hmid]
    generalize hq : d + (R-d)/(R-r)*(‖w‖-r) = A at *
    generalize hkq : d/r = k at *
    field_simp [hA.ne', hk.ne', hn.ne']
    <;> ring
  rw [he, one_smul]

private theorem squeeze_ball {r d R : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hdr : d < r) (hrR : r < R) :
    squeeze hr hd hdr hrR '' closedBall (0:Plane) R = closedBall 0 R := by
  have hf (w : Plane) : ‖w‖ ≤ R → ‖squeeze hr hd hdr hrR w‖ ≤ R := by
    intro hw
    by_contra h
    have ho := squeeze_outer hr hd hdr hrR (squeeze hr hd hdr hrR w) (le_of_not_ge h)
    have he := (squeeze hr hd hdr hrR).injective ho
    exact h (by rwa [he])
  apply Subset.antisymm
  · rintro x ⟨w, hw, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hf w (mem_closedBall_zero_iff.mp hw))
  · intro w hw
    refine ⟨(squeeze hr hd hdr hrR).symm w, ?_, Homeomorph.apply_symm_apply _ _⟩
    rw [mem_closedBall_zero_iff]
    by_contra h
    have he := squeeze_outer hr hd hdr hrR ((squeeze hr hd hdr hrR).symm w)
      (le_of_not_ge h)
    rw [Homeomorph.apply_symm_apply] at he
    exact h (he ▸ mem_closedBall_zero_iff.mp hw)

/- Immediate consumer: the actual ambient boundary homeomorphism below.
This uses the existing protected closed tube, strictly wider than the actual
finite tube, and its actual open interior. -/
theorem exists_boundary_shrink (negative : Bool) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hdr : d < r)
    (hrR : r < ExplicitProtectedTube.radius negative) :
    ∃ H : BoundarySpace negative ≃ₜ BoundarySpace negative,
      (∀ (θ : loopCircle) (w : closedBall (0:Plane) r),
        H (ExplicitPeriodicTube.diskMap negative
          (hrR.trans (ExplicitProtectedTube.radius_lt_width negative)) (θ,w)) =
        ExplicitPeriodicTube.diskMap negative
          ((hdr.trans hrR).trans (ExplicitProtectedTube.radius_lt_width negative))
          (θ, ⟨(d/r) • (w:Plane), by
            rw [mem_closedBall_zero_iff, norm_smul,
              Real.norm_of_nonneg (div_pos hd hr).le]
            exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
              (div_pos hd hr).le).trans_eq (div_mul_cancel₀ d hr.ne')⟩)) ∧
      (∀ x : BoundarySpace negative,
        (x:Space negative) ∈ range (GlobalPlumbingCollar.collar negative) → H x = x) := by
  let R := ExplicitProtectedTube.radius negative
  let e : closedBall (0:Plane) R ≃ₜ closedBall (0:Plane) R :=
    ((squeeze hr hd hdr hrR).image _).trans
      (Homeomorph.setCongr (squeeze_ball hr hd hdr hrR))
  let E := (Homeomorph.refl loopCircle).prodCongr e
  have hfix (p : ExplicitProtectedTube.SolidTorus negative)
      (hp : ExplicitProtectedTube.tube negative p ∈
        frontier (range (ExplicitProtectedTube.tube negative))) : E p = p := by
    have hn : ‖(p.2:Plane)‖ = R := by
      apply le_antisymm (mem_closedBall_zero_iff.mp p.2.property)
      by_contra h
      have hlt : ‖(p.2:Plane)‖ < R := lt_of_not_ge h
      have hm : ExplicitProtectedTube.tube negative p ∈
          range (ExplicitProtectedTube.interiorTube negative) :=
        ⟨(p.1, ⟨p.2, mem_ball_zero_iff.mpr hlt⟩), rfl⟩
      exact hp.2 (interior_maximal (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(q.1, ⟨q.2, ball_subset_closedBall q.2.property⟩), rfl⟩)
        (ExplicitProtectedTube.isOpenEmbedding_interiorTube negative).isOpen_range hm)
    change (p.1, e p.2) = p
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact squeeze_outer hr hd hdr hrR p.2 hn.ge
  obtain ⟨H,hH,hout⟩ := exists_homeomorph_extension_of_isClosedEmbedding
    (ExplicitProtectedTube.isClosedEmbedding_tube negative) E hfix
  refine ⟨H, ?_, ?_⟩
  · intro θ w
    have h := hH (θ, ⟨w, closedBall_subset_closedBall hrR.le w.property⟩)
    change H (ExplicitProtectedTube.tube negative _) = ExplicitProtectedTube.tube negative _ at h
    have he : (e ⟨w, closedBall_subset_closedBall hrR.le w.property⟩ : Plane) =
        (d/r) • (w:Plane) :=
      squeeze_inner hr hd hdr hrR w (mem_closedBall_zero_iff.mp w.property)
    change H (ExplicitProtectedTube.tube negative _) =
      ExplicitProtectedTube.tube negative (θ, e _) at h
    simpa only [ExplicitProtectedTube.tube_apply, ExplicitPeriodicTube.diskMap_apply, he] using h
  · intro x hx
    apply hout
    intro hi
    obtain ⟨p,hp⟩ := interior_subset hi
    exact ExplicitProtectedTube.tube_avoids_collar negative p
      (congrArg Subtype.val hp ▸ hx)

end Poincare4D.Round4ActualBoundaryShrink
