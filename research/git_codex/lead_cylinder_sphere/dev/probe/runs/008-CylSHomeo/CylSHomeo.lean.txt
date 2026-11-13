import CylSMaps

noncomputable section
namespace Poincare4D.Thm51Rows34

abbrev CylSRound := Metric.sphere (0 : CylSVec) 1

lemma CylS_round_norm (u : CylSRound) : ‖(u : CylSVec)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.property

lemma CylS_round_ne_zero (u : CylSRound) : (u : CylSVec) ≠ 0 := by
  intro h
  have := CylS_round_norm u
  rw [h, norm_zero] at this
  norm_num at this

/-- Radial normalization in the ordinary Euclidean norm. -/
def CylSf (p : CylinderSphere) : CylSRound :=
  ⟨‖CylSv p‖⁻¹ • CylSv p, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (CylSv_ne_zero p))])⟩

/-- Radial normalization in the cylindrical gauge, followed by uncentring. -/
def CylSg (u : CylSRound) : CylinderSphere :=
  CylSfrom ((CylSN (u : CylSVec))⁻¹ • (u : CylSVec)) (by
    rw [CylSN_smul _ (inv_nonneg.mpr (CylSN_nonneg _)),
      inv_mul_cancel₀ (ne_of_gt (CylSN_pos (CylS_round_ne_zero u)))])

lemma CylS_left_inv (p : CylinderSphere) : CylSg (CylSf p) = p := by
  apply CylSv_injective
  rw [CylSg, CylSv_from]
  change (CylSN (‖CylSv p‖⁻¹ • CylSv p))⁻¹ •
    (‖CylSv p‖⁻¹ • CylSv p) = CylSv p
  rw [CylSN_smul _ (inv_nonneg.mpr (norm_nonneg _)), CylSv_N,
    mul_one, inv_inv]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (CylSv_ne_zero p)) _

lemma CylS_right_inv (u : CylSRound) : CylSf (CylSg u) = u := by
  apply Subtype.ext
  change ‖CylSv (CylSg u)‖⁻¹ • CylSv (CylSg u) = (u : CylSVec)
  rw [CylSg, CylSv_from,
    norm_smul_of_nonneg (inv_nonneg.mpr (CylSN_nonneg _)), CylS_round_norm,
    mul_one, inv_inv]
  exact smul_inv_smul₀ (ne_of_gt (CylSN_pos (CylS_round_ne_zero u))) _

lemma CylS_continuous_f : Continuous CylSf := by
  apply Continuous.subtype_mk
  exact (CylS_continuous_v.norm.inv₀ (fun p =>
    norm_ne_zero_iff.mpr (CylSv_ne_zero p))).smul CylS_continuous_v

lemma CylS_isClosed : IsClosed cylinderSphere := by
  exact (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).union
    ((isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq continuous_snd continuous_const))

instance CylS_compactSpace : CompactSpace CylinderSphere :=
  isCompact_iff_compactSpace.mp CylS_isClosed.isCompact

/-- The boundary of the solid cylinder is the standard round two-sphere. -/
def cylinderSphereHomeomorph :
    CylinderSphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := CylSf
      invFun := CylSg
      left_inv := CylS_left_inv
      right_inv := CylS_right_inv }) CylS_continuous_f

/-- The chosen homeomorphism is precisely radial normalization after centring. -/
theorem cylinderSphereHomeomorph_apply (p : CylinderSphere) :
    (cylinderSphereHomeomorph p : EuclideanSpace ℝ (Fin 3)) =
      ‖CylSv p‖⁻¹ • CylSv p := rfl

end Poincare4D.Thm51Rows34
