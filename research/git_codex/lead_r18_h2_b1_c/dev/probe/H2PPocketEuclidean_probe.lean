import H2PChamberPi1R2

/-! Unit boundary half-5-ball pocket model (`Half5`, `Half5Open`, `Hemi4`, `EqSphere3`)
and rational strong deformation retraction of `Half5` onto `Hemi4`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N

def Half5 : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ 1 ∧ 0 ≤ q.2}
def Half5Open : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 ∧ 0 ≤ q.2}
def Hemi4 : Set (Euclidean4 × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 ∧ 0 ≤ q.2}
def EqSphere3 : Set Euclidean4 := {y | ‖y‖ = 1}

theorem hemi4_sub_half5 : Hemi4 ⊆ Half5 := fun _ h => ⟨h.1.le, h.2⟩
theorem half5Open_sub_half5 : Half5Open ⊆ Half5 := fun _ h => ⟨h.1.le, h.2⟩

theorem convex_half5 : Convex ℝ Half5 := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨?_, add_nonneg (mul_nonneg ha hq₁.2) (mul_nonneg hb hq₂.2)⟩
  change ‖a • q₁.1 + b • q₂.1‖ ^ 2 + (a * q₁.2 + b * q₂.2) ^ 2 ≤ 1
  have htri : ‖a • q₁.1 + b • q₂.1‖ ≤ a * ‖q₁.1‖ + b * ‖q₂.1‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖a • q₁.1 + b • q₂.1‖ ^ 2 ≤ (a * ‖q₁.1‖ + b * ‖q₂.1‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
  have hid : (a * ‖q₁.1‖ + b * ‖q₂.1‖) ^ 2 + (a * q₁.2 + b * q₂.2) ^ 2 =
      a * (a + b) * (‖q₁.1‖ ^ 2 + q₁.2 ^ 2) + b * (a + b) * (‖q₂.1‖ ^ 2 + q₂.2 ^ 2) -
        a * b * ((‖q₁.1‖ - ‖q₂.1‖) ^ 2 + (q₁.2 - q₂.2) ^ 2) := by ring
  rw [hab, mul_one, mul_one] at hid
  nlinarith [hq₁.1, hq₂.1, sq_nonneg (‖q₁.1‖ - ‖q₂.1‖), sq_nonneg (q₁.2 - q₂.2), mul_nonneg ha hb]

theorem half5_contractible : ContractibleSpace Half5 :=
  convex_half5.contractibleSpace ⟨(0, 0), by simp [Half5]⟩

private theorem hemi4_to_ball4 (q : Hemi4) : q.val.1 ∈ Metric.closedBall (0 : Euclidean4) 1 :=
  mem_closedBall_zero_iff.2
    ((sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [q.property.1, sq_nonneg q.val.2]))

private theorem ball4_to_hemi4 (u : Ball4) : (u.val, Real.sqrt (1 - ‖u.val‖ ^ 2)) ∈ Hemi4 := by
  have hle : ‖u.val‖ ^ 2 ≤ 1 ^ 2 :=
    (sq_le_sq₀ (norm_nonneg u.val) zero_le_one).2 (mem_closedBall_zero_iff.1 u.property)
  refine ⟨?_, Real.sqrt_nonneg _⟩
  change ‖u.val‖ ^ 2 + (Real.sqrt (1 - ‖u.val‖ ^ 2)) ^ 2 = 1
  rw [Real.sq_sqrt (by linarith)]; ring

def hemi4Homeo : Hemi4 ≃ₜ Ball4 where
  toFun q := ⟨q.val.1, hemi4_to_ball4 q⟩
  invFun u := ⟨(u.val, Real.sqrt (1 - ‖u.val‖ ^ 2)), ball4_to_hemi4 u⟩
  left_inv q := Subtype.ext (Prod.ext rfl (by
    dsimp; rw [show 1 - ‖q.val.1‖ ^ 2 = q.val.2 ^ 2 by linarith [q.property.1], Real.sqrt_sq q.property.2]))
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk hemi4_to_ball4
  continuous_invFun := (continuous_subtype_val.prodMk
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))).subtype_mk ball4_to_hemi4

theorem hemi4_contractible : ContractibleSpace Hemi4 := by
  let : ContractibleSpace Ball4 :=
    (convex_closedBall (0 : Euclidean4) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact hemi4Homeo.contractibleSpace

private theorem joined_sphere_of_ne_neg {u v : EqSphere3} (hne : u.val ≠ -v.val) : Joined u v := by
  let w : unitInterval → Euclidean4 := fun s => (1 - (s : ℝ)) • u.val + (s : ℝ) • v.val
  have hw_cont : Continuous w :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hw_nz : ∀ s : unitInterval, w s ≠ 0 := fun s h0 => by
    have heq : (1 - (s : ℝ)) • u.val = -((s : ℝ) • v.val) := eq_neg_of_add_eq_zero_left h0
    have hn := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.property.2),
      Real.norm_of_nonneg s.property.1, show ‖u.val‖ = 1 from u.property,
      show ‖v.val‖ = 1 from v.property, mul_one, mul_one] at hn
    have hs : (s : ℝ) = 1 / 2 := by linarith
    have hsum : u.val + v.val = 0 := by
      have h1 : (1 / 2 : ℝ) • (u.val + v.val) = 0 := by
        rw [smul_add]; dsimp only [w] at h0; rw [hs] at h0; norm_num at h0; exact h0
      exact (smul_eq_zero.1 h1).resolve_left (by norm_num)
    exact hne (eq_neg_of_add_eq_zero_left hsum)
  have hw_mem (s : unitInterval) : ‖w s‖⁻¹ • w s ∈ EqSphere3 := by
    change ‖‖w s‖⁻¹ • w s‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw_nz s))]
  exact ⟨{
    toFun := fun s => ⟨‖w s‖⁻¹ • w s, hw_mem s⟩
    continuous_toFun := ((hw_cont.norm.inv₀ fun s => norm_ne_zero_iff.2 (hw_nz s)).smul hw_cont).subtype_mk hw_mem
    source' := Subtype.ext (by dsimp [w]; simp [show ‖u.val‖ = 1 from u.property])
    target' := Subtype.ext (by dsimp [w]; simp [show ‖v.val‖ = 1 from v.property]) }⟩

theorem eqSphere3_pathConnected : PathConnectedSpace EqSphere3 := by
  let e₀ : EqSphere3 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    change ‖(EuclideanSpace.single 0 (1 : ℝ) : Euclidean4)‖ = 1
    simp [EuclideanSpace.single, PiLp.norm_single]⟩
  let e₁ : EqSphere3 := ⟨EuclideanSpace.single 1 (1 : ℝ), by
    change ‖(EuclideanSpace.single 1 (1 : ℝ) : Euclidean4)‖ = 1
    simp [EuclideanSpace.single, PiLp.norm_single]⟩
  have h01 : e₁.val ≠ -e₀.val := fun h => by
    have h1 := congrArg (fun v : Euclidean4 => v 1) h; simp [e₀, e₁] at h1
  have to_e0 (u : EqSphere3) : Joined u e₀ := by
    by_cases h : u.val = -e₀.val
    · have hu1 : u.val ≠ -e₁.val := fun h' => by
        have h1 := congrArg (fun v : Euclidean4 => v 1) (h.symm.trans h'); simp [e₀, e₁] at h1
      exact (joined_sphere_of_ne_neg hu1).trans (joined_sphere_of_ne_neg h01)
    · exact joined_sphere_of_ne_neg h
  exact ⟨⟨e₀⟩, fun x y => (to_e0 x).trans (to_e0 y).symm⟩

private def half5Tau (q : Euclidean4 × ℝ) : ℝ :=
  2 * (q.2 + 1) / (‖q.1‖ ^ 2 + (q.2 + 1) ^ 2)

private def half5RetRaw (q : Euclidean4 × ℝ) : Euclidean4 × ℝ :=
  (half5Tau q • q.1, half5Tau q * (q.2 + 1) - 1)

private theorem half5Ret_mem (q : Half5) : half5RetRaw q.val ∈ Hemi4 := by
  have hD : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, q.property.2]
  have htau_ge : 1 ≤ half5Tau q.val := (one_le_div hD).2 (by nlinarith [q.property.1])
  have htau_nn : 0 ≤ half5Tau q.val := by linarith
  refine ⟨?_, by change 0 ≤ half5Tau q.val * (q.val.2 + 1) - 1; nlinarith [htau_ge, q.property.2]⟩
  change ‖half5Tau q.val • q.val.1‖ ^ 2 + (half5Tau q.val * (q.val.2 + 1) - 1) ^ 2 = 1
  rw [norm_smul, Real.norm_of_nonneg htau_nn]
  have hmul : half5Tau q.val * (‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2) = 2 * (q.val.2 + 1) :=
    div_mul_cancel₀ _ hD.ne'
  calc (half5Tau q.val * ‖q.val.1‖) ^ 2 + (half5Tau q.val * (q.val.2 + 1) - 1) ^ 2
      = half5Tau q.val * (half5Tau q.val * (‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2) - 2 * (q.val.2 + 1)) + 1 := by ring
    _ = 1 := by rw [hmul, sub_self, mul_zero, zero_add]

def half5Ret : C(Half5, Hemi4) where
  toFun q := ⟨half5RetRaw q.val, half5Ret_mem q⟩
  continuous_toFun := by
    have hq1 : Continuous (fun q : Half5 => q.val.1) := continuous_fst.comp continuous_subtype_val
    have hq2 : Continuous (fun q : Half5 => q.val.2) := continuous_snd.comp continuous_subtype_val
    have hD_ne (q : Half5) : ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 ≠ 0 := by
      have hpos : 0 < ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q.val.1‖, q.property.2]
      exact hpos.ne'
    have htau : Continuous (fun q : Half5 => half5Tau q.val) :=
      (continuous_const.mul (hq2.add continuous_const)).div
        (((hq1.norm.pow 2).add ((hq2.add continuous_const).pow 2))) hD_ne
    exact ((htau.smul hq1).prodMk ((htau.mul (hq2.add continuous_const)).sub continuous_const)).subtype_mk half5Ret_mem

theorem half5Ret_fixes {q : Half5} (hq : q.val ∈ Hemi4) : (half5Ret q).val = q.val := by
  have htau1 : half5Tau q.val = 1 := by
    unfold half5Tau; rw [show ‖q.val.1‖ ^ 2 + (q.val.2 + 1) ^ 2 = 2 * (q.val.2 + 1) by linarith [hq.1]]
    exact div_self (by linarith [hq.2])
  exact Prod.ext (by change half5Tau q.val • q.val.1 = q.val.1; rw [htau1, one_smul])
    (by change half5Tau q.val * (q.val.2 + 1) - 1 = q.val.2; rw [htau1]; ring)

private theorem half5Deform_mem (p : unitInterval × Half5) :
    (1 - (p.1 : ℝ)) • (half5Ret p.2).val + (p.1 : ℝ) • p.2.val ∈ Half5 :=
  convex_half5 (hemi4_sub_half5 (half5Ret p.2).property) p.2.property
    (sub_nonneg.2 p.1.property.2) p.1.property.1 (sub_add_cancel 1 (p.1 : ℝ))

def half5Deform : C(unitInterval × Half5, Half5) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (half5Ret p.2).val + (p.1 : ℝ) • p.2.val, half5Deform_mem p⟩
  continuous_toFun := by
    have hs : Continuous (fun p : unitInterval × Half5 => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub hs).smul (continuous_subtype_val.comp (half5Ret.continuous.comp continuous_snd))).add
      (hs.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk half5Deform_mem

theorem half5Deform_zero (q : Half5) : (half5Deform (0, q)).val = (half5Ret q).val := by
  change (1 - (0 : ℝ)) • (half5Ret q).val + (0 : ℝ) • q.val = (half5Ret q).val; simp

theorem half5Deform_one (q : Half5) : half5Deform (1, q) = q :=
  Subtype.ext (by change (1 - (1 : ℝ)) • (half5Ret q).val + (1 : ℝ) • q.val = q.val; simp)

theorem half5Deform_fixes (s : unitInterval) {q : Half5} (hq : q.val ∈ Hemi4) :
    half5Deform (s, q) = q :=
  Subtype.ext (by
    change (1 - (s : ℝ)) • (half5Ret q).val + (s : ℝ) • q.val = q.val
    rw [half5Ret_fixes hq, ← add_smul, sub_add_cancel, one_smul])

end Poincare4D.H2N
