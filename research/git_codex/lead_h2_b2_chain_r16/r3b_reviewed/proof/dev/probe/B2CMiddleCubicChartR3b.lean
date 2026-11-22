import B2CBirthMiddleGraphsR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.B2S

abbrev B2CSectionPlaneR3b := Fin 2 → ℝ

private def scalarDilation (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x => c*x
      invFun := fun x => c⁻¹*x
      left_inv := by intro x; simp [hc]
      right_inv := by intro x; simp [hc]
      map_add' := mul_add c
      map_smul' := by intros; simp [mul_left_comm] }
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem middleCubic_hasFDerivAtR3b (r t : ℝ) :
    HasDerivAt (middleCubicR3b r) (3*t^2-3*r^2) t := by
  have h := ((hasDerivAt_id t).pow 3).sub ((hasDerivAt_id t).const_mul (3*r^2))
  change HasDerivAt ((id : ℝ → ℝ)^3 - (fun y => 3*r^2*id y)) _ t
  simpa using h

theorem middleCubic_smoothR3b (r : ℝ) : ContDiff ℝ ∞ (middleCubicR3b r) :=
  (contDiff_id.pow 3).sub (contDiff_const.mul contDiff_id)

/-- Smooth inverse for the actual cubic on an open interval with no
turning point. The local homeomorphism is retained for composition. -/
theorem exists_middle_cubic_chartR3b {r : ℝ} (hr : 0 < r) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (e : ℝ → ℝ) = middleCubicR3b r ∧ e.source ⊆ Ioo (-r) r ∧
      0 ∈ e.target ∧ e.symm 0 = 0 ∧ ContDiffOn ℝ ∞ (e.symm : ℝ → ℝ) e.target := by
  have hD (t : ℝ) (ht : t ∈ Ioo (-r) r) : 3*t^2-3*r^2 ≠ 0 :=
    (show 3*t^2-3*r^2 < 0 by linarith [sq_lt_sq' ht.1 ht.2]).ne
  have hF (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasFDerivAt (middleCubicR3b r) (scalarDilation _ (hD t ht)).toContinuousLinearMap t := by
    convert (middleCubic_hasFDerivAtR3b r t).hasFDerivAt using 1
    apply ContinuousLinearMap.ext_ring
    simp [scalarDilation]
  have hz : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  let ψ := (middleCubic_smoothR3b r).contDiffAt.toOpenPartialHomeomorph _
    (hF 0 hz) (by simp)
  let e := ψ.restrOpen (Ioo (-r) r) isOpen_Ioo
  have h0s : (0:ℝ) ∈ e.source := ⟨(middleCubic_smoothR3b r).contDiffAt.mem_toOpenPartialHomeomorph_source
    (hF 0 hz) (by simp),hz⟩
  have hzero : e 0 = 0 := by change middleCubicR3b r 0 = 0; simp [middleCubicR3b]
  have h0t : 0 ∈ e.target := hzero ▸ e.map_source h0s
  have hleft : e.symm 0 = 0 := by
    have hh := e.left_inv h0s
    rwa [hzero] at hh
  refine ⟨e,rfl,inter_subset_right,h0t,hleft,?_⟩
  intro x hx
  have hy : e.symm x ∈ Ioo (-r) r := (e.map_target hx).2
  exact (e.contDiffAt_symm hx (hF _ hy) (middleCubic_smoothR3b r).contDiffAt).contDiffWithinAt

def sectionSquaresR3b (z : B2CSectionPlaneR3b) : ℝ := z 0^2 + z 1^2

theorem sectionSquares_smoothR3b : ContDiff ℝ ∞ sectionSquaresR3b :=
  ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).pow 2).add
    ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2)

theorem sectionSquares_deriv_zeroR3b : HasFDerivAt sectionSquaresR3b (0 : B2CSectionPlaneR3b →L[ℝ] ℝ) 0 := by
  have h0 := ((ContinuousLinearMap.proj (R := ℝ) (0:Fin 2) : B2CSectionPlaneR3b →L[ℝ] ℝ).hasFDerivAt
    (x := (0:B2CSectionPlaneR3b))).pow 2
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (1:Fin 2) : B2CSectionPlaneR3b →L[ℝ] ℝ).hasFDerivAt
    (x := (0:B2CSectionPlaneR3b))).pow 2
  have he := h0.add h1
  change HasFDerivAt sectionSquaresR3b _ (0 : B2CSectionPlaneR3b) at he
  convert he using 1
  simp

/-- A globally smooth compression into a small neighbourhood, with
positive scalar derivative at the origin. -/
def sectionCompressionR3b (ρ : ℝ) (z : B2CSectionPlaneR3b) : B2CSectionPlaneR3b :=
  (ρ / (1 + sectionSquaresR3b z)) • z

theorem sectionCompression_smoothR3b (ρ : ℝ) :
    ContDiff ℝ ∞ (sectionCompressionR3b ρ) := by
  exact (contDiff_const.div (contDiff_const.add sectionSquares_smoothR3b)
    (fun z => by unfold sectionSquaresR3b; positivity)).smul contDiff_id

theorem sectionCompression_zeroR3b (ρ : ℝ) : sectionCompressionR3b ρ 0 = 0 := by
  simp [sectionCompressionR3b]

theorem sectionCompression_derivR3b (ρ : ℝ) :
    HasFDerivAt (sectionCompressionR3b ρ)
      (ρ • ContinuousLinearMap.id ℝ B2CSectionPlaneR3b) 0 := by
  let f := fun z : B2CSectionPlaneR3b => ρ / (1 + sectionSquaresR3b z)
  have h : ContDiff ℝ ∞ f := contDiff_const.div (contDiff_const.add sectionSquares_smoothR3b)
    (fun z => by unfold sectionSquaresR3b; positivity)
  have hd := (h.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) 0).hasFDerivAt.smul
    (hasFDerivAt_id (0:B2CSectionPlaneR3b))
  change HasFDerivAt (sectionCompressionR3b ρ) _ 0 at hd
  simpa [f,sectionSquaresR3b] using hd

theorem sectionCompression_norm_leR3b {ρ : ℝ} (hρ : 0 ≤ ρ) (z : B2CSectionPlaneR3b) :
    ‖sectionCompressionR3b ρ z‖ ≤ ρ := by
  apply (pi_norm_le_iff_of_nonneg hρ).mpr
  intro i
  let q := 1 + sectionSquaresR3b z
  have hq : 0 < q := by unfold q sectionSquaresR3b; positivity
  have hzq : |z i| ≤ q := by
    have hsq : (z i)^2 ≤ sectionSquaresR3b z := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg (z 1))
      · exact le_add_of_nonneg_left (sq_nonneg (z 0))
    have h : |z i| ≤ 1 + (z i)^2 := by
      have hh := sq_nonneg (|z i| - (1/2:ℝ))
      rw [sub_sq,sq_abs] at hh
      linarith
    exact h.trans (add_le_add_right hsq 1)
  change |(ρ/q)*z i| ≤ ρ
  rw [abs_mul,abs_of_nonneg (div_nonneg hρ hq.le)]
  calc
    _ ≤ (ρ/q)*q := mul_le_mul_of_nonneg_left hzq (div_nonneg hρ hq.le)
    _ = ρ := div_mul_cancel₀ _ hq.ne'

end Poincare4D.B2S
