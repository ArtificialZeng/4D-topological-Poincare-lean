import B2CBirthNormalR3b

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

def birthUniformScaleR3b (d : ℝ) (hd : d ≠ 0) : E5 ≃L[ℝ] E5 :=
  { toLinearEquiv :=
      { toFun := fun x => d • x
        invFun := fun x => d⁻¹ • x
        left_inv := by intro x; simp [smul_smul,hd]
        right_inv := by intro x; simp [smul_smul,hd]
        map_add' := smul_add d
        map_smul' := by intros; simp [smul_smul,mul_comm] }
    continuous_toFun := continuous_id.const_smul d
    continuous_invFun := continuous_id.const_smul d⁻¹ }

theorem birthFactor_posR3b {r t : ℝ} {upper : Bool}
    (hr : 0 < r) (ht : |t - birthCenterR3b r upper| < r) :
    0 < birthFactorR3b r upper t := by
  have ht' := abs_lt.mp ht
  cases upper <;>
    simp [birthFactorR3b,birthSignR3b,birthCenterR3b] at ht' ⊢ <;> linarith

theorem birthAxialSlope_posR3b {r t : ℝ} {upper : Bool}
    (hr : 0 < r) (ht : |t - birthCenterR3b r upper| < r) :
    0 < birthAxialSlopeR3b r upper t := by
  have hb := birthFactor_posR3b hr ht
  have hp := Real.sqrt_pos.2 hb
  have hsq := Real.sq_sqrt hb.le
  apply pos_of_mul_pos_left (b := 2 * √(birthFactorR3b r upper t)) _ (by positivity)
  unfold birthAxialSlopeR3b
  have he : (√(birthFactorR3b r upper t) +
        (t - birthCenterR3b r upper) * (birthSignR3b upper /
          (2 * √(birthFactorR3b r upper t)))) *
        (2 * √(birthFactorR3b r upper t)) =
      2 * birthFactorR3b r upper t + (t - birthCenterR3b r upper) * birthSignR3b upper := by
    field_simp [hp.ne']
    nlinarith [congrArg (fun x : ℝ => √(birthFactorR3b r upper t) * x) hsq]
  rw [he]
  have ht' := abs_lt.mp ht
  cases upper <;>
    simp [birthFactorR3b,birthSignR3b,birthCenterR3b] at ht' ⊢ <;> linarith

def birthNormalDifferentialR3b (r : ℝ) (upper : Bool) (x : E5)
    (hd : birthAxialSlopeR3b r upper (x 0) ≠ 0) : E5 ≃L[ℝ] E5 :=
  (birthScaleR3b _ hd).trans ((birthPermuteR3b upper).trans
    (birthUniformScaleR3b (√2) (Real.sqrt_ne_zero'.mpr (by norm_num))))

theorem birthNormalCoord_derivR3b {r : ℝ} {upper : Bool} {x : E5}
    (h : 0 < birthFactorR3b r upper (x 0))
    (hd : birthAxialSlopeR3b r upper (x 0) ≠ 0) :
    HasFDerivAt (birthNormalCoordR3b r upper)
      (birthNormalDifferentialR3b r upper x hd).toContinuousLinearMap x := by
  have hraw := birthRawNorm_derivR3b h hd
  let A := (birthPermuteR3b upper).trans
    (birthUniformScaleR3b (√2) (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have he : A.toContinuousLinearMap ∘L (birthScaleR3b _ hd).toContinuousLinearMap =
      (birthNormalDifferentialR3b r upper x hd).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hf : A.toContinuousLinearMap ∘ birthRawNormR3b r upper = birthNormalCoordR3b r upper := rfl
  simpa only [he,hf] using A.toContinuousLinearMap.hasFDerivAt.comp x hraw

theorem birthNormalCoord_smoothR3b {r : ℝ} {upper : Bool} {x : E5}
    (h : 0 < birthFactorR3b r upper (x 0)) :
    ContDiffAt ℝ ∞ (birthNormalCoordR3b r upper) x := by
  let A := (birthPermuteR3b upper).trans
    (birthUniformScaleR3b (√2) (Real.sqrt_ne_zero'.mpr (by norm_num)))
  change ContDiffAt ℝ ∞ (A ∘ birthRawNormR3b r upper) x
  exact A.contDiff.contDiffAt.comp x (birthRawNorm_smoothR3b h)

/-- The cubic Morse chart preserves all transverse coordinates up to scaling
and the explicit sign-order permutation. Its target is the coordinate room. -/
theorem exists_birth_normal_coordinate_chartR3b {r : ℝ} (hr : 0 < r) (upper : Bool)
    (O : Set E5) (hO : IsOpen O) (hc : axis (birthCenterR3b r upper) ∈ O) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,E5) 𝓘(ℝ,E5) E5 E5 ∞,
      axis (birthCenterR3b r upper) ∈ e.source ∧
      e.source ⊆ O ∧
      (e : E5 → E5) = birthNormalCoordR3b r upper ∧
      ∀ x ∈ e.source, |x 0 - birthCenterR3b r upper| < r := by
  let c := axis (birthCenterR3b r upper)
  have hcax : c 0 = birthCenterR3b r upper := by simp [c,axis]
  have hc' : |c 0 - birthCenterR3b r upper| < r := by simpa [hcax] using hr
  let P := {x : E5 | |x 0 - birthCenterR3b r upper| < r}
  have hP : IsOpen P := isOpen_lt (((continuous_apply 0).sub continuous_const).abs)
    continuous_const
  let f := birthNormalCoordR3b r upper
  have hs := birthNormalCoord_smoothR3b (birthFactor_posR3b hr hc')
  have hd := birthNormalCoord_derivR3b (birthFactor_posR3b hr hc')
    (birthAxialSlope_posR3b hr hc').ne'
  let ψ := hs.toOpenPartialHomeomorph f hd (by simp)
  have hm : c ∈ ψ.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  let θ := ψ.restrOpen (O ∩ P) (hO.inter hP)
  have hθ (x : E5) (hx : x ∈ θ.source) : x ∈ P := hx.2.2
  have hfor : ContDiffOn ℝ ∞ (θ : E5 → E5) θ.source := by
    intro x hx
    exact (birthNormalCoord_smoothR3b (birthFactor_posR3b hr (hθ x hx))).contDiffWithinAt
  have hinv : ContDiffOn ℝ ∞ (θ.symm : E5 → E5) θ.target := by
    intro y hy
    have hpre := hθ _ (θ.map_target hy)
    have hder := birthNormalCoord_derivR3b (birthFactor_posR3b hr hpre)
      (birthAxialSlope_posR3b hr hpre).ne'
    have hsm := birthNormalCoord_smoothR3b (birthFactor_posR3b hr hpre)
    exact (θ.contDiffAt_symm hy hder hsm).contDiffWithinAt
  let e : PartialDiffeomorph 𝓘(ℝ,E5) 𝓘(ℝ,E5) E5 E5 ∞ :=
    { toPartialEquiv := θ.toPartialEquiv
      open_source := θ.open_source
      open_target := θ.open_target
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr hfor
      contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr hinv }
  exact ⟨e,⟨hm,hc,hc'⟩,fun _ hx => hx.2.1,rfl,hθ⟩

end Poincare4D.B2S
