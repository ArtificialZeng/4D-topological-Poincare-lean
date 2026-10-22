import CellSphereTangent

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
namespace Poincare4D.CanonicalSphereArcNormal
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

def transverseLine (γ : ℝ → CellBoundary 3) (z : ℝ × ℝ) : E3 :=
  (γ z.1).val + z.2 • canonicalAmbientNormal γ z.1

theorem transverseLine_ne_zero (γ : ℝ → CellBoundary 3) (z : ℝ × ℝ) :
    transverseLine γ z ≠ 0 := by
  intro hz
  have he := congrArg (fun v : E3 => ⟪(γ z.1).val,v⟫_ℝ) hz
  change ⟪(γ z.1).val,(γ z.1).val + z.2 • radialCross (γ z.1).val (ambientVelocity γ z.1)⟫_ℝ = _ at he
  simp only [inner_add_right,real_inner_smul_right,radialCross_left,
    real_inner_self_eq_norm_sq,(γ z.1).property,one_pow,mul_zero,add_zero,inner_zero_right] at he
  norm_num at he

def normalizedVariation (γ : ℝ → CellBoundary 3) (z : ℝ × ℝ) : E3 :=
  ‖transverseLine γ z‖⁻¹ • transverseLine γ z

theorem normalizedVariation_norm (γ : ℝ → CellBoundary 3) (z : ℝ × ℝ) :
    ‖normalizedVariation γ z‖=1 := by
  simp only [normalizedVariation,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (transverseLine_ne_zero γ z))

def sphereVariation (γ : ℝ → CellBoundary 3) (z : ℝ × ℝ) : CellBoundary 3 :=
  ⟨normalizedVariation γ z,normalizedVariation_norm γ z⟩

theorem sphereVariation_zero (γ : ℝ → CellBoundary 3) (t : ℝ) :
    sphereVariation γ (t,0) = γ t := by
  apply Subtype.ext
  simp [sphereVariation,normalizedVariation,transverseLine,(γ t).property]

theorem sphereVariation_smooth (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) :
    ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) ∞ (sphereVariation γ) := by
  have hval := (cellBoundary3_val_smooth.comp hγ).contDiff
  have hn : ContDiff ℝ ∞ (canonicalAmbientNormal γ) :=
    radialCross_smooth.comp (hval.prodMk (ambient_velocity_smooth γ hγ))
  have hw : ContDiff ℝ ∞ (transverseLine γ) :=
    (hval.comp contDiff_fst).add (contDiff_snd.smul (hn.comp contDiff_fst))
  have hnorm : ContDiff ℝ ∞ (fun z => ‖transverseLine γ z‖) :=
    hw.norm ℝ (fun z => transverseLine_ne_zero γ z)
  have hnorm0 : ∀ z, ‖transverseLine γ z‖ ≠ 0 :=
    fun z => norm_ne_zero_iff.mpr (transverseLine_ne_zero γ z)
  exact cell_sphere_codRestrict_smooth _ ((hnorm.inv hnorm0).smul hw) (normalizedVariation_norm γ)

/-- Differentiating the actual normalization has no radial correction,
because the prescribed cross direction is perpendicular to the unit radius. -/
theorem normalized_line_derivative (x y : E3) (hx : ‖x‖=1) (hxy : ⟪x,y⟫_ℝ=0) :
    HasDerivAt (fun s : ℝ => ‖x+s • y‖⁻¹ • (x+s • y)) y 0 := by
  have hw : HasDerivAt (fun s : ℝ => x+s • y) y 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add x
  have hn2 : HasDerivAt (fun s : ℝ => ‖x+s • y‖^2) 0 0 := by
    simpa only [zero_smul,add_zero,hxy,mul_zero] using hw.norm_sq
  have hn : HasDerivAt (fun s : ℝ => ‖x+s • y‖) 0 0 := by
    have h := hn2.sqrt (by simp [hx])
    simpa only [Real.sqrt_sq (norm_nonneg _),zero_div] using h
  have hi := hn.inv (by simp [hx])
  convert hi.smul hw using 1; simp [hx]

end Poincare4D.CanonicalSphereArcNormal
