import CylSHomeo
import GPLRow4CompressionWindows
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34
open R2

local instance : Fact (Module.finrank ℝ CylSVec = 2 + 1) := ⟨by simp [CylSVec]⟩

/-- An open chart on the literal subtype defining the Row3 compression
sphere. A point of the source is only omitted when its round image is
the chosen pole. -/
def compressionChart (pole : CylSRound) : OpenPartialHomeomorph CylinderSphere ℂ :=
  (cylinderSphereHomeomorph.transOpenPartialHomeomorph (stereographic' 2 pole)).transHomeomorph
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

theorem compressionChart_source (pole : CylSRound) :
    (compressionChart pole).source = cylinderSphereHomeomorph ⁻¹' {pole}ᶜ := by
  simp [compressionChart, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    stereographic'_source]

theorem compressionChart_target (pole : CylSRound) : (compressionChart pole).target = univ := by
  simp [compressionChart, stereographic'_target]

/-- Every original point, including either cap/cylinder seam, belongs to
the chart omitting its antipode. -/
def compressionChartAt (p : CylinderSphere) : OpenPartialHomeomorph CylinderSphere ℂ :=
  compressionChart (-(cylinderSphereHomeomorph p))

theorem mem_compressionChartAt (p : CylinderSphere) : p ∈ (compressionChartAt p).source := by
  rw [compressionChartAt, compressionChart_source]
  intro he
  have hneg : (cylinderSphereHomeomorph p : CylSVec) =
      -(cylinderSphereHomeomorph p : CylSVec) := congrArg Subtype.val he
  have hsum : (cylinderSphereHomeomorph p : CylSVec) +
      (cylinderSphereHomeomorph p : CylSVec) = 0 := by
    nth_rewrite 2 [hneg]
    exact add_neg_cancel _
  have htwo : (2 : ℝ) • (cylinderSphereHomeomorph p : CylSVec) = 0 := by
    simpa only [two_smul] using hsum
  have hzero := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact CylS_round_ne_zero (cylinderSphereHomeomorph p) hzero

/-- Spherical coordinates retain the original cap/cylinder boundary equations. -/
theorem compression_side_iff (p : CylinderSphere) :
    p ∈ TorusCompression.piece true ↔
      2 * |(cylinderSphereHomeomorph p : CylSVec) 2| ≤
        ‖CylSComplex (cylinderSphereHomeomorph p : CylSVec)‖ := by
  change ‖(p.val.1 : ℂ)‖ = 1 ↔ _
  rw [cylinderSphereHomeomorph_apply]
  let k := ‖CylSv p‖⁻¹
  have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr (CylSv_ne_zero p))
  have hcomplex : CylSComplex (k • CylSv p) = k • (p.val.1 : ℂ) := by
    apply Complex.ext <;> simp [CylSComplex, CylSv, CylScenter, PiLp.smul_apply, Complex.real_smul]
  have hn := CylSv_N p
  change CylSN (CylScenter p.val) = 1 at hn
  rw [CylScenter_N] at hn
  change ‖(p.val.1 : ℂ)‖ = 1 ↔ 2 * |k • ((p.val.2 : ℝ) - 1/2)| ≤ ‖CylSComplex (k • CylSv p)‖
  rw [hcomplex, norm_smul, Real.norm_of_nonneg hk.le, smul_eq_mul, abs_mul, abs_of_pos hk]
  have he : 2 * (k * |(p.val.2 : ℝ) - 1/2|) =
      k * (2 * |(p.val.2 : ℝ) - 1/2|) := by ring
  rw [he, mul_le_mul_iff_right₀ hk]
  constructor
  · intro h; rw [h]; exact CylS_height_le p.val.2
  · intro h; rwa [max_eq_left h] at hn

theorem compression_caps_iff (p : CylinderSphere) :
    p ∈ TorusCompression.piece false ↔
      ‖CylSComplex (cylinderSphereHomeomorph p : CylSVec)‖ ≤
        2 * |(cylinderSphereHomeomorph p : CylSVec) 2| := by
  change (p.val.2 = 0 ∨ p.val.2 = 1) ↔ _
  rw [← CylS_height_eq, cylinderSphereHomeomorph_apply]
  let k := ‖CylSv p‖⁻¹
  have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr (CylSv_ne_zero p))
  have hcomplex : CylSComplex (k • CylSv p) = k • (p.val.1 : ℂ) := by
    apply Complex.ext <;> simp [CylSComplex, CylSv, CylScenter, PiLp.smul_apply, Complex.real_smul]
  have hn := CylSv_N p
  change CylSN (CylScenter p.val) = 1 at hn
  rw [CylScenter_N] at hn
  change 2 * |(p.val.2 : ℝ) - 1/2| = 1 ↔
    ‖CylSComplex (k • CylSv p)‖ ≤ 2 * |k • ((p.val.2 : ℝ) - 1/2)|
  rw [hcomplex, norm_smul, Real.norm_of_nonneg hk.le, smul_eq_mul, abs_mul, abs_of_pos hk]
  have he : 2 * (k * |(p.val.2 : ℝ) - 1/2|) =
      k * (2 * |(p.val.2 : ℝ) - 1/2|) := by ring
  rw [he, mul_le_mul_iff_right₀ hk]
  constructor
  · intro h
    rw [h]
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.val.1.property
  · intro h; rwa [max_eq_right h] at hn

end Poincare4D.Thm51Rows34
