import H1I3OriginalSmoothAttachingCircle
import H1I3CollarAnnulus
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulus
open I3Collar I3DiskSource
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨by simp [Complex.finrank_real_complex]⟩

abbrev radialModel := (𝓡 1).prod 𝓘(ℝ,ℝ)

def puncturedComplex : Opens ℂ :=
  ⟨{z | z ≠ 0},isClosed_singleton.isOpen_compl⟩

def punctureNorm (z : puncturedComplex) : ℝ := ‖(z:ℂ)‖

theorem punctureNorm_pos (z : puncturedComplex) : 0 < punctureNorm z :=
  norm_pos_iff.mpr z.property

def unpolar (z : Circle × ℝ) : ℂ := (1-z.2) • (z.1:ℂ)

theorem unpolar_norm {z : Circle × ℝ} (hz : z.2 ≤ 1) :
    ‖unpolar z‖ = 1-z.2 := by
  rw [unpolar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz),Circle.norm_coe,mul_one]

theorem unpolar_smooth : ContMDiff radialModel 𝓘(ℝ,ℂ) ∞ unpolar := by
  have h₁ : ContMDiff radialModel 𝓘(ℝ,ℝ) ∞ (fun z : Circle×ℝ => 1-z.2) :=
    contMDiff_const.sub contMDiff_snd
  have h₂ : ContMDiff radialModel 𝓘(ℝ,ℂ) ∞ (fun z : Circle×ℝ => (z.1:ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  exact h₁.smul h₂

def normalizeCircle (z : puncturedComplex) : Circle :=
  ⟨(punctureNorm z)⁻¹ • (z:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (punctureNorm_pos z).le)]
    exact inv_mul_cancel₀ (punctureNorm_pos z).ne'⟩

theorem punctureNorm_smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ punctureNorm := by
  intro z
  exact contMDiffAt_subtype_iff.mpr ((contDiffAt_norm ℝ z.property).contMDiffAt)

theorem normalizeCircle_smooth : ContMDiff 𝓘(ℝ,ℂ) (𝓡 1) ∞ normalizeCircle := by
  have hinv : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (fun z : puncturedComplex => (punctureNorm z)⁻¹) := by
    intro z
    exact ((contDiffAt_inv (𝕜 := ℝ) (n := ∞) (punctureNorm_pos z).ne').contMDiffAt).comp z
      punctureNorm_smooth.contMDiffAt
  have hc : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : puncturedComplex => (z:ℂ)) :=
    contMDiff_subtype_val
  exact (hinv.smul hc).codRestrict_sphere (fun z => (normalizeCircle z).property)

def polar (z : puncturedComplex) : Circle × ℝ := (normalizeCircle z,1-punctureNorm z)

theorem polar_smooth : ContMDiff 𝓘(ℝ,ℂ) radialModel ∞ polar :=
  normalizeCircle_smooth.prodMk (contMDiff_const.sub punctureNorm_smooth)

theorem unpolar_polar (z : puncturedComplex) : unpolar (polar z) = (z:ℂ) := by
  change (1-(1-punctureNorm z)) • ((punctureNorm z)⁻¹ • (z:ℂ)) = (z:ℂ)
  rw [sub_sub_cancel,smul_smul,mul_inv_cancel₀ (punctureNorm_pos z).ne',one_smul]

def unpolarLift (z : Circle × ℝ) : puncturedComplex :=
  if hz : unpolar z = 0 then ⟨1,one_ne_zero⟩ else ⟨unpolar z,hz⟩

theorem unpolar_nonzero {z : Circle × ℝ} (hz : z.2 < 1) : unpolar z ≠ 0 :=
  norm_pos_iff.mp (by rw [unpolar_norm hz.le]; exact sub_pos.mpr hz)

theorem unpolarLift_coe {z : Circle × ℝ} (hz : z.2 < 1) :
    (unpolarLift z : ℂ) = unpolar z := by
  simp only [unpolarLift,dite_eq_right (unpolar_nonzero hz)]

theorem polar_unpolarLift {z : Circle × ℝ} (hz : z.2 < 1) : polar (unpolarLift z) = z := by
  have h : punctureNorm (unpolarLift z) = 1-z.2 := by
    unfold punctureNorm
    rw [unpolarLift_coe hz,unpolar_norm hz.le]
  apply Prod.ext
  · apply Circle.ext
    change (punctureNorm (unpolarLift z))⁻¹ • (unpolarLift z:ℂ) = (z.1:ℂ)
    rw [h,unpolarLift_coe hz]
    change (1-z.2)⁻¹ • ((1-z.2) • (z.1:ℂ)) = (z.1:ℂ)
    rw [smul_smul,inv_mul_cancel₀ (sub_pos.mpr hz).ne',one_smul]
  · change 1-punctureNorm (unpolarLift z) = z.2
    rw [h,sub_sub_cancel]

/-- Smooth inverse of the polar read on the true open positive-radius patch. -/
theorem unpolarLift_smooth :
    ContMDiffOn radialModel 𝓘(ℝ,ℂ) ∞ unpolarLift {z : Circle × ℝ | z.2 < 1} := by
  let S : Set (Circle × ℝ) := {z | z.2 < 1}
  have h : ContMDiffOn radialModel 𝓘(ℝ,ℂ) ∞ (Subtype.val ∘ unpolarLift) S :=
    unpolar_smooth.contMDiffOn.congr (fun _ hz => unpolarLift_coe hz)
  intro z hz
  have hh := h z hz
  rw [contMDiffWithinAt_iff_target] at hh ⊢
  exact ⟨IsInducing.subtypeVal.tendsto_nhds_iff.mpr hh.1,hh.2⟩

def radialDomain (ρ : ℝ) : Set (Circle × ℝ) :=
  univ ×ˢ Icc 0 ρ

def puncturedShell (r : ℝ) : Set puncturedComplex :=
  {z | r ≤ punctureNorm z ∧ punctureNorm z ≤ 1}

def annulusPuncture {r : ℝ} (hr : 0 < r) (z : CollarAnnulus r) : puncturedComplex :=
  ⟨z.val,norm_pos_iff.mp (hr.trans_le z.property.1)⟩

def boundaryInAnnulus {r : ℝ} (hr : r ≤ 1) (z : Circle) : CollarAnnulus r :=
  ⟨z.val,by rw [Circle.norm_coe]; exact ⟨hr,le_rfl⟩⟩

theorem polar_boundary {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (z : Circle) :
    polar (annulusPuncture hr (boundaryInAnnulus hr' z)) = (z,0) := by
  have h : (unpolarLift (z,0):ℂ) = (z:ℂ) := by
    rw [unpolarLift_coe (by norm_num : ((z,0):Circle×ℝ).2 < 1),unpolar]
    simp
  exact (congrArg polar (Subtype.ext h.symm)).trans (polar_unpolarLift (by norm_num))

theorem polar_maps_shell {r : ℝ} :
    MapsTo polar (puncturedShell r) (radialDomain (1-r)) := by
  intro z hz
  exact ⟨mem_univ _,sub_nonneg.mpr hz.2,sub_le_sub_left hz.1 _⟩

theorem unpolarLift_maps_strip {r : ℝ} (hr : 0 < r) :
    MapsTo unpolarLift (radialDomain (1-r)) (puncturedShell r) := by
  intro z hz
  have ht : z.2 < 1 := by linarith [hz.2.2]
  change r ≤ ‖(unpolarLift z:ℂ)‖ ∧ ‖(unpolarLift z:ℂ)‖ ≤ 1
  rw [unpolarLift_coe ht,unpolar_norm ht.le]
  exact ⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩

theorem radialDomain_uniqueMDiff {ρ : ℝ} (hρ : 0 < ρ) :
    UniqueMDiffOn radialModel (radialDomain ρ) :=
  uniqueMDiffOn_univ.prod ((uniqueDiffOn_Icc hρ).uniqueMDiffOn)

end Poincare4D.H1.Handle.I3AttachingAnnulus
