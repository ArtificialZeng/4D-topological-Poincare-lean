import H1I3NormalCoordinateSplice
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology
open scoped ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal

section NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def normalProjection (ℓ : E →L[ℝ] ℝ) (a : E) :
    E →L[ℝ] LinearMap.ker ℓ.toLinearMap :=
  if h : ℓ a = 0 then 0 else
    ((ContinuousLinearMap.id ℝ E) - ((ℓ a)⁻¹ • ℓ).smulRight a).codRestrict _ (by
      intro z
      change ℓ (z - ((ℓ a)⁻¹ * ℓ z) • a) = 0
      rw [map_sub,map_smul,smul_eq_mul]
      field_simp [h]
      ring)

theorem normalProjection_coe (ℓ : E →L[ℝ] ℝ) {a : E} (ha : ℓ a ≠ 0) (z : E) :
    ((normalProjection ℓ a z : LinearMap.ker ℓ.toLinearMap) : E) = z - (ℓ z / ℓ a) • a := by
  simp [normalProjection,ha,div_eq_inv_mul]

theorem normalProjection_split (ℓ : E →L[ℝ] ℝ) {a : E} (ha : ℓ a ≠ 0)
    (w : LinearMap.ker ℓ.toLinearMap) : normalProjection ℓ a (w:E) = w := by
  apply Subtype.ext
  rw [normalProjection_coe ℓ ha]
  have hw : ℓ (w:E) = 0 := w.property
  simp [hw]

theorem normalProjection_eq_zero_iff (ℓ : E →L[ℝ] ℝ) {a : E} (ha : ℓ a ≠ 0) (z : E) :
    normalProjection ℓ a z = 0 ↔ z ∈ ℝ ∙ a := by
  constructor
  · intro hz
    have hv := congrArg Subtype.val hz
    rw [normalProjection_coe ℓ ha] at hv
    exact Submodule.mem_span_singleton.mpr ⟨ℓ z / ℓ a,(sub_eq_zero.mp hv).symm⟩
  · intro hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    apply Subtype.ext
    rw [normalProjection_coe ℓ ha]
    have he : ℓ (c • a) / ℓ a = c := by
      rw [map_smul,smul_eq_mul,mul_div_cancel_right₀ _ ha]
    rw [he]
    exact sub_self _

theorem normalProjection_continuousAt {a f : ℝ → E} {t : ℝ} (ℓ : E →L[ℝ] ℝ)
    (ha : ContinuousAt a t) (hf : ContinuousAt f t) (hna : ℓ (a t) ≠ 0) :
    ContinuousAt (fun u => normalProjection ℓ (a u) (f u)) t := by
  apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
  have hc : ContinuousAt (fun u => f u - (ℓ (f u) / ℓ (a u)) • a u) t :=
    hf.sub ((((ℓ.continuous.continuousAt.comp hf).div
      (ℓ.continuous.continuousAt.comp ha) hna)).smul ha)
  have he : ∀ᶠ u in 𝓝 t, ℓ (a u) ≠ 0 :=
    (ℓ.continuous.continuousAt.comp ha).preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hna)
  have heq : (fun u => ((normalProjection ℓ (a u) (f u) : LinearMap.ker ℓ.toLinearMap) : E))
      =ᶠ[𝓝 t] (fun u => f u - (ℓ (f u) / ℓ (a u)) • a u) :=
    he.mono fun _ h => normalProjection_coe ℓ h _
  rw [normalProjection_coe ℓ hna]
  exact hc.congr' heq.symm

theorem splice_transverse_to_variable_line (hE : 3 ≤ Module.finrank ℝ E)
    {O : Set ℝ} (hO : IsOpen O) {u : ℝ} (hu : u ∈ O) {a f g : ℝ → E}
    (ℓ : E →L[ℝ] ℝ) (hℓ : ∀ x ∈ O, ℓ (a x) ≠ 0)
    (ha : ContinuousAt a u) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (hfn : ∀ t ∈ O, f t ∉ ℝ ∙ a t) (hgn : ∀ t ∈ O, g t ∉ ℝ ∙ a t) :
    ∀ δ > 0, ∃ h : ℝ → E, ContDiffOn ℝ ∞ h O ∧
      (∀ t ∈ O, h t ∉ ℝ ∙ a t) ∧ EqOn h f (Iic (u-δ)) ∧ EqOn h g (Ici (u+δ)) := by
  have hℓne : ℓ.toLinearMap ≠ 0 := by
    intro he
    exact hℓ u hu (congrArg (fun L : E →ₗ[ℝ] ℝ => L (a u)) he)
  have hDim : 2 ≤ Module.finrank ℝ (LinearMap.ker ℓ.toLinearMap) := by
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hℓne
    omega
  intro δ hδ
  obtain ⟨h,hs,hhn,hf',hg'⟩ :=
    splice_in_normal_coordinates hDim hO hu (fun t => normalProjection ℓ (a t))
      (fun _ w => (w:E)) (fun _ => contDiffOn_const)
      (fun t ht w => normalProjection_split ℓ (hℓ t ht) w) hf hg
      (normalProjection_continuousAt ℓ ha (hf.continuousOn.continuousAt (hO.mem_nhds hu)) (hℓ u hu))
      (normalProjection_continuousAt ℓ ha (hg.continuousOn.continuousAt (hO.mem_nhds hu)) (hℓ u hu))
      (fun t ht h => hfn t ht ((normalProjection_eq_zero_iff ℓ (hℓ t ht) _).mp h))
      (fun t ht h => hgn t ht ((normalProjection_eq_zero_iff ℓ (hℓ t ht) _).mp h)) δ hδ
  exact ⟨h,hs,fun t ht h => hhn t ht ((normalProjection_eq_zero_iff ℓ (hℓ t ht) _).mpr h),hf',hg'⟩

end NormalCoordinates
end Poincare4D.H1.Handle.I3RelativeNormal
