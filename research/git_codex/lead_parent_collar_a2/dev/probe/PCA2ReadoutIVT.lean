import PCA2ReadoutDef
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2

theorem no_continuous_periodic_phase_lift (f : ℝ → ℝ) (hc : Continuous f)
    (hp : f 1 = f 0) (hl : ∀ t : ℝ, ∃ z : ℤ, f t = t + z) : False := by
  let g : ℝ → ℝ := fun t => f t-t
  have hg : Continuous g := hc.sub continuous_id
  have hv : f 0-1/2 ∈ Icc (g 1) (g 0) := by
    dsimp [g]
    rw [hp]
    constructor <;> linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg.continuousOn hv
  obtain ⟨z₀,h₀⟩ := hl 0
  obtain ⟨z,hz⟩ := hl t
  have hzv : (((z₀-z : ℤ) : ℝ)) = 1/2 := by
    dsimp [g] at he
    push_cast
    linarith only [h₀,hz,he]
  have hpos : 0 < z₀-z := by
    have hh : (0 : ℝ) < ((z₀-z : ℤ) : ℝ) := by rw [hzv]; norm_num
    exact_mod_cast hh
  have hlt : z₀-z < 1 := by
    have hh : (((z₀-z : ℤ) : ℝ)) < 1 := by rw [hzv]; norm_num
    exact_mod_cast hh
  omega
end Poincare4D.ParentCollarLead.PCA2
