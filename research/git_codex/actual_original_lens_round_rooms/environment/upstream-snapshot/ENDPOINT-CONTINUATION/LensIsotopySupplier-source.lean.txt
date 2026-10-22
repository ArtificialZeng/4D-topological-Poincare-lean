import DifferentialGeometry.Topology.Manifold.AffineBallIsotopy
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def modelScaleDiffeomorph (n : ℕ) (s : ℝ) (hs : s ≠ 0) :
    Diffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞ where
  toEquiv :=
    { toFun := fun x => s • x
      invFun := fun x => s⁻¹ • x
      left_inv := fun x => by simp only [smul_smul, inv_mul_cancel₀ hs, one_smul]
      right_inv := fun x => by simp only [smul_smul, mul_inv_cancel₀ hs, one_smul] }
  contMDiff_toFun := (contDiff_const_smul s).contMDiff
  contMDiff_invFun := (contDiff_const_smul s⁻¹).contMDiff

private theorem modelScaleDiffeomorph_apply (n : ℕ) (s : ℝ) (hs : s ≠ 0) (x : Euc n) :
    modelScaleDiffeomorph n s hs x = s • x := rfl

private theorem det_comp_clm {n : ℕ} (f g : Euc n →L[ℝ] Euc n) :
    (f.comp g).det = f.det * g.det := by
  have hcoe : (((f.comp g : Euc n →L[ℝ] Euc n)) : Euc n →ₗ[ℝ] Euc n)
      = ((f : Euc n →ₗ[ℝ] Euc n)).comp (g : Euc n →ₗ[ℝ] Euc n) :=
    LinearMap.ext fun x => rfl
  change LinearMap.det ((f.comp g : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n)
      = LinearMap.det (f : Euc n →ₗ[ℝ] Euc n) * LinearMap.det (g : Euc n →ₗ[ℝ] Euc n)
  rw [hcoe, LinearMap.det_comp]

private theorem det_smul_one_clm {n : ℕ} (c : ℝ) :
    (c • (1 : Euc n →L[ℝ] Euc n)).det = c ^ n := by
  change LinearMap.det (c • (1 : Euc n →ₗ[ℝ] Euc n)) = c ^ n
  rw [LinearMap.det_smul,
    show LinearMap.det (1 : Euc n →ₗ[ℝ] Euc n) = (1 : ℝ) from map_one _, mul_one,
    show Module.finrank ℝ (Euc n) = n from by simp]

theorem exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius {n : ℕ}
    (φ₀ φ₁ : PartialDiffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞)
    {ρ : ℝ} (hρ : 0 < ρ)
    (h₀ : closedBall (0 : Euc n) ρ ⊆ φ₀.source)
    (h₁ : closedBall (0 : Euc n) ρ ⊆ φ₁.source)
    {V : Set (Euc n)} (hV : IsOpen V)
    (hV₀ : φ₀ '' closedBall (0 : Euc n) ρ ⊆ V)
    (hV₁ : φ₁ '' closedBall (0 : Euc n) ρ ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • φ₀ 0 + t • φ₁ 0 ∈ V)
    (hori : 0 < (fderiv ℝ (φ₀ : Euc n → Euc n) 0).det *
      (fderiv ℝ (φ₁ : Euc n → Euc n) 0).det) :
    ∃ J : ℝ → Diffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞,
      ContDiff ℝ ∞ (fun q : ℝ × Euc n => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Euc n => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl 𝓘(ℝ, Euc n) (Euc n) ∞ ∧
      (∀ x ∈ closedBall (0 : Euc n) ρ, J 1 (φ₀ x) = φ₁ x) ∧
      ∃ K : Set (Euc n), IsCompact K ∧ K ⊆ V ∧
        ∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y := by
  have hcpos : (0 : ℝ) < ρ / 2 := by linarith
  have hcne : ρ / 2 ≠ 0 := ne_of_gt hcpos
  let σ : PartialDiffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞ :=
    (modelScaleDiffeomorph n (ρ / 2) hcne).toPartialDiffeomorph
  have hσcoe : (σ : Euc n → Euc n) = fun y => (ρ / 2) • y := rfl
  have hσ0 : σ (0 : Euc n) = 0 := by
    rw [hσcoe]
    simp
  have hsmul_mem : ∀ y : Euc n, ‖y‖ ≤ 2 → ‖(ρ / 2) • y‖ ≤ ρ := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    have h := mul_le_mul_of_nonneg_left hy hcpos.le
    linarith
  have hφ₀diff : DifferentiableAt ℝ (φ₀ : Euc n → Euc n) (0 : Euc n) :=
    (φ₀.contMDiffOn_toFun.contDiffOn.contDiffAt
      (φ₀.open_source.mem_nhds (h₀ (mem_closedBall_self hρ.le)))).differentiableAt (by simp)
  have hφ₁diff : DifferentiableAt ℝ (φ₁ : Euc n → Euc n) (0 : Euc n) :=
    (φ₁.contMDiffOn_toFun.contDiffOn.contDiffAt
      (φ₁.open_source.mem_nhds (h₁ (mem_closedBall_self hρ.le)))).differentiableAt (by simp)
  have hσdiff : DifferentiableAt ℝ (fun y : Euc n => (ρ / 2) • y) (0 : Euc n) :=
    (ContinuousLinearMap.hasFDerivAt ((ρ / 2) • (1 : Euc n →L[ℝ] Euc n))
      (x := (0 : Euc n))).differentiableAt
  have hσfderiv : fderiv ℝ (fun y : Euc n => (ρ / 2) • y) (0 : Euc n)
      = (ρ / 2) • (1 : Euc n →L[ℝ] Euc n) :=
    (ContinuousLinearMap.hasFDerivAt ((ρ / 2) • (1 : Euc n →L[ℝ] Euc n))
      (x := (0 : Euc n))).fderiv
  have hdetσ : (fderiv ℝ (fun y : Euc n => (ρ / 2) • y) 0).det = (ρ / 2) ^ n := by
    rw [hσfderiv, det_smul_one_clm]
  have hφ₀diff' : DifferentiableAt ℝ (φ₀ : Euc n → Euc n) ((ρ / 2) • (0 : Euc n)) := by
    rw [smul_zero]
    exact hφ₀diff
  have hφ₁diff' : DifferentiableAt ℝ (φ₁ : Euc n → Euc n) ((ρ / 2) • (0 : Euc n)) := by
    rw [smul_zero]
    exact hφ₁diff
  have hchain₀ : fderiv ℝ ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n) 0
      = (fderiv ℝ (φ₀ : Euc n → Euc n) 0).comp
        (fderiv ℝ (fun y : Euc n => (ρ / 2) • y) 0) := by
    have hcoe : ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
        = fun y : Euc n => φ₀ ((ρ / 2) • y) := rfl
    rw [hcoe]
    have h := fderiv_comp (x := (0 : Euc n)) hφ₀diff' hσdiff
    simpa only [Function.comp_def, smul_zero] using h
  have hchain₁ : fderiv ℝ ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n) 0
      = (fderiv ℝ (φ₁ : Euc n → Euc n) 0).comp
        (fderiv ℝ (fun y : Euc n => (ρ / 2) • y) 0) := by
    have hcoe : ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
        = fun y : Euc n => φ₁ ((ρ / 2) • y) := rfl
    rw [hcoe]
    have h := fderiv_comp (x := (0 : Euc n)) hφ₁diff' hσdiff
    simpa only [Function.comp_def, smul_zero] using h
  have hdet₀ : (fderiv ℝ (((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) :
        Euc n → Euc n)) 0).det
      = (fderiv ℝ (φ₀ : Euc n → Euc n) 0).det * (ρ / 2) ^ n := by
    rw [hchain₀, det_comp_clm, hdetσ]
  have hdet₁ : (fderiv ℝ (((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) :
        Euc n → Euc n)) 0).det
      = (fderiv ℝ (φ₁ : Euc n → Euc n) 0).det * (ρ / 2) ^ n := by
    rw [hchain₁, det_comp_clm, hdetσ]
  have hpow : (0 : ℝ) < ((ρ / 2) ^ n) * ((ρ / 2) ^ n) := by positivity
  have hori' : 0 < (fderiv ℝ ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) :
        Euc n → Euc n) 0).det *
      (fderiv ℝ ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n) 0).det := by
    rw [hdet₀, hdet₁]
    nlinarith [hori, hpow]
  have h₀' : closedBall (0 : Euc n) 2 ⊆ (σ.trans φ₀).source := by
    intro y hy
    rw [PartialDiffeomorph.trans_source]
    refine ⟨mem_univ y, ?_⟩
    have hy' : ‖y‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hy
    exact h₀ (by simpa [hσcoe, mem_closedBall_zero_iff] using hsmul_mem y hy')
  have h₁' : closedBall (0 : Euc n) 2 ⊆ (σ.trans φ₁).source := by
    intro y hy
    rw [PartialDiffeomorph.trans_source]
    refine ⟨mem_univ y, ?_⟩
    have hy' : ‖y‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hy
    exact h₁ (by simpa [hσcoe, mem_closedBall_zero_iff] using hsmul_mem y hy')
  have hV₀' : (σ.trans φ₀) '' closedBall (0 : Euc n) 2 ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    refine hV₀ ⟨(ρ / 2) • x, ?_, rfl⟩
    have hx' : ‖x‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hx
    simpa [mem_closedBall_zero_iff] using hsmul_mem x hx'
  have hV₁' : (σ.trans φ₁) '' closedBall (0 : Euc n) 2 ⊆ V := by
    rintro y ⟨x, hx, rfl⟩
    refine hV₁ ⟨(ρ / 2) • x, ?_, rfl⟩
    have hx' : ‖x‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using hx
    simpa [mem_closedBall_zero_iff] using hsmul_mem x hx'
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • (σ.trans φ₀) 0 + t • (σ.trans φ₁) 0 ∈ V := by
    intro t ht
    have h0 : (σ.trans φ₀) 0 = φ₀ 0 := by
      rw [PartialDiffeomorph.trans_apply, hσ0]
    have h1 : (σ.trans φ₁) 0 = φ₁ 0 := by
      rw [PartialDiffeomorph.trans_apply, hσ0]
    rw [h0, h1]
    exact hseg t ht
  obtain ⟨J, hJc, hJi, hJ0, hJact, K, hKc, hKV, hKfix⟩ :=
    exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset
      (σ.trans φ₀) (σ.trans φ₁) h₀' h₁' hV hV₀' hV₁' hseg' hori'
  refine ⟨J, hJc, hJi, hJ0, ?_, K, hKc, hKV, hKfix⟩
  intro x hx
  have hx' : ‖x‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hx
  have hσinv : (ρ / 2) • ((ρ / 2)⁻¹ • x) = x := by
    exact smul_inv_smul₀ hcne x
  have hzmem : ‖(ρ / 2)⁻¹ • x‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
    rw [inv_mul_le_iff₀ hcpos]
    linarith
  have h := hJact ((ρ / 2)⁻¹ • x) (by simpa [mem_closedBall_zero_iff] using hzmem)
  have hcoe₀ : ((σ.trans φ₀ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
      = fun y : Euc n => φ₀ ((ρ / 2) • y) := rfl
  have hcoe₁ : ((σ.trans φ₁ : PartialDiffeomorph _ _ _ _ _) : Euc n → Euc n)
      = fun y : Euc n => φ₁ ((ρ / 2) • y) := rfl
  rw [hcoe₀, hcoe₁] at h
  simpa only [hσinv] using h

end DifferentialGeometry.Topology.Manifold
