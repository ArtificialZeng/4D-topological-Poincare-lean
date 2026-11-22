import B2SGeneralRadialShift

open Set Function Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

/-- A finite-pair disk in the original atlas becomes radial by changing its source only.
The compactly supported source diffeomorphism and the exact composite are retained. -/
theorem radial_disk_of_finite_pairs_with_source
    (D : DiskInput L) (g : ℂ → L)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (himage : g '' closedBall 0 1 ⊆ D.V \ D.A)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
    (hdoubles : {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧
      zw.1 ≠ zw.2 ∧ g zw.1 = g zw.2}.Finite) :
    ∃ (R : RadialDisk D) (ψ : ℂ ≃ₘ⟮𝓘(ℝ,ℂ),𝓘(ℝ,ℂ)⟯ ℂ) (K : Set ℂ),
      R.G = g ∘ ψ.symm ∧ IsCompact K ∧ K ⊆ ball 0 1 ∧ (∀ z ∉ K, ψ z = z) ∧
      (∀ z : ℂ, ‖ψ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧ (∀ z : Circle, ψ z.val = z.val) := by
  obtain ⟨_,ψ,K,_,hK,hKdisk,hfix,hdisk,hcircle,_,hsep⟩ :=
    exists_general_radial_source_shift D g hboundary hdoubles
  let G : ℂ → L := g ∘ ψ.symm
  have hInvDisk (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖ψ.symm z‖ ≤ 1 :=
    (hdisk (ψ.symm z)).mp (by simpa using hz)
  have hInvCircle (z : Circle) : ψ.symm z.val = z.val := by
    apply ψ.injective
    exact (ψ.apply_symm_apply z.val).trans (hcircle z).symm
  have hRadial (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
      (he : G z = G w) (hn : ‖z‖ = ‖w‖) : z = w := by
    by_cases hzw : ψ.symm z = ψ.symm w
    · exact ψ.symm.injective hzw
    · have hneq := hsep _ _ (hInvDisk z hz) (hInvDisk w hw) hzw he
      exact (hneq (by simpa using hn)).elim
  let R : RadialDisk D :=
    { G := G
      smooth := hg.comp ψ.symm.contMDiff
      boundary := by
        intro z
        change g (ψ.symm z.val) = D.F z.val
        rw [hInvCircle,hboundary]
      image_in := by
        rintro _ ⟨z,hz,rfl⟩
        apply himage
        exact ⟨ψ.symm z,mem_closedBall_zero_iff.mpr (hInvDisk z (mem_closedBall_zero_iff.mp hz)),rfl⟩
      immersion := by
        intro z hz
        have hψd := ψ.symm.contMDiff.mdifferentiable (by simp)
        have hgd := hg.mdifferentiable (by simp)
        have hz' := mem_closedBall_zero_iff.mpr (hInvDisk z (mem_closedBall_zero_iff.mp hz))
        change Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) (g ∘ ψ.symm) z)
        rw [mfderiv_comp z (hgd _) (hψd _)]
        exact (himm _ hz').comp (disk_diffeo_derivative_injective ψ.symm z)
      rings := by
        intro r hr hr1 z w he
        have hnorm (v : Circle) : ‖r • v.val‖ = r := by
          simp [abs_of_pos hr]
        have heq : r • z.val = r • w.val :=
          hRadial _ _ ((hnorm z).le.trans hr1) ((hnorm w).le.trans hr1)
            he ((hnorm z).trans (hnorm w).symm)
        have hdiff : r • (z.val-w.val) = 0 := by rw [smul_sub,heq,sub_self]
        exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hr.ne')) }
  exact ⟨R,ψ,K,rfl,hK,hKdisk,hfix,hdisk,hcircle⟩

/-- The original arbitrary-target radial-disk conclusion from literal finite double pairs. -/
theorem radial_disk_of_finite_pairs
    (D : DiskInput L) (g : ℂ → L)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (himage : g '' closedBall 0 1 ⊆ D.V \ D.A)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
    (hdoubles : {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧
      zw.1 ≠ zw.2 ∧ g zw.1 = g zw.2}.Finite) :
    Nonempty (RadialDisk D) := by
  obtain ⟨R,_,_,_,_,_,_,_,_⟩ :=
    radial_disk_of_finite_pairs_with_source D g hg hboundary himage himm hdoubles
  exact ⟨R⟩

end Poincare4D.B2S
