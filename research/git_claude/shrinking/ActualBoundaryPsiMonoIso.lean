import ActualBoundaryPsiChainInst

/-!
# E2.10g: the E2 mapping-class equation, `ext mono ≃ id` rel the corner disk

Same task (CL-ACTUAL-BOUNDARY-PSI). With the actual Hopf region `hRegion s` and the shear turns `kW = −εS`.

* `mono_eq`: `mono = (A τ⁻¹ A⁻¹) ∘ (A P₁ A⁻¹) ∘ (Σ'_tor ∘ ρ)` as homeomorphisms of the model surface. Here
  `P₁ = pageStr θC ∘ pageStr θF⁻¹`.
* `mono_fix`: the monodromy fixes the corner circle.
* **`isoRel_mono`**: `IsoRel id (ext mono)`, from:
  * the torus chain `ext (Σ'_tor ∘ ρ) ≃ ext (A τ_a A⁻¹)` (receipts 86, 91);
  * the stretch isotopy `ext (A P₁ A⁻¹) ≃ id` (receipt 85);
  * the profile isotopy `ext (A τ A⁻¹) ≃ ext (A τ_a A⁻¹)` (receipt 85).

  Together these give `ext mono ≃ (A τ_a A⁻¹)⁻¹ ∘ id ∘ (A τ_a A⁻¹) = id`.

Not claimed: the window map with Codex's target product `Φ`, CP2, CP3, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology
open TorusCore (π Tor torSurf TorIso)

variable (s : Bool) (kW : ℤ) (h : HRegion s)

theorem CircFix.trans {φ ψ : torSurf ≃ₜ torSurf} (hφ : CircFix φ) (hψ : CircFix ψ) : CircFix (φ.trans ψ) := by
  intro x hx hc
  have : φ ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext (hφ x hx hc)
  show (ψ (φ ⟨x, hx⟩) : Tor) = x
  rw [this]; exact hψ x hx hc

theorem extS_congr {φ ψ : torSurf ≃ₜ torSurf} (he : φ = ψ) (hφ : CircFix φ) (hψ : CircFix ψ) :
    extS φ hφ = extS ψ hψ := by subst he; rfl

theorem twIso_zero_eq : (twIso s).H 0 = pageTauHomeo s := Homeomorph.ext fun p => twIso_zero s p

/-- **The monodromy decomposes** as `(A τ⁻¹ A⁻¹) ∘ (A P₁ A⁻¹) ∘ (Σ'_tor ∘ ρ)`. -/
theorem mono_eq : mono s kW h = ((sigRho s).trans ((strSurf s kW h).H 1)).trans ((twSurf s kW h).H 0).symm := by
  refine Homeomorph.ext fun y => ?_
  show Achart s kW h ((pageTauHomeo s).symm ((pageStrHomeo s thC_mem) ((pageStrHomeo s thF_mem).symm
      ((Achart s kW h).symm (sigmaTor s (rhoHomeo s y)))))) =
    (((Achart s kW h).symm.trans ((twIso s).H 0)).trans (Achart s kW h)).symm
      ((Achart s kW h) ((strIso s).H 1 ((Achart s kW h).symm (sigmaTor s (rhoHomeo s y)))))
  rw [twIso_zero_eq, strIso_one, ← pageStrHomeo_apply s thC_mem]
  simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_apply_apply]

theorem mono_fix : CircFix (mono s kW h) := by
  rw [mono_eq]
  exact ((sigRho_fix s).trans (strSurf_fix s kW h 1)).trans (twSurf_fix s kW h 0).symm

/-- **The E2 mapping-class equation**: the window monodromy is isotopic to the identity rel the corner disk, for
the actual Hopf region and `kW = −εS`. -/
theorem isoRel_mono : IsoRel (Homeomorph.refl Tor) (extS (mono s (kW0 s) (hRegion s)) (mono_fix s (kW0 s) (hRegion s))) := by
  have hA := sigRho_fix s
  have hB := strSurf_fix s (kW0 s) (hRegion s) 1
  have hC := (twSurf_fix s (kW0 s) (hRegion s) 0).symm
  rw [extS_congr (mono_eq s (kW0 s) (hRegion s)) _ ((hA.trans hB).trans hC), extS_trans (hA.trans hB) hC,
    extS_trans hA hB, extS_symm]
  -- the three isotopies
  have h1 := isoRel_sigma s
  rw [← twSurf_one_eq s (kW0 s)] at h1
  have h2 := (isoRel_str s (kW0 s) (hRegion s)).symm
  have h3 := (isoRel_tw s (kW0 s) (hRegion s)).inv
  have h := (h1.comp h2).comp h3
  -- the end: `ext (A τ_a A⁻¹) ∘ id ∘ ext (A τ_a A⁻¹)⁻¹ = id`
  have he : ((extS ((twSurf s (kW0 s) (hRegion s)).H 1) (twSurf_fix s (kW0 s) (hRegion s) 1)).trans
      (Homeomorph.refl Tor)).trans (extS ((twSurf s (kW0 s) (hRegion s)).H 1)
      (twSurf_fix s (kW0 s) (hRegion s) 1)).symm = Homeomorph.refl Tor :=
    Homeomorph.ext fun x => by simp
  rw [he] at h
  exact h.symm

end Poincare4D.ActualBoundaryPsi
