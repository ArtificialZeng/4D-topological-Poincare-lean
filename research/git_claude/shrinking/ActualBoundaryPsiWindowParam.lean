import ActualBoundaryPsiMonoIso

/-!
# E2.11: the window parametrization from the E2 isotopy

Same task (CL-ACTUAL-BOUNDARY-PSI), with `hRegion s` and `kW = kW0 s = −εS`.

The isotopy `H` of `isoRel_mono` (`H 0 = id`, `H 1 = ext mono`, fixing the closed corner disk) preserves the model
surface. With `K_t = H_t⁻¹ ∘ A` this gives a homeomorphism `Ξ : Page s × I ≃ₜ torSurf × I`, `Ξ (p, t) = (K_t p, t)`,
with:
* `Ξ (p, 0) = (A p, 0)` (the window floor correspondence `A⁻¹ ∘ Θ`, receipt 79);
* `Ξ (p, 1) = (G1⁻¹ p, 1)` (the window ceiling correspondence `G1`, receipt 82);
* `Ξ (p, t) = (A p, t)` whenever `A p` lies on the corner disk (the outer ring is fixed).

**`exists_window_param`**. For any target window product `Φ : torSurf × I ≃ₜ Y` (Codex's contract
`FullProductExists`), `Ξ.trans Φ` is the window map `windowCol (p, t) ↦ Φ (K_t p, t)`, with these boundary values.

Not claimed: the product `Φ` (Codex's open obligation), the gluing CP2, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology
open TorusCore (π Tor torSurf TorIso)

/-! ### Isotopies rel the corner disk preserve the model surface -/

theorem torSurf_iff_of_fix {f : Tor ≃ₜ Tor} (hf : ∀ x ∈ closedCorner, f x = x) (x : Tor) :
    x ∈ torSurf ↔ f x ∈ torSurf := by
  constructor
  · intro hx
    by_contra hfx
    have hc := not_torSurf_corner hfx
    have h2 : f (f x) = f x := hf _ hc
    have hx' : f x = x := f.injective h2
    rw [hx'] at hfx; exact hfx hx
  · intro hfx
    by_contra hx
    rw [hf x (not_torSurf_corner hx)] at hfx
    exact hx hfx

/-- The restriction of a homeomorphism fixing the corner disk to the model surface. -/
def restrictSurf (f : Tor ≃ₜ Tor) (hf : ∀ x ∈ closedCorner, f x = x) : torSurf ≃ₜ torSurf :=
  f.subtype (torSurf_iff_of_fix hf)

theorem restrictSurf_apply (f : Tor ≃ₜ Tor) (hf : ∀ x ∈ closedCorner, f x = x) (m : torSurf) :
    (restrictSurf f hf m : Tor) = f m := rfl

theorem restrictSurf_symm_apply (f : Tor ≃ₜ Tor) (hf : ∀ x ∈ closedCorner, f x = x) (m : torSurf) :
    ((restrictSurf f hf).symm m : Tor) = f.symm m := rfl

/-! ### The window parametrization -/

/-- **The window parametrization.** -/
theorem exists_window_param (s : Bool) :
    ∃ Ξ : (Page s × unitInterval) ≃ₜ (torSurf × unitInterval),
      (∀ q, (Ξ q).2 = q.2) ∧
      (∀ p, Ξ (p, 0) = (Achart s (kW0 s) (hRegion s) p, 0)) ∧
      (∀ p, Ξ (p, 1) = ((G1 s (kW0 s) (hRegion s)).symm p, 1)) ∧
      (∀ p, ((Achart s (kW0 s) (hRegion s) p : torSurf) : Tor) ∈ closedCorner →
        ∀ t, Ξ (p, t) = (Achart s (kW0 s) (hRegion s) p, t)) := by
  obtain ⟨H, h0, h1, hfix⟩ := isoRel_mono s
  set A := Achart s (kW0 s) (hRegion s) with hA
  let Hs : unitInterval → torSurf ≃ₜ torSurf := fun t => restrictSurf (H.H t) (hfix t)
  -- the forward map `(p, t) ↦ (H_t⁻¹ (A p), t)`
  let F : Page s × unitInterval → torSurf × unitInterval := fun q => ((Hs q.2).symm (A q.1), q.2)
  let G : torSurf × unitInterval → Page s × unitInterval := fun q => (A.symm (Hs q.2 q.1), q.2)
  have hFc : Continuous F := by
    refine Continuous.prodMk ?_ continuous_snd
    apply Continuous.subtype_mk
    have ht : Continuous fun q : Page s × unitInterval => ((q.2 : unitInterval) : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hx : Continuous fun q : Page s × unitInterval => ((A q.1 : torSurf) : Tor) :=
      continuous_subtype_val.comp (A.continuous.comp continuous_fst)
    have h := H.cont_symm.comp (ht.prodMk hx)
    exact h
  have hGc : Continuous G := by
    refine Continuous.prodMk ?_ continuous_snd
    apply A.symm.continuous.comp
    apply Continuous.subtype_mk
    have ht : Continuous fun q : torSurf × unitInterval => ((q.2 : unitInterval) : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hx : Continuous fun q : torSurf × unitInterval => ((q.1 : torSurf) : Tor) :=
      continuous_subtype_val.comp continuous_fst
    have h := H.cont.comp (ht.prodMk hx)
    exact h
  let Ξ : (Page s × unitInterval) ≃ₜ (torSurf × unitInterval) :=
    { toFun := F
      invFun := G
      left_inv := fun q => by
        simp only [F, G, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
      right_inv := fun q => by
        simp only [F, G, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
      continuous_toFun := hFc
      continuous_invFun := hGc }
  refine ⟨Ξ, fun q => rfl, ?_, ?_, ?_⟩
  · intro p
    show ((Hs 0).symm (A p), (0 : unitInterval)) = (A p, 0)
    congr 1
    apply Subtype.ext
    show (H.H ((0 : unitInterval) : ℝ)).symm (A p) = A p
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, h0]; rfl
  · intro p
    show ((Hs 1).symm (A p), (1 : unitInterval)) = ((G1 s (kW0 s) (hRegion s)).symm p, 1)
    congr 1
    apply Subtype.ext
    show (H.H ((1 : unitInterval) : ℝ)).symm (A p) = _
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, h1, Homeomorph.symm_apply_eq, extS_apply_mem _ _
      ((G1 s (kW0 s) (hRegion s)).symm p).2]
    show (A p : Tor) = ((mono s (kW0 s) (hRegion s)) ((G1 s (kW0 s) (hRegion s)).symm p) : Tor)
    unfold mono
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · intro p hp t
    show ((Hs t).symm (A p), t) = (A p, t)
    congr 1
    apply Subtype.ext
    show (H.H t).symm (A p) = A p
    rw [Homeomorph.symm_apply_eq, hfix t _ hp]

end Poincare4D.ActualBoundaryPsi
