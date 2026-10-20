import ActualBoundaryPsiSigmaSurf

/-!
# E2.8d: the ceiling chart `G₁` of the window, and the monodromy `A ∘ G₁`

Same task (CL-ACTUAL-BOUNDARY-PSI). The target window product (Codex scope, contract `TargetWindowProduct`) has ceiling
`Φ (m, 1) = windowR (Θ⁻¹ (ρ m))`, with `ρ = qrotTor (xor s true)` on `torSurf`. The source window column top over `p` is
the ceiling over `τ p` (receipt 60).

* **`G1 : torSurf ≃ₜ Page`**, `G1 = τ⁻¹ ∘ pageStr θC ∘ pageStr θF⁻¹ ∘ A⁻¹ ∘ Σ'_tor ∘ ρ`.
* **`ceil_page`**: if `ρ m = floorChart q` (`q ∈ floorPage`), the column top over `G1 m` is the E1 big slab point
  `slabPoint Λ_n θC (Rq q)` at the ceiling level. Here `Rq q = baseConj s i · q` is the base of `windowR (thF', q)`.
  This uses `sigmaTor_page`, `Achart_symm_page`, receipt 67 `levelNormal_sigmaPage` and receipt 60
  `windowCol_one_kept`.
* **`ceil_band`**: if `ρ m = bandChart c (σ, ζ)`, the column top over `G1 m` is the source coface
  `smallSourceCoface (σ + 3/8, zC)` at the ceiling coface angle, where `gaugeNormal s zC = e^{2i(σ + 3/8)} ζ`.
  * `Σ'_tor` gives the band point `(σF σ, e^{i rotσ σ} ζ)`.
  * `A⁻¹` gives the band page point of angle `2π - σF σ`.
  * The stretch `pageStr θC ∘ pageStr θF⁻¹` is `aff⁻¹` on the band (`cos_σF`). It lands on `ρ cos (σ + 3/8)`.
  * There receipt 67 `windowCol_one_coface` applies.
* `mono = G1.trans A : torSurf ≃ₜ torSurf`, the window monodromy `A ∘ G1`.

Not claimed: that `mono` is isotopic to the identity rel the corner circle (the E2 mapping-class equation), the window
map, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge
open TorusCore (sI sIII Bpar bconj bandPt floorPage pagePart floorSurf thF' torSurf floorSurfHomeo floorChart
  bandChart π Tor)

variable (s : Bool) (kW : ℤ) (h : HRegion s)

/-! ### The quarter rotation on the model surface -/

/-- `ρ = qrotTor (xor s true)` on `torSurf`. -/
def rhoHomeo : torSurf ≃ₜ torSurf :=
  ((TorusCore.qrotTor (xor s true)).image torSurf).trans (Homeomorph.setCongr (TorusCore.qrotTor_torSurf _))

theorem rhoHomeo_apply (m : torSurf) : (rhoHomeo s m : Tor) = TorusCore.qrotTor (xor s true) m := rfl

/-! ### The ceiling chart -/

/-- **The ceiling chart** `G₁ = τ⁻¹ ∘ pageStr θC ∘ pageStr θF⁻¹ ∘ A⁻¹ ∘ Σ'_tor ∘ ρ`. -/
def G1 : torSurf ≃ₜ Page s :=
  (rhoHomeo s).trans ((sigmaTor s).trans ((Achart s kW h).symm.trans ((pageStrHomeo s thF_mem).symm.trans
    ((pageStrHomeo s thC_mem).trans (pageTauHomeo s).symm))))

theorem pageTau_G1 (m : torSurf) :
    pageTau s (G1 s kW h m) = pageStr s thC ((pageStrHomeo s thF_mem).symm ((Achart s kW h).symm (sigmaTor s (rhoHomeo s m)))) := by
  unfold G1
  simp only [Homeomorph.trans_apply]
  rw [← pageTauHomeo_apply, Homeomorph.apply_symm_apply, pageStrHomeo_apply]

/-- **The window monodromy** `A ∘ G₁`. -/
def mono : torSurf ≃ₜ torSurf := (G1 s kW h).trans (Achart s kW h)

/-! ### The ceiling on the pants part -/

theorem Rq_eq (q : ℂ) : Rq s q = bconj (xor s true) Complex.I * q := rfl

/-- **The ceiling on the pants part.** -/
theorem ceil_page {m : torSurf} {q : ℂ} (hq : q ∈ floorPage) (hm : (rhoHomeo s m : Tor) = floorChart q) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((windowCol s (G1 s kW h m, 1) : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      slabPoint s (lamNMap s kW h) thC (Rq s q) := by
  have hsq := sigmaPage_mem s hq
  have hm1 : floorChart q ∈ torSurf := hm ▸ (rhoHomeo s m).2
  have hm2 : floorChart (sigmaPage s q) ∈ torSurf := by
    have h1 : floorChart (sigmaPage s q) ∈ floorChart '' floorPage := ⟨_, hsq, rfl⟩
    rw [TorusCore.image_floorChart] at h1
    exact Or.inl h1
  have hρ : rhoHomeo s m = ⟨floorChart q, hm1⟩ := Subtype.ext hm
  have hσ : sigmaTor s (rhoHomeo s m) = ⟨floorChart (sigmaPage s q), hm2⟩ := by
    rw [hρ]; exact Subtype.ext (sigmaTor_page s hq hm1)
  have hA := Achart_symm_page s kW h hsq hm2
  have hq' : levelNormal s TorusCore.thF' (sigmaPage s q) ∈ refPants :=
    levelNormal_mem s (by rwa [← floorPage_eq_refPants])
  have hk : lamN s kW h (levelNormal s thF (sigmaPage s q)) ∈ keptPage s := (lamNMap s kW h).mem_kept _ hq'
  have hτ : pageTau s (G1 s kW h m) = pageStr s thC (lamN s kW h (levelNormal s thF (sigmaPage s q))) := by
    rw [pageTau_G1, hσ, hA]
    congr 1
    rw [Homeomorph.symm_apply_eq, pageStrHomeo_apply]
  rw [windowCol_one_kept s hk hτ]
  have hLN : levelNormal s thF (sigmaPage s q) = levelNormal s thC (Rq s q) := levelNormal_sigmaPage s q
  rw [hLN]
  rfl

/-! ### The ceiling on the band -/

/-- The coface normal parameter with a prescribed gauge normal. -/
def zOf (w : ℂ) (hw : ‖w‖ = 2) : closedBall (0 : ℂ) 2 :=
  ⟨if s then (starRingEnd ℂ) w else w, by
    rw [mem_closedBall_zero_iff]; split_ifs <;> simp [hw]⟩

theorem gaugeNormal_zOf (w : ℂ) (hw : ‖w‖ = 2) : gaugeNormal s (zOf s w hw) = w := by
  unfold gaugeNormal zOf; cases s <;> simp

theorem norm_zOf (w : ℂ) (hw : ‖w‖ = 2) : ‖((zOf s w hw : closedBall (0 : ℂ) 2) : ℂ)‖ = 2 := by
  unfold zOf; cases s <;> simp [hw]

theorem gaugeNormal_injective {z z' : closedBall (0 : ℂ) 2} (h : gaugeNormal s z = gaugeNormal s z') : z = z' := by
  apply Subtype.ext
  unfold gaugeNormal at h
  cases s
  · simpa using h
  · have := congrArg (starRingEnd ℂ) h
    simpa using this

theorem uF_mem {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    vR thF ≤ 2 * Real.pi - σF s σ ∧ 2 * Real.pi - σF s σ ≤ Real.pi - vL thF := by
  obtain ⟨b1, b2⟩ := σF_mem s h1 h2
  rw [sI_eq] at b1; rw [sIII_eq] at b2
  constructor <;> linarith

theorem uC_ceil_mem {σ : ℝ} (h1 : sI ≤ σ) (h2 : σ ≤ sIII) :
    Real.pi - vL thC ≤ σ + 3 / 8 ∧ σ + 3 / 8 ≤ 2 * Real.pi + vR thC := by
  have := sI_add; have := sIII_add
  constructor <;> linarith

/-- The band page point is stretched back by `pageStr θF⁻¹` to the middle of the strip. -/
theorem pageStr_symm_band {ℓ : loopCircle} {u : ℝ} (h1 : vR thF ≤ u) (h2 : u ≤ Real.pi - vL thF) :
    ∃ x₀ : Strip s, |(x₀ : ℝ)| ≤ rho s ∧ levelStr s thF x₀ = rho s * Real.cos u ∧
      (pageStrHomeo s thF_mem).symm (pageChart s (ℓ, bandStrip s u)) = pageChart s (ℓ, x₀) := by
  have hρ := rho_pos s
  have hb1 : eL s thF ≤ rho s * Real.cos u := by
    have : Real.cos (Real.pi - vL thF) ≤ Real.cos u :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [vR_thF_mem.1]) (by linarith [vL_thF_mem.1]) h2
    rw [Real.cos_pi_sub] at this
    unfold eL; nlinarith
  have hb2 : rho s * Real.cos u ≤ eR s thF := by
    have : Real.cos u ≤ Real.cos (vR thF) :=
      Real.cos_le_cos_of_nonneg_of_le_pi vR_thF_mem.1 (by linarith [vL_thF_mem.1]) h1
    unfold eR; nlinarith
  have hiv := intermediate_value_Icc (show -rho s ≤ rho s by linarith) (continuous_levelStr_θ s thF).continuousOn
  rw [levelStr_neg_rho, levelStr_rho] at hiv
  obtain ⟨x₀, hx₀, hx₀e⟩ := hiv ⟨hb1, hb2⟩
  have hxs : x₀ ∈ Strip s := ⟨by unfold rhoTwo; linarith [hx₀.1], by unfold rhoTwo; linarith [hx₀.2]⟩
  refine ⟨⟨x₀, hxs⟩, abs_le.mpr hx₀, hx₀e, ?_⟩
  rw [Homeomorph.symm_apply_eq, pageStrHomeo_apply, pageStr_chart]
  congr 2
  exact Subtype.ext hx₀e.symm

/-- **The ceiling on the band.** -/
theorem ceil_band {m : torSurf} {p : ℝ × ℂ} (hp : p ∈ Bpar) (hm : (rhoHomeo s m : Tor) = bandChart (xor s true) p)
    {zC : closedBall (0 : ℂ) 2}
    (hgz : gaugeNormal s zC = Complex.exp (((2 * (p.1 + 3 / 8) : ℝ) : ℂ) * Complex.I) * p.2) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((windowCol s (G1 s kW h m, 1) : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      ((smallSourceCoface s ((((p.1 + 3 / 8 : ℝ)) : Real.Angle), zC) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  set uF := 2 * Real.pi - σF s p.1 with huF
  obtain ⟨hu1, hu2⟩ := uF_mem s hp1 hp2
  -- the floor band point of `Σ'_tor (ρ m)`, as a coface parameter
  have hw : ‖Complex.exp (((2 * uF : ℝ) : ℂ) * Complex.I) * (Complex.exp ((rotσ s p.1 : ℂ) * Complex.I) * p.2)‖ = 2 := by
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, hp3]
  set zF := zOf s _ hw with hzF
  have hzF2 : ‖(zF : ℂ)‖ = 2 := norm_zOf s _ hw
  have hband : sigmaBand s p = bandPar s zF uF := by
    unfold bandPar sigmaBand
    rw [hzF, gaugeNormal_zOf, ← mul_assoc, ← Complex.exp_add,
      show (((-2) * uF : ℝ) : ℂ) * Complex.I + ((2 * uF : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero, one_mul]
    exact Prod.ext (by rw [huF]; ring) rfl
  have hmem : p ∈ Bpar := ⟨hp1, hp2, hp3⟩
  have hm1 : bandChart (xor s true) p ∈ torSurf := hm ▸ (rhoHomeo s m).2
  have hm2 : bandChart (xor s true) (sigmaBand s p) ∈ torSurf := by
    have h1 : bandChart (xor s true) (sigmaBand s p) ∈ bandChart (xor s true) '' Bpar :=
      ⟨_, sigmaBand_mem s hmem, rfl⟩
    rw [TorusCore.image_bandChart] at h1
    exact Or.inr h1
  have hσ : sigmaTor s (rhoHomeo s m) = ⟨bandChart (xor s true) (sigmaBand s p), hm2⟩ := by
    have hρ : rhoHomeo s m = ⟨bandChart (xor s true) p, hm1⟩ := Subtype.ext hm
    rw [hρ]; exact Subtype.ext (sigmaTor_band s hmem hm1)
  have hm3 : bandChart (xor s true) (bandPar s zF uF) ∈ torSurf := hband ▸ hm2
  have hA : (Achart s kW h).symm ⟨bandChart (xor s true) (sigmaBand s p), hm2⟩ =
      pageChart s (loopOf zF hzF2, bandStrip s uF) := by
    have he : (⟨bandChart (xor s true) (sigmaBand s p), hm2⟩ : torSurf) =
        ⟨bandChart (xor s true) (bandPar s zF uF), hm3⟩ := Subtype.ext (congrArg (bandChart (xor s true)) hband)
    rw [he]; exact Achart_symm_band s kW h hzF2 hu1 hu2 hm3
  obtain ⟨x₀, hx₀, hx₀e, hx₀s⟩ := pageStr_symm_band s (ℓ := loopOf zF hzF2) hu1 hu2
  -- the ceiling stretch lands on the ceiling coface angle
  have hC : levelStr s thC x₀ = rho s * Real.cos (p.1 + 3 / 8) := by
    apply (aff_strictMono s).injective
    rw [aff_levelStr s hx₀, hx₀e]
    have := cos_σF s hp1 hp2
    rw [← huF] at this
    rw [this]; rfl
  have hτ : pageTau s (G1 s kW h m) = pageChart s (loopOf zF hzF2, bandStrip s (p.1 + 3 / 8)) := by
    rw [pageTau_G1, hσ, hA, hx₀s, pageStr_chart]
    congr 2
    exact Subtype.ext hC
  obtain ⟨hc1, hc2⟩ := uC_ceil_mem hp1 hp2
  rw [windowCol_one_coface s zF hzF2 hc1 hc2 hτ]
  have hz : zF = zC := by
    apply gaugeNormal_injective s
    rw [hzF, gaugeNormal_zOf, hgz, ← mul_assoc, ← Complex.exp_add]
    congr 1
    have hrot : (2 * uF : ℝ) + rotσ s p.1 = 2 * (p.1 + 3 / 8) + 2 * (2 * Real.pi) := by
      rw [huF]; unfold rotσ; ring
    rw [show ((2 * uF : ℝ) : ℂ) * Complex.I + (rotσ s p.1 : ℂ) * Complex.I =
      (((2 * uF : ℝ) + rotσ s p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, hrot]
    rw [show (((2 * (p.1 + 3 / 8) + 2 * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I =
      (((2 * (p.1 + 3 / 8) : ℝ)) : ℂ) * Complex.I + ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hz]

end Poincare4D.ActualBoundaryPsi
