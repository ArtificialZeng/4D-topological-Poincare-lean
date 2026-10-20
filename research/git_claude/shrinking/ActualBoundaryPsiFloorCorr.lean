import ActualBoundaryPsiFullChart

/-!
# E2.7r: the floor of the source window is `A⁻¹ ∘ Θ`

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SOURCE-CHART-DESIGN.md` window bookkeeping. Let
`A = Achart kW h : Page ≃ₜ torSurf` (receipt 78), and let `Θ` be the floor-surface chart (receipt 65). The window
column bottoms over `A⁻¹ ∘ Θ` are exactly the actual E1 floor points.

* **`floor_page`**, on the pants part. Over `A⁻¹ (floorChart q)`, `q ∈ floorPage`, the column bottom is the E1 big slab
  point `slabPoint Λ_n θF q` of the normalized pants map. This uses `Achart_lamN`, `lnInv_levelNormal` and receipt 60
  `windowCol_zero_kept`.
* **`floor_band`**, on the band. Over `A⁻¹ (bandChart (bandPar (u, z)))`, the column bottom is the source coface
  `smallSourceCoface (u, z)`, for `u` in the floor band range.
  * The shear `W⁻¹` removes exactly the forced height `ν_C u/π` (`Gsh_band`, receipt 70 `bandChart_bandPar`).
  * So `A⁻¹` lands on the band point `pageChart (loopOf z, ρ cos u)`.
  * There receipt 67 `windowCol_zero_coface` applies.

Not claimed: the ceiling correspondence; the isotopy from `A` to the ceiling chart; the window map; E2.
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
open TorusCore (π Tor)

variable (s : Bool) (kW : ℤ) (h : HRegion s)

/-! ### The shear on the band -/

/-- **The shear profile is the forced band height on the whole band.** -/
theorem Gsh_band {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) :
    Gsh s kW x = nuC s * (2 * Real.pi - TorusCore.bandXinv x) / Real.pi := by
  rcases lt_or_eq_of_le h2 with h2 | h2
  · rw [Gsh_eq s kW (by linarith) h2, G0_band s kW h1]
  · subst h2
    have e1 : Gsh s kW (3 / 4) = gB3 s := by
      rw [show (3 / 4 : ℝ) = -1 / 4 + 1 by norm_num, Gsh_add_one, Gsh_eq s kW le_rfl (by norm_num), G0_neg_quarter]
      ring
    have e2 := G0_band s kW (x := 3 / 4) (by norm_num)
    rw [G0_three_quarter] at e2
    rw [e1, e2]

theorem bandXinv_bandX (σ : ℝ) : TorusCore.bandXinv (TorusCore.bandX σ) = σ := by
  have h := TorusCore.sI_lt_sIII
  unfold TorusCore.bandX TorusCore.bandXinv
  field_simp
  ring

theorem bandX_mem {u : ℝ} (h1 : vR thF ≤ u) (h2 : u ≤ Real.pi - vL thF) :
    1 / 4 ≤ TorusCore.bandX (2 * Real.pi - u) ∧ TorusCore.bandX (2 * Real.pi - u) ≤ 3 / 4 := by
  obtain ⟨h1', h2'⟩ := band_range_iff.mp ⟨h1, h2⟩
  have h := TorusCore.sI_lt_sIII
  have hd : 0 < TorusCore.sIII - TorusCore.sI := by linarith
  unfold TorusCore.bandX
  constructor
  · have : 0 ≤ (2 * Real.pi - u - TorusCore.sI) / (TorusCore.sIII - TorusCore.sI) := div_nonneg (by linarith) hd.le
    linarith
  · have : (2 * Real.pi - u - TorusCore.sI) / (TorusCore.sIII - TorusCore.sI) ≤ 1 := by
      rw [div_le_one hd]; linarith
    linarith

/-! ### The band -/

/-- **The full chart of the band page point of the source coface is the forced band chart value.** -/
theorem Achart_band_value {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) {u : ℝ} (h1 : vR thF ≤ u)
    (h2 : u ≤ Real.pi - vL thF) :
    (Achart s kW h (pageChart s (loopOf z hz, bandStrip s u)) : Tor) =
      TorusCore.bandChart (xor s true) (bandPar s z u) := by
  obtain ⟨t, ht0, ht1, hte⟩ := lift_rep (loopOf z hz)
  obtain ⟨hX1, hX2⟩ := bandX_mem h1 h2
  have hB : (⟨TorusCore.bandX (2 * Real.pi - u), t⟩ : ℂ) ∈ Bstrip := ⟨hX1, hX2, ht0, ht1.le⟩
  rw [Achart_eq s kW h (x := ⟨π ⟨TorusCore.bandX (2 * Real.pi - u), t⟩, _, Or.inr hB, rfl⟩) ?_]
  · rw [Wsh_π, bandChart_bandPar s hz u]
    have hg : Gsh s kW (⟨TorusCore.bandX (2 * Real.pi - u), t⟩ : ℂ).re = nuC s * u / Real.pi := by
      show Gsh s kW (TorusCore.bandX (2 * Real.pi - u)) = _
      rw [Gsh_band s kW hX1 hX2, bandXinv_bandX]; ring
    rw [hg, ← hte]
    unfold TorusCore.π
    refine Prod.ext ?_ ?_
    · simp
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one]
      rw [add_zero]; exact AddCircle.coe_add (p := (1 : ℝ)) _ _
  · rw [Afull_π s h (Or.inr hB), gF_B s h hB]
    unfold bandLift bandPiece
    congr 1
    refine Prod.ext hte (Subtype.ext ?_)
    show xOfX s (clampBand (TorusCore.bandX (2 * Real.pi - u))) = rho s * Real.cos u
    rw [clampBand_val hX1 hX2]
    unfold xOfX
    rw [bandXinv_bandX, show 2 * Real.pi - (2 * Real.pi - u) = u by ring]

theorem Achart_symm_band {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) {u : ℝ} (h1 : vR thF ≤ u)
    (h2 : u ≤ Real.pi - vL thF) (hm : TorusCore.bandChart (xor s true) (bandPar s z u) ∈ TorusCore.torSurf) :
    (Achart s kW h).symm ⟨_, hm⟩ = pageChart s (loopOf z hz, bandStrip s u) := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext (Achart_band_value s kW h hz h1 h2).symm

/-- **The floor on the band.** The column bottom over `A⁻¹` of the forced band chart value is the source coface. -/
theorem floor_band {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) {u : ℝ} (h1 : vR thF ≤ u)
    (h2 : u ≤ Real.pi - vL thF) (hm : TorusCore.bandChart (xor s true) (bandPar s z u) ∈ TorusCore.torSurf) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((windowCol s ((Achart s kW h).symm ⟨_, hm⟩, 0) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
          GlobalSelfPlumbing.Space s) =
      ((smallSourceCoface s (((u : ℝ) : Real.Angle), z) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) := by
  rw [Achart_symm_band s kW h hz h1 h2 hm]
  exact windowCol_zero_coface s z hz h1 h2

/-! ### The pants part -/

theorem Achart_symm_page {q : ℂ} (hq : q ∈ TorusCore.floorPage) (hm : TorusCore.floorChart q ∈ TorusCore.torSurf) :
    (Achart s kW h).symm ⟨_, hm⟩ = pageStr s thF (lamN s kW h (levelNormal s thF q)) := by
  have hq' : levelNormal s TorusCore.thF' q ∈ refPants := levelNormal_mem s (by rwa [← floorPage_eq_refPants])
  have hA := Achart_lamN s kW h hq'
  rw [lnInv_levelNormal] at hA
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext hA.symm

/-- **The floor on the pants part.** The column bottom over `A⁻¹ (floorChart q)` is the E1 big slab point of the
normalized pants map at the floor level. -/
theorem floor_page {q : ℂ} (hq : q ∈ TorusCore.floorPage) (hm : TorusCore.floorChart q ∈ TorusCore.torSurf) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((windowCol s ((Achart s kW h).symm ⟨_, hm⟩, 0) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
          GlobalSelfPlumbing.Space s) =
      slabPoint s (lamNMap s kW h) thF q := by
  have hq' : levelNormal s TorusCore.thF' q ∈ refPants := levelNormal_mem s (by rwa [← floorPage_eq_refPants])
  have hk : lamN s kW h (levelNormal s thF q) ∈ keptPage s := (lamNMap s kW h).mem_kept _ hq'
  rw [Achart_symm_page s kW h hq hm, windowCol_zero_kept s hk]
  rfl

end Poincare4D.ActualBoundaryPsi
