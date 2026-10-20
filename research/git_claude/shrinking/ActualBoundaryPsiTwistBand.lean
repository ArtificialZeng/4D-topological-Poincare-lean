import ActualBoundaryPsiTwistConj

/-!
# E2.9d: the full chart on the twist band is a product, with one circle chart `e`

Same task (CL-ACTUAL-BOUNDARY-PSI), toward `A τ_a A⁻¹`. Use the actual Hopf region `hRegion s` (receipt 77).
The twist band is the torus height range `[Ylo, Yhi]` of the Hopf heights `[σ₁, σ₂]`.

* `hRegion_f_up`: above the level `ρ`, the Hopf region of each sign is the explicit chart `hChartInv`.
* **`chart_band`**: on the twist band, `AfullHomeo (π (X, Y)) = annulusPage (sigA (2Y), Ec X)`, with ONE angle chart
  `Ec`, independent of `Y`.
  * On the kept part `Ec X = strAng (e^{i kHinv X})`, by `pageStr_annulus`.
  * On the band `Ec X = e^{i(π/2 + xOfX X / 2)}`, by `pageChart_eq_annulus`.
* `Elift`: an explicit lift of `Ec`. It is continuous and strictly increasing on `[-1/4, 3/4]`, and it gains exactly `2π`
  over the period (`Elift_end`).
* **`eHom : AddCircle 1 ≃ₜ Circle`**: the descended angle chart, an orientation-preserving circle homeomorphism.

Not claimed: the conjugate of `τ_a`, its isotopy to the standard twist, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal
open TorusCore (π Tor torSurf)

variable (s : Bool)

/-! ### The Hopf region above the level `ρ` -/

theorem hRegion_f_up {w : ℂ} (hw : w.im ≤ ellH s (rho s)) : (hRegion s).f w = hChartInv s (w.re, w.im) := by
  cases s
  · rfl
  · exact hTrue_up hw

/-! ### The twist band -/

theorem ellH_strictAnti : StrictAnti (ellH s) := by
  intro a b hab
  have hg := gap_pos; have hp := Real.pi_pos
  unfold ellH
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : a / gap < b / gap := div_lt_div_of_pos_right hab hg
    linarith
  · simp only [↓reduceIte]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem sigA_strictAnti : StrictAnti (sigA s) := by
  intro a b hab
  have hg := gap_pos; have hp := Real.pi_pos
  unfold sigA
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith
  · simp only [↓reduceIte]; nlinarith

/-- The torus heights of the twist band. -/
def Ylo : ℝ := ellH s (sig2 s)
def Yhi : ℝ := ellH s (sig1 s)

theorem Ylo_lt_Yhi : Ylo s < Yhi s := ellH_strictAnti s (sig1_lt_sig2 s)

theorem sig_of_band {Y : ℝ} (h1 : Ylo s ≤ Y) (h2 : Y ≤ Yhi s) :
    sig1 s ≤ sigA s (2 * Y) ∧ sigA s (2 * Y) ≤ sig2 s := by
  constructor
  · rw [← sigA_two_ellH s (sig1 s)]
    exact (sigA_strictAnti s).antitone (by unfold Yhi at h2; linarith)
  · rw [← sigA_two_ellH s (sig2 s)]
    exact (sigA_strictAnti s).antitone (by unfold Ylo at h1; linarith)

theorem band_sigma_bounds {Y : ℝ} (h1 : Ylo s ≤ Y) (h2 : Y ≤ Yhi s) :
    rho s < sigA s (2 * Y) ∧ sigA s (2 * Y) < gap := by
  obtain ⟨b1, b2⟩ := sig_of_band s h1 h2
  exact ⟨lt_of_lt_of_le (rho_lt_sig1 s) b1, lt_of_le_of_lt b2 (by linarith [sig2_lt_half_gap s, gap_pos])⟩

theorem band_sigma_mem {Y : ℝ} (h1 : Ylo s ≤ Y) (h2 : Y ≤ Yhi s) : sigA s (2 * Y) ∈ Icc (-gap) gap := by
  obtain ⟨b1, b2⟩ := band_sigma_bounds s h1 h2
  exact ⟨by linarith [rho_pos s], b2.le⟩

theorem Ylo_pos : 0 < Ylo s := by
  unfold Ylo
  have : ellH s gap < ellH s (sig2 s) := ellH_strictAnti s (by linarith [sig2_lt_half_gap s, gap_pos])
  have h0 : ellH s gap = 0 := by
    unfold ellH; cases s <;> simp [gap_pos.ne']
  linarith

theorem Yhi_lt_level : Yhi s < ellH s (rho s) := ellH_strictAnti s (rho_lt_sig1 s)

theorem level_le_half : ellH s (rho s) ≤ 1 / 2 := by
  have hρ := rho_pos s; have hg := gap_pos; have hp := Real.pi_pos
  unfold ellH
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : 0 ≤ rho false / gap := div_nonneg hρ.le hg.le
    linarith
  · simp only [↓reduceIte]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The angle chart of the twist band -/

/-- **The angle chart of the twist band.** -/
def Ec (X : ℝ) : Circle :=
  if X ≤ 1 / 4 then strAng s (Circle.exp (kHinv s X)) else Circle.exp (Real.pi / 2 + xOfX s X / 2)

/-- **On the twist band the full chart is a product with one angle chart.** -/
theorem chart_band {X Y : ℝ} (hX1 : -1 / 4 ≤ X) (hX2 : X ≤ 3 / 4) (hY1 : Ylo s ≤ Y) (hY2 : Y ≤ Yhi s)
    (hw : (⟨X, Y⟩ : ℂ) ∈ Kfull) :
    AfullHomeo s (hRegion s) ⟨π ⟨X, Y⟩, ⟨X, Y⟩, hw, rfl⟩ =
      annulusPage s (⟨sigA s (2 * Y), band_sigma_mem s hY1 hY2⟩, Ec s X) := by
  have hY0 : 0 ≤ Y := by linarith [Ylo_pos s]
  have hYh : Y ≤ ellH s (rho s) := by linarith [Yhi_lt_level s]
  have hYh' : Y ≤ 1 / 2 := by linarith [level_le_half s]
  obtain ⟨hσ1, hσ2⟩ := band_sigma_bounds s hY1 hY2
  by_cases hX : X ≤ 1 / 4
  · have hK : (⟨X, Y⟩ : ℂ) ∈ Kpage := Or.inl ⟨hX1, hX, hY0, hYh'⟩
    have e1 := AfullHomeo_kept s (hRegion s) hK
    rw [show (⟨π ⟨X, Y⟩, ⟨X, Y⟩, hw, rfl⟩ : π '' Kfull) = ⟨π ⟨X, Y⟩, ⟨X, Y⟩, Or.inl hK, rfl⟩ from rfl, e1,
      gK_H s _ (show (⟨X, Y⟩ : ℂ) ∈ Hrect from ⟨hX1, hX, hY0, hYh'⟩), hRegion_f_up s (show (⟨X, Y⟩ : ℂ).im ≤ _ from hYh)]
    unfold hChartInv
    have hsig : sigY s Y = ⟨sigA s (2 * Y), band_sigma_mem s hY1 hY2⟩ :=
      Subtype.ext (sigY_val s (band_sigma_mem s hY1 hY2))
    rw [show ((⟨X, Y⟩ : ℂ).re, (⟨X, Y⟩ : ℂ).im) = (X, Y) from rfl]
    simp only
    rw [hsig, pageStr_annulus s hσ1 hσ2]
    unfold Ec
    rw [ite_eq_left hX]
  · have hB : (⟨X, Y⟩ : ℂ) ∈ Bstrip := ⟨(not_le.mp hX).le, hX2, hY0, by linarith⟩
    have e1 := AfullHomeo_band s (hRegion s) hB
    rw [show (⟨π ⟨X, Y⟩, ⟨X, Y⟩, hw, rfl⟩ : π '' Kfull) = ⟨π ⟨X, Y⟩, ⟨X, Y⟩, Or.inr hB, rfl⟩ from rfl, e1]
    unfold bandLift bandPiece
    have hl : ((((⟨X, Y⟩ : ℂ).im : ℝ)) : loopCircle) = (((ellH s (sigA s (2 * Y)) : ℝ)) : loopCircle) := by
      rw [ellH_sigA]; congr 1; show Y = 2 * Y / 2; ring
    rw [hl, pageChart_eq_annulus s hσ1 hσ2]
    unfold Ec
    rw [ite_eq_right hX]
    show annulusPage s (_, Circle.exp (Real.pi / 2 + xOfX s (clampBand X : ℝ) / 2)) = _
    rw [clampBand_val (not_le.mp hX).le hX2]

/-! ### An explicit lift of the angle chart -/

/-- The lift of the floor stretch on the kept meridian arc. -/
def Φa (β : ℝ) : ℝ :=
  if β ≤ 3 * Real.pi / 2 then Real.pi / 2 + levelStr s thF (2 * (β - Real.pi / 2)) / 2
  else 5 * Real.pi / 2 + levelStr s thF (2 * (β - 5 * Real.pi / 2)) / 2

/-- **The lift of the angle chart.** -/
def Elift (X : ℝ) : ℝ := if X ≤ 1 / 4 then Φa s (kHinv s X) else 5 * Real.pi / 2 + xOfX s X / 2

theorem rhoOne_le_two_rho : rhoOne s ≤ 2 * rho s := by have := rhoOne_sub_rho s; have := rho_pos s; linarith

/-- An angle `π/2 + γ` with `ρ ≤ |γ| ≤ π` is not a strip angle. -/
theorem not_strip_angle {γ : ℝ} (h1 : rho s ≤ |γ|) (h2 : |γ| ≤ Real.pi) :
    ¬∃ x : Strip s, Circle.exp (Real.pi / 2 + γ) = Circle.exp (Real.pi / 2 + (x : ℝ) / 2) := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hx
  have hxs := x.2
  have hρ := rho_lt_eighth s; have hρ0 := rho_pos s; have hπ := Real.two_le_pi
  have hxs' : |(x : ℝ) / 2| < rho s := by
    rw [abs_lt]; constructor <;> linarith [hxs.1, hxs.2]
  have hd : γ - (x : ℝ) / 2 = (n : ℝ) * (2 * Real.pi) := by linarith
  have hn0 : n = 0 := by
    have hb : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hd]
      calc |γ - (x : ℝ) / 2| ≤ |γ| + |(x : ℝ) / 2| := abs_sub _ _
        _ < 2 * Real.pi := by linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hb
    have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have h2 : |n| < 1 := by exact_mod_cast this
    have h3 := abs_lt.mp h2
    omega
  subst hn0
  simp only [Int.cast_zero, zero_mul] at hd
  have : γ = (x : ℝ) / 2 := by linarith
  rw [this] at h1
  linarith

/-- The strip angle `π/2 + γ`, `|γ| < ρ`, is stretched by `levelStr θF`. -/
theorem strAng_exp {γ : ℝ} (h2 : |γ| ≤ Real.pi) :
    strAng s (Circle.exp (Real.pi / 2 + γ)) = Circle.exp (Real.pi / 2 + levelStr s thF (2 * γ) / 2) := by
  by_cases hγ : |γ| < rho s
  · have hx : 2 * γ ∈ Strip s := by
      have := abs_lt.mp hγ
      show 2 * γ ∈ Ioo (-rhoTwo s) (rhoTwo s)
      unfold rhoTwo; constructor <;> linarith
    have := strAng_strip s ⟨2 * γ, hx⟩
    simp only at this
    rw [show Real.pi / 2 + γ = Real.pi / 2 + 2 * γ / 2 by ring, this]
  · rw [strAng_of_not s (not_strip_angle s (not_lt.mp hγ) h2)]
    rw [levelStr_of_abs_ge s thF (by rw [abs_mul, abs_two]; linarith [not_lt.mp hγ, rhoOne_le_two_rho s])]
    congr 1; ring

theorem exp_Φa {β : ℝ} (h1 : Real.pi / 2 + rho s / 2 ≤ β) (h2 : β ≤ 5 * Real.pi / 2 - rho s / 2) :
    Circle.exp (Φa s β) = strAng s (Circle.exp β) := by
  have hρ := rho_pos s; have hπ := Real.two_le_pi
  unfold Φa
  split_ifs with h
  · have hγ : |β - Real.pi / 2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
    have hb : Circle.exp β = Circle.exp (Real.pi / 2 + (β - Real.pi / 2)) := by congr 1; ring
    rw [hb, strAng_exp s hγ]
  · have hγ : |β - 5 * Real.pi / 2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith
    have he : Circle.exp β = Circle.exp (Real.pi / 2 + (β - 5 * Real.pi / 2)) := by
      rw [show β = Real.pi / 2 + (β - 5 * Real.pi / 2) + 2 * Real.pi by ring, Circle.exp_add_two_pi]
      congr 1; ring
    rw [he, strAng_exp s hγ, show 5 * Real.pi / 2 + levelStr s thF (2 * (β - 5 * Real.pi / 2)) / 2 =
      Real.pi / 2 + levelStr s thF (2 * (β - 5 * Real.pi / 2)) / 2 + 2 * Real.pi by ring, Circle.exp_add_two_pi]

theorem exp_Elift {X : ℝ} (hX1 : -1 / 4 ≤ X) : Circle.exp (Elift s X) = Ec s X := by
  unfold Elift Ec
  split_ifs with h
  · exact exp_Φa s (kHinv_mem s ⟨hX1, h⟩).1 (kHinv_mem s ⟨hX1, h⟩).2
  · rw [show 5 * Real.pi / 2 + xOfX s X / 2 = Real.pi / 2 + xOfX s X / 2 + 2 * Real.pi by ring, Circle.exp_add_two_pi]

theorem Φa_strictMonoOn : StrictMonoOn (Φa s) (Icc (Real.pi / 2 + rho s / 2) (5 * Real.pi / 2 - rho s / 2)) := by
  have hm := levelStr_strictMono s thF_mem
  have hπ := Real.two_le_pi; have hρ := rho_lt_eighth s
  have h1 : StrictMonoOn (Φa s) (Icc (Real.pi / 2 + rho s / 2) (3 * Real.pi / 2)) := by
    intro x hx y hy hxy
    unfold Φa; rw [ite_eq_left hx.2, ite_eq_left hy.2]
    have := hm (show 2 * (x - Real.pi / 2) < 2 * (y - Real.pi / 2) by linarith)
    linarith
  have h2 : StrictMonoOn (Φa s) (Icc (3 * Real.pi / 2) (5 * Real.pi / 2 - rho s / 2)) := by
    intro x hx y hy hxy
    have hy' : ¬ y ≤ 3 * Real.pi / 2 := by linarith [hx.1]
    have hm' := hm (show 2 * (x - 5 * Real.pi / 2) < 2 * (y - 5 * Real.pi / 2) by linarith)
    unfold Φa
    rw [ite_eq_right hy']
    split_ifs with hx'
    · have hx3 : x = 3 * Real.pi / 2 := le_antisymm hx' hx.1
      subst hx3
      rw [levelStr_of_ge s thF (by linarith [rhoOne_le_two_rho s, rho_pos s] : rhoOne s ≤ 2 * (3 * Real.pi / 2 - Real.pi / 2))]
      rw [levelStr_of_le s thF (by linarith [rhoOne_le_two_rho s, rho_pos s] :
        2 * (3 * Real.pi / 2 - 5 * Real.pi / 2) ≤ -rhoOne s)] at hm'
      linarith
    · linarith
  have hu := h1.union h2 ⟨⟨by linarith [rho_pos s], le_rfl⟩, fun _ hx => hx.2⟩ ⟨⟨le_rfl, by linarith⟩, fun _ hx => hx.1⟩
  rwa [Icc_union_Icc_eq_Icc (by linarith [rho_pos s]) (by linarith)] at hu

theorem Elift_quarter : Elift s (1 / 4) = 5 * Real.pi / 2 + eL s thF / 2 := by
  have hπ := Real.two_le_pi; have hρ := rho_lt_eighth s
  unfold Elift Φa
  rw [ite_eq_left le_rfl, kHinv_right, ite_eq_right (by linarith [rho_pos s])]
  rw [show 2 * (5 * Real.pi / 2 - rho s / 2 - 5 * Real.pi / 2) = -rho s by ring, levelStr_neg_rho]

theorem Elift_neg_quarter : Elift s (-1 / 4) = Real.pi / 2 + eR s thF / 2 := by
  have hπ := Real.two_le_pi; have hρ := rho_lt_eighth s
  unfold Elift Φa
  rw [ite_eq_left (by norm_num), kHinv_left, ite_eq_left (by linarith [rho_pos s])]
  rw [show 2 * (Real.pi / 2 + rho s / 2 - Real.pi / 2) = rho s by ring, levelStr_rho]

theorem Elift_three_quarter : Elift s (3 / 4) = 5 * Real.pi / 2 + eR s thF / 2 := by
  unfold Elift; rw [ite_eq_right (by norm_num), xOfX_right]

/-- **The lift gains exactly `2π` over one period.** -/
theorem Elift_end : Elift s (3 / 4) = Elift s (-1 / 4) + 2 * Real.pi := by
  rw [Elift_three_quarter, Elift_neg_quarter]; ring

theorem Elift_strictMonoOn : StrictMonoOn (Elift s) (Icc (-1 / 4) (3 / 4)) := by
  have h1 : StrictMonoOn (Elift s) (Icc (-1 / 4) (1 / 4)) := by
    intro x hx y hy hxy
    unfold Elift; rw [ite_eq_left hx.2, ite_eq_left hy.2]
    exact Φa_strictMonoOn s (kHinv_mem s hx) (kHinv_mem s hy) ((kHinv_strictMonoOn s) hx hy hxy)
  have h2 : StrictMonoOn (Elift s) (Icc (1 / 4) (3 / 4)) := by
    intro x hx y hy hxy
    have hy' : ¬ y ≤ 1 / 4 := by linarith [hx.1]
    have hxm := (xOfX_strictMonoOn s) hx hy hxy
    unfold Elift
    rw [ite_eq_right hy']
    split_ifs with hx'
    · have hx4 : x = 1 / 4 := le_antisymm hx' hx.1
      subst hx4
      have := Elift_quarter s
      unfold Elift at this; rw [ite_eq_left le_rfl] at this
      rw [this, ← xOfX_left]; linarith
    · linarith
  have hu := h1.union h2 ⟨⟨by norm_num, le_rfl⟩, fun _ hx => hx.2⟩ ⟨⟨le_rfl, by norm_num⟩, fun _ hx => hx.1⟩
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu

theorem continuous_Φa : Continuous (Φa s) := by
  have hc := continuous_levelStr_θ s thF
  unfold Φa
  apply Continuous.if_le
  · exact continuous_const.add ((hc.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _)
  · exact continuous_const.add ((hc.comp (continuous_const.mul (continuous_id.sub continuous_const))).div_const _)
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    rw [hx]
    have hπ := Real.two_le_pi; have hρ := rho_lt_eighth s
    rw [levelStr_of_ge s thF (by linarith [rhoOne_le_two_rho s, rho_pos s] : rhoOne s ≤ 2 * (3 * Real.pi / 2 - Real.pi / 2)),
      levelStr_of_le s thF (by linarith [rhoOne_le_two_rho s, rho_pos s] :
        2 * (3 * Real.pi / 2 - 5 * Real.pi / 2) ≤ -rhoOne s)]
    ring

theorem continuousOn_Elift : ContinuousOn (Elift s) (Icc (-1 / 4) (3 / 4)) := by
  have h1 : ContinuousOn (Elift s) (Icc (-1 / 4) (1 / 4)) :=
    ((continuous_Φa s).comp (continuous_kHinv s)).continuousOn.congr (fun x hx => by
      unfold Elift; rw [ite_eq_left hx.2]; rfl)
  have hc : Continuous (fun x : ℝ => 5 * Real.pi / 2 + xOfX s x / 2) :=
    continuous_const.add ((continuous_xOfX s).div_const 2)
  have h2 : ContinuousOn (Elift s) (Icc (1 / 4) (3 / 4)) :=
    hc.continuousOn.congr (fun x hx => by
      unfold Elift
      split_ifs with h
      · have hx4 : x = 1 / 4 := le_antisymm h hx.1
        subst hx4
        have := Elift_quarter s
        unfold Elift at this; rw [ite_eq_left le_rfl] at this
        rw [this]
        show 5 * Real.pi / 2 + eL s thF / 2 = 5 * Real.pi / 2 + xOfX s (1 / 4) / 2
        rw [xOfX_left]
      · rfl)
  have h := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h

/-! ### The descended angle chart -/

/-- The angle chart on the circle `ℝ/ℤ`. -/
def eFun : AddCircle (1 : ℝ) → Circle := AddCircle.liftIco 1 (-1 / 4) (fun X => Circle.exp (Elift s X))

theorem eFun_coe {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X < 3 / 4) : eFun s (X : AddCircle (1 : ℝ)) = Circle.exp (Elift s X) := by
  unfold eFun; rw [AddCircle.liftIco_coe_apply ⟨h1, by linarith⟩]

theorem continuous_eFun : Continuous (eFun s) := by
  unfold eFun
  apply AddCircle.liftIco_continuous
  · show Circle.exp (Elift s (-1 / 4)) = Circle.exp (Elift s (-1 / 4 + 1))
    rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num, Elift_end, Circle.exp_add_two_pi]
  · rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num]
    exact Circle.exp.continuous.comp_continuousOn (continuousOn_Elift s)

theorem Elift_mem {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X < 3 / 4) :
    Elift s (-1 / 4) ≤ Elift s X ∧ Elift s X < Elift s (-1 / 4) + 2 * Real.pi := by
  rw [← Elift_end]
  exact ⟨(Elift_strictMonoOn s).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨h1, h2.le⟩ h1,
    (Elift_strictMonoOn s) ⟨h1, h2.le⟩ ⟨by norm_num, le_rfl⟩ h2⟩

theorem rep_Ico (u : AddCircle (1 : ℝ)) : ∃ X : ℝ, -1 / 4 ≤ X ∧ X < 3 / 4 ∧ (X : AddCircle (1 : ℝ)) = u := by
  obtain ⟨y, hy0, hy1, hye⟩ := lift_rep u
  by_cases hy : y < 3 / 4
  · exact ⟨y, by linarith, hy, hye⟩
  · refine ⟨y - 1, by linarith, by linarith, ?_⟩
    rw [← hye]; exact TorusCore.coe_eq_coe_iff_int.mpr ⟨-1, by push_cast; ring⟩

theorem eFun_injective : Function.Injective (eFun s) := by
  intro u v h
  obtain ⟨X, hX1, hX2, rfl⟩ := rep_Ico u
  obtain ⟨X', hX1', hX2', rfl⟩ := rep_Ico v
  rw [eFun_coe s hX1 hX2, eFun_coe s hX1' hX2'] at h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h
  obtain ⟨a1, a2⟩ := Elift_mem s hX1 hX2
  obtain ⟨b1, b2⟩ := Elift_mem s hX1' hX2'
  have hπ := Real.pi_pos
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have h2 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith
    have h1' : (n : ℝ) < 1 := by nlinarith
    have h2' : (-1 : ℝ) < n := by nlinarith
    have : n < 1 := by exact_mod_cast h1'
    have : -1 < n := by exact_mod_cast h2'
    omega
  subst hn0
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  rw [(Elift_strictMonoOn s).injOn ⟨hX1, hX2.le⟩ ⟨hX1', hX2'.le⟩ hn]

theorem eFun_surjective : Function.Surjective (eFun s) := by
  intro c
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective c
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm := toIcoMod_mem_Ico hp (Elift s (-1 / 4)) θ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, toIcoMod hp (Elift s (-1 / 4)) θ = θ - n * (2 * Real.pi) :=
    ⟨toIcoDiv hp (Elift s (-1 / 4)) θ, by rw [toIcoMod, zsmul_eq_mul]⟩
  have hiv := intermediate_value_Icc (show (-1 / 4 : ℝ) ≤ 3 / 4 by norm_num) (continuousOn_Elift s)
  rw [Elift_end] at hiv
  obtain ⟨X, hX, hXe⟩ := hiv ⟨hm.1, hm.2.le⟩
  have hX2 : X < 3 / 4 := by
    rcases eq_or_lt_of_le hX.2 with h | h
    · exfalso; rw [h, Elift_end] at hXe; linarith [hm.2]
    · exact h
  refine ⟨X, ?_⟩
  rw [eFun_coe s hX.1 hX2, hXe, hn,
    show θ - (n : ℝ) * (2 * Real.pi) = θ + ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Circle.periodic_exp.int_mul (-n) θ

/-- **The angle chart of the twist band as a circle homeomorphism.** -/
def eHom : AddCircle (1 : ℝ) ≃ₜ Circle :=
  (continuous_eFun s).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨eFun_injective s, eFun_surjective s⟩)

theorem eHom_apply (u : AddCircle (1 : ℝ)) : eHom s u = eFun s u := rfl

/-- **The full chart on the twist band, through the circle chart `eHom`.** -/
theorem chart_band' {X Y : ℝ} (hX1 : -1 / 4 ≤ X) (hX2 : X < 3 / 4) (hY1 : Ylo s ≤ Y) (hY2 : Y ≤ Yhi s)
    (hw : (⟨X, Y⟩ : ℂ) ∈ Kfull) :
    AfullHomeo s (hRegion s) ⟨π ⟨X, Y⟩, ⟨X, Y⟩, hw, rfl⟩ =
      annulusPage s (⟨sigA s (2 * Y), band_sigma_mem s hY1 hY2⟩, eHom s (X : AddCircle (1 : ℝ))) := by
  rw [chart_band s hX1 hX2.le hY1 hY2 hw, eHom_apply, eFun_coe s hX1 hX2, exp_Elift s hX1]

end Poincare4D.ActualBoundaryPsi
