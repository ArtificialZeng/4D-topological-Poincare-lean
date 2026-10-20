import ActualBoundaryPsiTwistTorus

/-!
# E2.10a: `Σ'_tor` in column form, `Σ'_tor = V ∘ κ`

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation.

* `colMap φ g`: the column map `(X, Y) ↦ (φ X, Y + g X)` of the plane.
* `phiS`: the identity off the band columns, and `bandX ∘ σF ∘ bandXinv` on them.
* `gΣ`: the vertical shift of `Σ'`. It is
  * `0` on the middle columns `|X| ≤ 3/16`;
  * `∓ Δtw twCut / 2π` on the collar columns;
  * `-εS rotσ / 2π + 2 εS` on the band.

  It satisfies `gΣ (X + 1) = gΣ X + kS` with **`kS = -2 εS`**, the net vertical turns of `Σ'`.
* `βκ`, `κΣ`: the corner spiral `w ↦ e^{-i ringAngle (1/(5|w|))} w`.
* **`sigmaTor_col`**: `Σ'_tor = VΣ ∘ κΣ` on the whole model surface.
  * Ring, collars and band: by the explicit chart formulas of receipts 65–66 and 81.
  * Middle: the floor chart is injective, so a middle point is not a ring or collar chart point.

Not claimed: any isotopy, the torus chain, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open Poincare4D.CoreFramedTubeBridge
open TorusCore (π Tor torSurf sI sIII Bpar bconj bandPt floorPage pagePart floorSurf thF' floorSurfHomeo surfChart
  floorChart bandChart bandX bandXinv collarX collarXinv angCls)

variable (s : Bool)

/-! ### Column maps of the plane -/

/-- The column map `(X, Y) ↦ (φ X, Y + g X)`. -/
def colMap (φ g : ℝ → ℝ) (z : ℂ) : ℂ := ⟨φ z.re, z.im + g z.re⟩

theorem compat_colMap {φ g : ℝ → ℝ} {k : ℤ} (hφ : ∀ x, φ (x + 1) = φ x + 1) (hg : ∀ x, g (x + 1) = g x + k) :
    TorusCore.Compat (colMap φ g) := by
  intro z m n
  refine ⟨m, n + m * k, ?_⟩
  have hφ' : ∀ x, φ (x + 1) = φ x + ((1 : ℤ) : ℝ) := fun x => by rw [hφ x]; norm_num
  have h1 := TorusCore.shear_int hφ' z.re m
  have h2 := TorusCore.shear_int hg z.re m
  apply Complex.ext
  · simp only [colMap, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
    rw [h1]; push_cast; ring
  · simp only [colMap, Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.mul_re, Complex.mul_im,
      Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
    rw [h2]; push_cast; ring

/-! ### The band reparametrization `phiS` -/

theorem bandXinv_quarter : bandXinv (1 / 4) = sI := by unfold bandXinv; ring
theorem bandXinv_three_quarter : bandXinv (3 / 4) = sIII := by unfold bandXinv; ring

/-- `phiS` on one period. -/
def phi0 (X : ℝ) : ℝ := if X ≤ 1 / 4 then X else bandX (σF s (bandXinv X))

theorem continuous_phi0 : Continuous (phi0 s) := by
  unfold phi0
  have hb : Continuous fun X : ℝ => bandX (σF s (bandXinv X)) := by
    have h1 : Continuous bandXinv := by unfold bandXinv; fun_prop
    have h2 : Continuous bandX := by unfold bandX; fun_prop
    exact h2.comp ((continuous_σF s).comp h1)
  refine Continuous.if_le continuous_id hb continuous_id continuous_const ?_
  intro x hx
  rw [hx, bandXinv_quarter, σF_sI, TorusCore.bandX_sI]

theorem phi0_period : phi0 s (-1 / 4) - (-1 / 4) = phi0 s (-1 / 4 + 1) - (-1 / 4 + 1) := by
  unfold phi0
  rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num), show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num,
    bandXinv_three_quarter, σF_sIII, TorusCore.bandX_sIII]
  ring

/-- **The band reparametrization** `phiS`, with `phiS (X + 1) = phiS X + 1`. -/
def phiS (X : ℝ) : ℝ := X + AddCircle.liftIco 1 (-1 / 4) (fun X => phi0 s X - X) (X : AddCircle (1 : ℝ))

theorem continuous_phiS : Continuous (phiS s) := by
  unfold phiS
  have hc := AddCircle.liftIco_continuous (phi0_period s) ((continuous_phi0 s).sub continuous_id).continuousOn
  exact continuous_id.add (hc.comp (AddCircle.continuous_mk' 1))

theorem phiS_add_one (X : ℝ) : phiS s (X + 1) = phiS s X + 1 := by
  unfold phiS; rw [AddCircle.coe_add_period]; ring

theorem phiS_eq {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 3 / 4) : phiS s X = phi0 s X := by
  rcases lt_or_eq_of_le h2 with h2 | rfl
  · unfold phiS
    rw [AddCircle.liftIco_coe_apply ⟨h1, by linarith⟩]; ring
  · have := phiS_add_one s (-1 / 4)
    rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num] at this
    rw [this]
    unfold phiS
    rw [AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩]
    unfold phi0
    rw [ite_eq_left (by norm_num), ite_eq_right (by norm_num), bandXinv_three_quarter, σF_sIII,
      TorusCore.bandX_sIII]
    ring

theorem phiS_of_le {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 1 / 4) : phiS s X = X := by
  rw [phiS_eq s h1 (by linarith)]; unfold phi0; rw [ite_eq_left h2]

theorem phiS_band {X : ℝ} (h1 : 1 / 4 ≤ X) (h2 : X ≤ 3 / 4) : phiS s X = bandX (σF s (bandXinv X)) := by
  rw [phiS_eq s (by linarith) h2]
  unfold phi0
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · rw [ite_eq_right (not_le.mpr h1)]
  · rw [ite_eq_left le_rfl, bandXinv_quarter, σF_sI, TorusCore.bandX_sI]


/-! ### The vertical shift `gS` -/

/-- **The net vertical turns of `Σ'`**, `kS = -2 εS`. -/
def kS : ℤ := if xor s true then 2 else -2

theorem kS_eq : (kS s : ℝ) = -2 * epsS s := by unfold kS epsS; split_ifs <;> norm_num

theorem collarXinv_edge : collarXinv (3 / 16) = 1 / 4 := by unfold collarXinv; norm_num
theorem collarXinv_hole : collarXinv (1 / 4) = 1 / 32 := by unfold collarXinv; norm_num

theorem rotσ_sI : rotσ s sI = 5 * Real.pi - 1 / 4 := by unfold rotσ; rw [σF_sI]; unfold TorusCore.sI; ring
theorem rotσ_sIII : rotσ s sIII = 7 * Real.pi + 1 / 4 := by unfold rotσ; rw [σF_sIII]; unfold TorusCore.sIII; ring

/-- The vertical shift of `Σ'` on one period. -/
def g0 (X : ℝ) : ℝ :=
  if X ≤ -3 / 16 then Δtw s * twCut (collarXinv (-X)) / (2 * Real.pi)
  else if X ≤ 3 / 16 then 0
  else if X ≤ 1 / 4 then -(Δtw s * twCut (collarXinv X)) / (2 * Real.pi)
  else -(epsS s * rotσ s (bandXinv X)) / (2 * Real.pi) + 2 * epsS s

theorem continuous_g0 : Continuous (g0 s) := by
  have hcx : Continuous collarXinv := by unfold collarXinv; fun_prop
  have hbx : Continuous bandXinv := by unfold bandXinv; fun_prop
  have hA : Continuous fun X : ℝ => Δtw s * twCut (collarXinv (-X)) / (2 * Real.pi) :=
    (continuous_const.mul (continuous_twCut.comp (hcx.comp continuous_neg))).div_const _
  have hB : Continuous fun X : ℝ => -(Δtw s * twCut (collarXinv X)) / (2 * Real.pi) :=
    (continuous_const.mul (continuous_twCut.comp hcx)).neg.div_const _
  have hC : Continuous fun X : ℝ => -(epsS s * rotσ s (bandXinv X)) / (2 * Real.pi) + 2 * epsS s :=
    ((continuous_const.mul ((continuous_rotσ s).comp hbx)).neg.div_const _).add continuous_const
  unfold g0
  refine Continuous.if_le hA (Continuous.if_le continuous_const (Continuous.if_le hB hC continuous_id
    continuous_const ?_) continuous_id continuous_const ?_) continuous_id continuous_const ?_
  · intro x hx
    rw [hx, collarXinv_hole, twCut_of_le (by norm_num), bandXinv_quarter, rotσ_sI]
    unfold Δtw
    field_simp
    ring
  · intro x hx
    rw [hx, ite_eq_left (by norm_num), collarXinv_edge, twCut_of_ge le_rfl]; ring
  · intro x hx
    rw [hx, ite_eq_left (by norm_num), show -(-3 / 16 : ℝ) = 3 / 16 by norm_num, collarXinv_edge,
      twCut_of_ge le_rfl]; ring

theorem g0_neg_quarter : g0 s (-1 / 4) = Δtw s / (2 * Real.pi) := by
  unfold g0
  rw [ite_eq_left (by norm_num), neg_div, neg_neg, collarXinv_hole, twCut_of_le (by norm_num), mul_one]

theorem g0_three_quarter : g0 s (3 / 4) = -(epsS s * (7 * Real.pi + 1 / 4)) / (2 * Real.pi) + 2 * epsS s := by
  unfold g0
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), bandXinv_three_quarter,
    rotσ_sIII]

theorem g0_period : g0 s (-1 / 4) - kS s * (-1 / 4) = g0 s (-1 / 4 + 1) - kS s * (-1 / 4 + 1) := by
  rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num, g0_neg_quarter, g0_three_quarter, kS_eq]
  unfold Δtw
  field_simp
  ring

/-- **The vertical shift of `Σ'`**, with `gS (X + 1) = gS X + kS`. -/
def gS (X : ℝ) : ℝ := kS s * X + AddCircle.liftIco 1 (-1 / 4) (fun X => g0 s X - kS s * X) (X : AddCircle (1 : ℝ))

theorem continuous_gS : Continuous (gS s) := by
  unfold gS
  have hc := AddCircle.liftIco_continuous (g0_period s)
    ((continuous_g0 s).sub (continuous_const.mul continuous_id)).continuousOn
  exact (continuous_const.mul continuous_id).add (hc.comp (AddCircle.continuous_mk' 1))

theorem gS_add_one (X : ℝ) : gS s (X + 1) = gS s X + kS s := by
  unfold gS; rw [AddCircle.coe_add_period]; ring

theorem gS_eq {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ 3 / 4) : gS s X = g0 s X := by
  rcases lt_or_eq_of_le h2 with h2 | rfl
  · unfold gS
    rw [AddCircle.liftIco_coe_apply ⟨h1, by linarith⟩]; ring
  · have := gS_add_one s (-1 / 4)
    rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num] at this
    rw [this]
    unfold gS
    rw [AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩]
    have hp := g0_period s
    rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num] at hp
    linarith

theorem gS_mid {X : ℝ} (h1 : -3 / 16 ≤ X) (h2 : X ≤ 3 / 16) : gS s X = 0 := by
  rw [gS_eq s (by linarith) (by linarith)]
  unfold g0
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
  · rw [ite_eq_left le_rfl, show -(-3 / 16 : ℝ) = 3 / 16 by norm_num, collarXinv_edge, twCut_of_ge le_rfl]; ring

theorem gS_collarI {X : ℝ} (h1 : 3 / 16 ≤ X) (h2 : X ≤ 1 / 4) :
    gS s X = -(Δtw s * twCut (collarXinv X)) / (2 * Real.pi) := by
  rw [gS_eq s (by linarith) (by linarith)]
  unfold g0
  rw [ite_eq_right (by linarith)]
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2]
  · rw [ite_eq_left le_rfl, collarXinv_edge, twCut_of_ge le_rfl]; ring

theorem gS_collarIII {X : ℝ} (h1 : -1 / 4 ≤ X) (h2 : X ≤ -3 / 16) :
    gS s X = Δtw s * twCut (collarXinv (-X)) / (2 * Real.pi) := by
  rw [gS_eq s h1 (by linarith)]
  unfold g0
  rw [ite_eq_left h2]

theorem gS_band {X : ℝ} (h1 : 1 / 4 ≤ X) (h2 : X ≤ 3 / 4) :
    gS s X = -(epsS s * rotσ s (bandXinv X)) / (2 * Real.pi) + 2 * epsS s := by
  rw [gS_eq s (by linarith) h2]
  unfold g0
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · rw [ite_eq_right (not_le.mpr h1)]
  · rw [ite_eq_left le_rfl, collarXinv_hole, twCut_of_le (by norm_num), bandXinv_quarter, rotσ_sI]
    unfold Δtw
    field_simp
    ring


/-! ### The corner spiral and the descended maps -/

/-- The angle profile of the corner spiral of `Σ'`. -/
def betaK (r : ℝ) : ℝ := -ringAngle s (5 * max r (1 / 40))⁻¹

theorem continuous_betaK : Continuous (betaK s) := by
  have h : Continuous fun r : ℝ => (5 * max r (1 / 40))⁻¹ :=
    (continuous_const.mul (continuous_id.max continuous_const)).inv₀
      (fun r => (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 40)))).ne')
  unfold betaK ringAngle
  exact ((continuous_const.mul (continuous_const.mul (continuous_const.sub (continuous_rotCut.comp h)))).neg)

theorem betaK_far {r : ℝ} (h : 1 / 10 ≤ r) : betaK s r = 0 := by
  unfold betaK
  rw [max_eq_left (by linarith), ringAngle_of_le s, neg_zero]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith

theorem betaK_ring {r : ℝ} (h : 1 / 40 ≤ r) : betaK s r = -ringAngle s (5 * r)⁻¹ := by
  unfold betaK; rw [max_eq_left h]

theorem betaK_corner {r : ℝ} (h : r ≤ 1 / 40) : betaK s r = -(epsS s * (Real.pi / 2)) := by
  unfold betaK ringAngle
  rw [max_eq_right h, rotCut_of_ge (by norm_num)]; ring

theorem compat_spiral (β : ℝ → ℝ) : TorusCore.Compat (TorusCore.spiral β) :=
  fun z m n => ⟨m, n, TorusCore.spiral_add β z m n⟩

/-- **The corner spiral of `Σ'`** on the torus. -/
def kapT : Tor → Tor := TorusCore.descend (TorusCore.spiral (betaK s))

theorem kapT_π (z : ℂ) : kapT s (π z) = π (TorusCore.spiral (betaK s) z) :=
  TorusCore.descend_π (compat_spiral _) z

/-- **The column map of `Σ'`** on the torus. -/
def VS : Tor → Tor := TorusCore.descend (colMap (phiS s) (gS s))

theorem VS_π (z : ℂ) : VS s (π z) = π (colMap (phiS s) (gS s) z) :=
  TorusCore.descend_π (compat_colMap (phiS_add_one s) (gS_add_one s)) z

theorem kapT_of_far {z : ℂ} (h : ∀ m n : ℤ, 1 / 10 ≤ ‖z - ((m : ℂ) + n * Complex.I)‖) : kapT s (π z) = π z := by
  rw [kapT_π]
  obtain ⟨m, n, hmn⟩ := TorusCore.nearLat_eq z
  rw [TorusCore.spiral_of_far (betaK s) (R := 1 / 10) (fun r hr => betaK_far s hr) (by rw [hmn]; exact h m n)]

theorem far_of_re {z : ℂ} (h : ∀ m : ℤ, 1 / 10 ≤ |z.re - m|) (m n : ℤ) :
    1 / 10 ≤ ‖z - ((m : ℂ) + n * Complex.I)‖ := by
  refine (h m).trans ?_
  have := Complex.abs_re_le_norm (z - ((m : ℂ) + n * Complex.I))
  simpa using this

theorem re_far_of_mem {X : ℝ} (h1 : 3 / 16 ≤ X) (h2 : X ≤ 13 / 16) (m : ℤ) : 1 / 10 ≤ |X - m| := by
  rcases le_or_gt m 0 with hm | hm
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]; linarith

theorem kapT_of_col {z : ℂ} (h1 : 3 / 16 ≤ z.re) (h2 : z.re ≤ 13 / 16) : kapT s (π z) = π z :=
  kapT_of_far s (far_of_re (re_far_of_mem h1 h2))

theorem kapT_of_col' {z : ℂ} (h1 : -13 / 16 ≤ z.re) (h2 : z.re ≤ -3 / 16) : kapT s (π z) = π z := by
  have he : π z = π (z + ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I) := by
    rw [add_assoc, TorusCore.π_add_lat]
  rw [he]
  apply kapT_of_col <;> simp <;> linarith

theorem VS_mid {z : ℂ} (h1 : -3 / 16 ≤ z.re) (h2 : z.re ≤ 3 / 16) : VS s (π z) = π z := by
  rw [VS_π]
  congr 1
  apply Complex.ext
  · show phiS s z.re = z.re; exact phiS_of_le s (by linarith) (by linarith)
  · show z.im + gS s z.re = z.im; rw [gS_mid s h1 h2, add_zero]

theorem nearLat_small {w : ℂ} (h : ‖w‖ < 1 / 2) : TorusCore.nearLat w = 0 := by
  have hre := (Complex.abs_re_le_norm w).trans_lt h
  have him := (Complex.abs_im_le_norm w).trans_lt h
  have := TorusCore.nearLat_lat_add 0 0 hre him
  simpa using this

theorem kapT_ring {w : ℂ} (h1 : 1 / 40 ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 / 10) :
    kapT s (π w) = π (Complex.exp (((-ringAngle s (5 * ‖w‖)⁻¹ : ℝ) : ℂ) * Complex.I) * w) := by
  rw [kapT_π]
  unfold TorusCore.spiral
  rw [nearLat_small (by linarith), sub_zero, zero_add, betaK_ring s h1]
  unfold TorusCore.rot
  rw [mul_comm]


/-! ### `Σ'_tor = VS ∘ kapT`, region by region -/

theorem collarXinv_collarX' (ρ : ℝ) : collarXinv (collarX ρ) = ρ := by unfold collarXinv collarX; ring
theorem collarX_collarXinv' (X : ℝ) : collarX (collarXinv X) = X := by unfold collarXinv collarX; ring

theorem coe_add_int (x : ℝ) (n : ℤ) : ((x + n : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) :=
  TorusCore.coe_eq_coe_iff_int.mpr ⟨n, rfl⟩

/-- On the ring. -/
theorem col_ring {q : ℂ} (h2 : 2 ≤ ‖q‖) (h8 : ‖q‖ ≤ 8) :
    floorChart (sigmaPage s q) = VS s (kapT s (floorChart q)) := by
  rw [floorChart_sigmaPage_ring s h2 h8, TorusCore.floorChart_ring h2 h8, TorusCore.ringChart]
  have hn := TorusCore.norm_ringLift q
  have hq0 : 0 < ‖q‖ := by linarith
  have h1 : 1 / 40 ≤ ‖TorusCore.ringLift q‖ := by
    rw [hn, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h2' : ‖TorusCore.ringLift q‖ ≤ 1 / 10 := by
    rw [hn, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [kapT_ring s h1 h2']
  have he : (5 * ‖TorusCore.ringLift q‖)⁻¹ = ‖q‖ := by rw [hn]; field_simp
  rw [he]
  have hv : ‖Complex.exp (((-ringAngle s ‖q‖ : ℝ) : ℂ) * Complex.I) * TorusCore.ringLift q‖ ≤ 1 / 10 := by
    rw [norm_exp_mul]; exact h2'
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hv)
  rw [VS_mid s (by linarith [hre.1]) (by linarith [hre.2])]

/-- On the collar about hole I. -/
theorem col_collarI {q : ℂ} (hq : q ∈ TorusCore.collarI) :
    floorChart (sigmaPage s q) = VS s (kapT s (floorChart q)) := by
  rw [floorChart_sigmaPage_collarI s hq, TorusCore.floorChart_collarI hq, TorusCore.collarIChart]
  obtain ⟨Y0, hY0⟩ := QuotientAddGroup.mk_surjective (angCls (q - 1))
  obtain ⟨h1, h2⟩ := hq
  have hX1 : 3 / 16 ≤ collarX ‖q - 1‖ := by unfold collarX; linarith
  have hX2 : collarX ‖q - 1‖ ≤ 1 / 4 := by unfold collarX; linarith
  have hπ : ((((collarX ‖q - 1‖ : ℝ) : AddCircle (1 : ℝ)), angCls (q - 1)) : Tor) =
      π ⟨collarX ‖q - 1‖, Y0⟩ := by
    rw [TorusCore.π_apply, ← hY0]
  rw [hπ, kapT_of_col s hX1 (by show collarX ‖q - 1‖ ≤ 13 / 16; linarith), VS_π, TorusCore.π_apply]
  refine Prod.ext ?_ ?_
  · show _ = ((phiS s (collarX ‖q - 1‖) : ℝ) : AddCircle (1 : ℝ))
    rw [phiS_of_le s (by linarith) hX2]
  · show _ = ((Y0 + gS s (collarX ‖q - 1‖) : ℝ) : AddCircle (1 : ℝ))
    rw [gS_collarI s hX1 hX2, collarXinv_collarX', AddCircle.coe_add, ← hY0]

/-- On the collar about hole III. -/
theorem col_collarIII {q : ℂ} (hq : q ∈ TorusCore.collarIII) :
    floorChart (sigmaPage s q) = VS s (kapT s (floorChart q)) := by
  rw [floorChart_sigmaPage_collarIII s hq, TorusCore.floorChart_collarIII hq, TorusCore.collarIIIChart]
  obtain ⟨Y0, hY0⟩ := QuotientAddGroup.mk_surjective (((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - angCls (q + 1))
  obtain ⟨h1, h2⟩ := hq
  have hX1 : 3 / 16 ≤ collarX ‖q + 1‖ := by unfold collarX; linarith
  have hX2 : collarX ‖q + 1‖ ≤ 1 / 4 := by unfold collarX; linarith
  have hπ : ((((-collarX ‖q + 1‖ : ℝ) : AddCircle (1 : ℝ)),
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - angCls (q + 1)) : Tor) = π ⟨-collarX ‖q + 1‖, Y0⟩ := by
    rw [TorusCore.π_apply, ← hY0]
  rw [hπ, kapT_of_col' s (by show -13 / 16 ≤ -collarX ‖q + 1‖; linarith)
    (by show -collarX ‖q + 1‖ ≤ -3 / 16; linarith), VS_π, TorusCore.π_apply]
  refine Prod.ext ?_ ?_
  · show _ = ((phiS s (-collarX ‖q + 1‖) : ℝ) : AddCircle (1 : ℝ))
    rw [phiS_of_le s (by linarith) (by linarith)]
  · show _ = ((Y0 + gS s (-collarX ‖q + 1‖) : ℝ) : AddCircle (1 : ℝ))
    rw [gS_collarIII s (by linarith) (by linarith), neg_neg, collarXinv_collarX', AddCircle.coe_add, ← hY0]


theorem far_mid {w : ℂ} (h0 : 1 / 10 ≤ ‖w‖) (hre : |w.re| ≤ 3 / 16) (him : |w.im| ≤ 1 / 2) (m n : ℤ) :
    1 / 10 ≤ ‖w - ((m : ℂ) + n * Complex.I)‖ := by
  by_cases hm : m = 0
  · by_cases hn : n = 0
    · subst hm hn; simpa using h0
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h4 := Complex.abs_im_le_norm (w - ((m : ℂ) + n * Complex.I))
      have h5 : (w - ((m : ℂ) + n * Complex.I)).im = w.im - n := by simp
      rw [h5] at h4
      have h6 := abs_sub_abs_le_abs_sub (n : ℝ) w.im
      rw [abs_sub_comm] at h6
      linarith
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h4 := Complex.abs_re_le_norm (w - ((m : ℂ) + n * Complex.I))
    have h5 : (w - ((m : ℂ) + n * Complex.I)).re = w.re - m := by simp
    rw [h5] at h4
    have h6 := abs_sub_abs_le_abs_sub (m : ℝ) w.re
    rw [abs_sub_comm] at h6
    linarith

theorem norm_real_mul_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ) : ‖(ρ : ℂ) * Complex.exp ((α : ℂ) * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

/-- In the middle of the page. -/
theorem col_mid {q : ℂ} (hq : q ∈ floorPage) (h2 : ‖q‖ < 2) (h1 : 1 / 4 < ‖q - 1‖) (h3 : 1 / 4 < ‖q + 1‖) :
    floorChart (sigmaPage s q) = VS s (kapT s (floorChart q)) := by
  rw [sigmaPage_mid s q h2.le h1.le h3.le]
  have hmem : floorChart q ∈ π '' TorusCore.Lpage := TorusCore.image_floorChart ▸ mem_image_of_mem _ hq
  obtain ⟨w, hw, hwe⟩ := hmem
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw40 : 1 / 40 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  -- the point is not a ring point
  have ha : 1 / 10 ≤ ‖w‖ := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw40; norm_num at hw40
    have hn' : ‖(5 * w)⁻¹‖ = 1 / (5 * ‖w‖) := by rw [norm_inv, norm_mul]; norm_num
    have hq'2 : 2 < ‖(5 * w)⁻¹‖ := by rw [hn', lt_div_iff₀ (by positivity)]; linarith
    have hq'8 : ‖(5 * w)⁻¹‖ ≤ 8 := by rw [hn', div_le_iff₀ (by positivity)]; linarith
    have hq'P : (5 * w)⁻¹ ∈ floorPage := by
      refine ⟨hq'8, ?_, ?_⟩
      · have := norm_sub_norm_le (5 * w)⁻¹ 1; rw [norm_one] at this; linarith
      · have := norm_sub_norm_le (5 * w)⁻¹ (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith
    have hfc : floorChart (5 * w)⁻¹ = π w := by
      rw [TorusCore.floorChart_ring hq'2.le hq'8, TorusCore.ringChart, TorusCore.ringLift]
      congr 1; field_simp
    have he := TorusCore.injOn_floorChart hq'P hq (hfc.trans hwe)
    rw [← he] at h2; linarith
  -- the point is not a collar point
  have hb : |w.re| ≤ 3 / 16 := by
    by_contra hgt
    rcases lt_abs.mp (not_le.mp hgt) with hr | hr
    · have hr1 : w.re ≤ 1 / 4 := (abs_le.mp hw1).2
      have hρ1 : 1 / 32 ≤ collarXinv w.re := by unfold collarXinv; linarith
      have hρ2 : collarXinv w.re < 1 / 4 := by unfold collarXinv; linarith
      have hn := norm_real_mul_exp (by linarith : 0 ≤ collarXinv w.re) (-(2 * Real.pi * w.im))
      have hq' : 1 + ((collarXinv w.re : ℝ) : ℂ) * Complex.exp (((-(2 * Real.pi * w.im) : ℝ) : ℂ) * Complex.I) ∈
          TorusCore.collarI := ⟨by rw [add_sub_cancel_left, hn]; exact hρ1, by rw [add_sub_cancel_left, hn]; exact hρ2.le⟩
      have hfc : floorChart (1 + ((collarXinv w.re : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * w.im) : ℝ) : ℂ) * Complex.I)) = π w := by
        rw [TorusCore.floorChart_collarI hq', TorusCore.collarIChart_polar _ (by linarith), collarX_collarXinv',
          TorusCore.π_apply]
        congr 2
        field_simp
      have he := TorusCore.injOn_floorChart (TorusCore.mem_floorPage_of_collarI hq') hq (hfc.trans hwe)
      rw [← he, add_sub_cancel_left, hn] at h1; linarith
    · have hr1 : -(1 / 4) ≤ w.re := (abs_le.mp hw1).1
      have hρ1 : 1 / 32 ≤ collarXinv (-w.re) := by unfold collarXinv; linarith
      have hρ2 : collarXinv (-w.re) < 1 / 4 := by unfold collarXinv; linarith
      have hn := norm_real_mul_exp (by linarith : 0 ≤ collarXinv (-w.re)) (2 * Real.pi * (w.im - 1 / 2))
      have hq' : -1 + ((collarXinv (-w.re) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) * Complex.I) ∈ TorusCore.collarIII := by
        refine ⟨?_, ?_⟩
        · rw [show -1 + ((collarXinv (-w.re) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) *
            Complex.I) + 1 = ((collarXinv (-w.re) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) *
            Complex.I) by ring, hn]; exact hρ1
        · rw [show -1 + ((collarXinv (-w.re) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) *
            Complex.I) + 1 = ((collarXinv (-w.re) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) *
            Complex.I) by ring, hn]; exact hρ2.le
      have hfc : floorChart (-1 + ((collarXinv (-w.re) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) * Complex.I)) = π w := by
        rw [TorusCore.floorChart_collarIII hq', TorusCore.collarIIIChart_polar _ (by linarith), collarX_collarXinv',
          neg_neg, TorusCore.π_apply]
        congr 2
        field_simp
        ring
      have he := TorusCore.injOn_floorChart (TorusCore.mem_floorPage_of_collarIII hq') hq (hfc.trans hwe)
      rw [← he, show -1 + ((collarXinv (-w.re) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) *
        Complex.I) + 1 = ((collarXinv (-w.re) : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * (w.im - 1 / 2) : ℝ) : ℂ) *
        Complex.I) by ring, hn] at h3
      linarith
  rw [← hwe, kapT_of_far s (far_mid ha hb hw2), VS_mid s (by linarith [(abs_le.mp hb).1]) (abs_le.mp hb).2]


/-- On the band. -/
theorem col_band {p : ℝ × ℂ} (hp : p ∈ Bpar) :
    bandChart (xor s true) (sigmaBand s p) = VS s (kapT s (bandChart (xor s true) p)) := by
  obtain ⟨σ, ζ⟩ := p
  obtain ⟨h1, h2, h3⟩ := hp
  simp only at h1 h2 h3
  have hd := TorusCore.sI_lt_sIII
  have hX1 : 1 / 4 ≤ bandX σ := by
    unfold TorusCore.bandX
    have : 0 ≤ (σ - sI) / (sIII - sI) := div_nonneg (by linarith) (by linarith)
    linarith
  have hX2 : bandX σ ≤ 3 / 4 := by
    unfold TorusCore.bandX
    have : (σ - sI) / (sIII - sI) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  obtain ⟨Y0, hY0⟩ := QuotientAddGroup.mk_surjective (angCls (bconj (xor s true) ζ))
  have hπ : bandChart (xor s true) (σ, ζ) = π ⟨bandX σ, Y0⟩ := by
    unfold TorusCore.bandChart; rw [TorusCore.π_apply, ← hY0]
  have hz : bconj (xor s true) ζ ≠ 0 := by
    intro h; have := TorusCore.norm_bconj (xor s true) ζ; rw [h, norm_zero, h3] at this; norm_num at this
  rw [hπ, kapT_of_col s (by show 3 / 16 ≤ bandX σ; linarith) (by show bandX σ ≤ 13 / 16; linarith), VS_π,
    TorusCore.π_apply]
  unfold TorusCore.bandChart sigmaBand
  refine Prod.ext ?_ ?_
  · show ((bandX (σF s σ) : ℝ) : AddCircle (1 : ℝ)) = ((phiS s (bandX σ) : ℝ) : AddCircle (1 : ℝ))
    rw [phiS_band s hX1 hX2, bandXinv_bandX]
  · show angCls (bconj (xor s true) (Complex.exp ((rotσ s σ : ℂ) * Complex.I) * ζ)) =
      ((Y0 + gS s (bandX σ) : ℝ) : AddCircle (1 : ℝ))
    rw [bconj_mul, bconj_exp, angCls_rot _ hz, gS_band s hX1 hX2, bandXinv_bandX]
    have e : Y0 + (-(epsS s * rotσ s σ) / (2 * Real.pi) + 2 * epsS s) =
        (Y0 + -(epsS s * rotσ s σ) / (2 * Real.pi)) + ((-kS s : ℤ) : ℝ) := by
      push_cast; rw [kS_eq]; ring
    rw [e, coe_add_int, AddCircle.coe_add, ← hY0, neg_div]

/-- `Σ'` on the floor page, in column form. -/
theorem page_col {q : ℂ} (hq : q ∈ floorPage) : floorChart (sigmaPage s q) = VS s (kapT s (floorChart q)) := by
  by_cases h2 : 2 ≤ ‖q‖
  · exact col_ring s h2 hq.1
  · by_cases hI : ‖q - 1‖ ≤ 1 / 4
    · exact col_collarI s ⟨hq.2.1, hI⟩
    · by_cases hIII : ‖q + 1‖ ≤ 1 / 4
      · exact col_collarIII s ⟨hq.2.2, hIII⟩
      · exact col_mid s hq (not_le.mp h2) (not_le.mp hI) (not_le.mp hIII)

/-- **`Σ'_tor = VS ∘ kapT`** on the whole model surface. -/
theorem sigmaTor_col (y : torSurf) : (sigmaTor s y : Tor) = VS s (kapT s y) := by
  obtain ⟨x, rfl⟩ := (floorSurfHomeo (xor s true)).surjective y
  obtain ⟨xv, hx⟩ := x
  rcases hx with hP | ⟨p, hp, rfl⟩
  · obtain ⟨xθ, q⟩ := xv
    have hq : q ∈ floorPage := hP.2
    have hm : floorChart q ∈ torSurf := by
      have := (floorSurfHomeo (xor s true) ⟨(xθ, q), Or.inl hP⟩).2
      rwa [TorusCore.floorSurfHomeo_apply, TorusCore.surfChart_page hP] at this
    have he : floorSurfHomeo (xor s true) ⟨(xθ, q), Or.inl hP⟩ = ⟨floorChart q, hm⟩ :=
      Subtype.ext (TorusCore.surfChart_page hP _)
    rw [he, sigmaTor_page s hq hm]
    exact page_col s hq
  · have hm : bandChart (xor s true) p ∈ torSurf := by
      have := (floorSurfHomeo (xor s true) ⟨bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩).2
      rwa [TorusCore.floorSurfHomeo_apply, TorusCore.surfChart_band _ hp] at this
    have he : floorSurfHomeo (xor s true) ⟨bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩ =
        ⟨bandChart (xor s true) p, hm⟩ := Subtype.ext (TorusCore.surfChart_band _ hp)
    rw [he, sigmaTor_band s hp hm]
    exact col_band s hp

end Poincare4D.ActualBoundaryPsi
