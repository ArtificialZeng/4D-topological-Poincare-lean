import ActualBoundaryPsiPasteK
import ActualBoundaryPsiForcedBand

/-!
# E2.7m: the normalized pants map `Λ_n`

Same task (CL-ACTUAL-BOUNDARY-PSI), `E2-SOURCE-CHART-DESIGN.md` step 6.

* `lnInv`: the explicit inverse of the floor normalization `levelNormal θF`. At the floor level `levelNormal θF` is
  the two hole twists, because `innerRot θF = holeShear θF = id` (receipt 67). `lnInv` preserves the reference pants.
* `floorChart_holeI_floor`, `floorChart_holeIII_floor`: the floor chart of the normalized-back reference hole points
  is the band chart of the forced band parameters.
  * At hole I this is `(1/4, loopOf z + gR)`.
  * At hole III this is `(3/4, loopOf z + gB3)`.
  * The proof chains E1 `levelNormal_arcI/III` and `target_base_arcI/III`, receipt 65 `floorChart_holeI/III`, and
    receipt 70 `bandChart_bandPar`.

Not claimed (this part): the shear `W`, `Λ_n` itself, the negative-sign Hopf region, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open TorusCore (π Tor)

variable (s : Bool)

/-! ### The floor normalization and its inverse -/

theorem thF_mem_levelRange : TorusCore.thF' ∈ levelRange := ⟨by unfold TorusCore.thF'; linarith [Real.two_le_pi],
  by unfold TorusCore.thF'; rfl⟩

theorem levelNormal_thF (q : ℂ) :
    levelNormal s TorusCore.thF' q =
      holeTwist 1 (omegaI s TorusCore.thF') (holeTwist (-1) (omegaIII s TorusCore.thF') q) := by
  unfold levelNormal; rw [innerRot_thF, holeShear_thF]

theorem holeTwist_zero (c : ℂ) (q : ℂ) : holeTwist c 0 q = q := by
  unfold holeTwist; simp

/-- **The inverse of the floor normalization.** -/
def lnInv (q : ℂ) : ℂ :=
  holeTwist (-1) (-(omegaIII s TorusCore.thF')) (holeTwist 1 (-(omegaI s TorusCore.thF')) q)

theorem levelNormal_lnInv (q : ℂ) : levelNormal s TorusCore.thF' (lnInv s q) = q := by
  rw [levelNormal_thF, lnInv, holeTwist_add, add_neg_cancel, holeTwist_zero, holeTwist_add, add_neg_cancel,
    holeTwist_zero]

theorem lnInv_levelNormal (q : ℂ) : lnInv s (levelNormal s TorusCore.thF' q) = q := by
  rw [levelNormal_thF, lnInv, holeTwist_add, neg_add_cancel, holeTwist_zero, holeTwist_add, neg_add_cancel,
    holeTwist_zero]

theorem continuous_lnInv : Continuous (lnInv s) := by
  unfold lnInv
  exact (continuous_holeTwist (-1)).comp (continuous_const.prodMk
    ((continuous_holeTwist 1).comp (continuous_const.prodMk continuous_id)))

theorem lnInv_injective : Function.Injective (lnInv s) := by
  intro a b h
  rw [← levelNormal_lnInv s a, h, levelNormal_lnInv]

theorem floorPage_eq_refPants : TorusCore.floorPage = refPants := by
  ext q
  simp only [TorusCore.floorPage, refPants, mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_union, mem_ball,
    not_or, not_lt, dist_eq_norm, sub_neg_eq_add, sub_zero]

/-- One hole twist preserves the reference pants. -/
theorem holeTwist_mem_refPants {c c' : ℂ} (hcc : ‖c - c'‖ = 2) (hc : ‖c‖ = 1) (ω : ℝ) {q : ℂ}
    (hq1 : ‖q‖ ≤ 8) (hq2 : 1 / 32 ≤ ‖q - c‖) (hq3 : 1 / 32 ≤ ‖q - c'‖) :
    ‖holeTwist c ω q‖ ≤ 8 ∧ 1 / 32 ≤ ‖holeTwist c ω q - c‖ ∧ 1 / 32 ≤ ‖holeTwist c ω q - c'‖ := by
  by_cases hfar : 1 / 4 ≤ ‖q - c‖
  · rw [holeTwist_of_far c ω hfar]; exact ⟨hq1, hq2, hq3⟩
  · have hnear : ‖holeTwist c ω q - c‖ < 1 / 4 := by rw [norm_holeTwist_sub]; exact not_le.mp hfar
    refine ⟨?_, by rw [norm_holeTwist_sub]; exact hq2, ?_⟩
    · have := norm_le_insert' (holeTwist c ω q) c
      have h2 : ‖holeTwist c ω q‖ ≤ ‖holeTwist c ω q - c‖ + ‖c‖ := by
        have := norm_add_le (holeTwist c ω q - c) c; rwa [sub_add_cancel] at this
      linarith
    · have := norm_far_of_near hcc hnear; linarith

theorem lnInv_mem {q : ℂ} (hq : q ∈ refPants) : lnInv s q ∈ refPants := by
  rw [← floorPage_eq_refPants] at hq ⊢
  obtain ⟨h1, h2, h3⟩ := hq
  have h3' : 1 / 32 ≤ ‖q - (-1)‖ := by rwa [sub_neg_eq_add]
  obtain ⟨a1, a2, a3⟩ := holeTwist_mem_refPants norm_one_neg_one norm_one (-(omegaI s TorusCore.thF')) h1 h2 h3'
  obtain ⟨b1, b2, b3⟩ := holeTwist_mem_refPants norm_neg_one_one (by norm_num) (-(omegaIII s TorusCore.thF')) a1 a3 a2
  refine ⟨b1, b3, ?_⟩
  rw [← sub_neg_eq_add]; exact b2

theorem levelNormal_mem {q : ℂ} (hq : q ∈ refPants) : levelNormal s TorusCore.thF' q ∈ refPants := by
  rw [← floorPage_eq_refPants] at hq ⊢
  obtain ⟨h1, h2, h3⟩ := hq
  have h3' : 1 / 32 ≤ ‖q - (-1)‖ := by rwa [sub_neg_eq_add]
  rw [levelNormal_thF]
  obtain ⟨a1, a2, a3⟩ := holeTwist_mem_refPants norm_neg_one_one (by norm_num) (omegaIII s TorusCore.thF') h1 h3' h2
  obtain ⟨b1, b2, b3⟩ := holeTwist_mem_refPants norm_one_neg_one norm_one (omegaI s TorusCore.thF') a1 a3 a2
  refine ⟨b1, b2, ?_⟩
  rw [← sub_neg_eq_add]; exact b3

/-! ### The floor values at the two hole circles -/

/-- The forced band height at the left band edge `X = 1/4`. -/
def gR : ℝ := nuC s * (2 * Real.pi - TorusCore.sI) / Real.pi
/-- The forced band height at the right band edge `X = 3/4`. -/
def gB3 : ℝ := nuC s * (2 * Real.pi - TorusCore.sIII) / Real.pi

theorem sI_eq : TorusCore.sI = Real.pi + vL thF := by unfold TorusCore.sI vL thF; ring
theorem sIII_eq : TorusCore.sIII = 2 * Real.pi - vR thF := by unfold TorusCore.sIII vR thF; ring

theorem norm_gauge_exp {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) * gaugeNormal s z‖ = 2 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_gaugeNormal, hz]

theorem baseConj_eq_bconj (w : ℂ) : baseConj s w = TorusCore.bconj (xor s true) w := by
  unfold baseConj TorusCore.bconj; rfl

/-- **Hole I at the floor**: the normalized-back reference hole point is the receipt 65 hole point of the forced band
parameter. -/
theorem lnInv_refHoleI (z : closedBall (0 : ℂ) 2) :
    lnInv s (refHoleI s s z) = 1 + ((1 / 64 : ℝ) : ℂ) * TorusCore.bconj (xor s true)
      (Complex.exp (((-2 * (Real.pi - vL thF) : ℝ) : ℂ) * Complex.I) * gaugeNormal s z) := by
  have h := levelNormal_arcI s s thF_mem_levelRange z
  unfold refHoleI
  rw [← h, lnInv_levelNormal, target_base_arcI s s thF_mem_levelRange z, WI_thF, AI_thF,
    BingShrinking.Whitehead.frameMap_zero_false, toCircle_sq, ← baseConj_eq_bconj, baseConj_add, smul_add]
  have hl : (4 : ℝ) • baseConj s BingShrinking.Whitehead.lq = 1 := by
    unfold baseConj BingShrinking.Whitehead.lq
    split_ifs <;> rw [Complex.real_smul] <;> (try simp only [Complex.conj_ofReal]) <;> push_cast <;> norm_num
  rw [hl]
  congr 1
  have he : Complex.exp (((2 * sigI TorusCore.thF' : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-2 * (Real.pi - vL thF) : ℝ) : ℂ) * Complex.I) :=
    (OutsideCells.exp_I_eq_iff _ _).mpr ⟨2, by unfold sigI vL TorusCore.thF' thF; push_cast; ring⟩
  rw [he, show (BingShrinking.Whitehead.wtr : ℂ) = ((BingShrinking.Whitehead.wtr : ℝ) : ℂ) from rfl,
    baseConj_real_mul, Complex.real_smul]
  unfold BingShrinking.Whitehead.wtr; push_cast; ring

theorem baseConj_neg' (w : ℂ) : baseConj s (-w) = -baseConj s w := by
  unfold baseConj; split_ifs <;> simp [map_neg]

theorem four_baseConj_lq : (4 : ℝ) • baseConj s BingShrinking.Whitehead.lq = 1 := by
  unfold baseConj BingShrinking.Whitehead.lq
  split_ifs <;> rw [Complex.real_smul] <;> (try simp only [Complex.conj_ofReal]) <;> push_cast <;> norm_num

/-- **Hole III at the floor.** -/
theorem lnInv_refHoleIII (z : closedBall (0 : ℂ) 2) :
    lnInv s (refHoleIII s s z) = -1 - ((1 / 64 : ℝ) : ℂ) * TorusCore.bconj (xor s true)
      ((starRingEnd ℂ) (Complex.exp (((-2 * vR thF : ℝ) : ℂ) * Complex.I) * gaugeNormal s z)) := by
  have h := levelNormal_arcIII s s thF_mem_levelRange z
  unfold refHoleIII
  rw [← h, lnInv_levelNormal, target_base_arcIII s s thF_mem_levelRange z]
  have hW : BingShrinking.Whitehead.WIII TorusCore.thF' = -BingShrinking.Whitehead.lq := by
    unfold BingShrinking.Whitehead.WIII; rw [WI_thF]
  have hA : BingShrinking.Whitehead.AIII TorusCore.thF' = Real.pi := by
    unfold BingShrinking.Whitehead.AIII; rw [AI_thF, add_zero]
  have hf : ∀ w : ℂ, BingShrinking.Whitehead.frameMap Real.pi true w = -(starRingEnd ℂ) w := by
    intro w; unfold BingShrinking.Whitehead.frameMap; simp [Complex.exp_pi_mul_I]
  rw [hW, hA, toCircle_sq, hf, ← baseConj_eq_bconj, baseConj_add, smul_add, baseConj_neg', smul_neg,
    four_baseConj_lq, sub_eq_add_neg]
  congr 1
  have he : Complex.exp (((2 * sigIII TorusCore.thF' : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-2 * vR thF : ℝ) : ℂ) * Complex.I) :=
    (OutsideCells.exp_I_eq_iff _ _).mpr ⟨2, by unfold sigIII vR TorusCore.thF' thF; push_cast; ring⟩
  rw [he, show (BingShrinking.Whitehead.wtr : ℂ) = ((BingShrinking.Whitehead.wtr : ℝ) : ℂ) from rfl, mul_neg,
    baseConj_neg', baseConj_real_mul, Complex.real_smul]
  unfold BingShrinking.Whitehead.wtr; push_cast; ring

/-- **The floor chart at hole I**: the band chart of the forced parameter, `(1/4, loopOf z + gR)`. -/
theorem floorChart_holeI_floor {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) :
    TorusCore.floorChart (lnInv s (refHoleI s s z)) =
      (((1 / 4 : ℝ) : AddCircle (1 : ℝ)), loopOf z hz + ((gR s : ℝ) : AddCircle (1 : ℝ))) := by
  rw [lnInv_refHoleI, TorusCore.floorChart_holeI (xor s true) (norm_gauge_exp s hz _)]
  have hb : ((TorusCore.sI : ℝ), Complex.exp (((-2 * (Real.pi - vL thF) : ℝ) : ℂ) * Complex.I) * gaugeNormal s z) =
      bandPar s z (Real.pi - vL thF) := by
    unfold bandPar; congr 1; rw [sI_eq]; ring
  rw [hb, bandChart_bandPar s hz, show 2 * Real.pi - (Real.pi - vL thF) = TorusCore.sI by rw [sI_eq]; ring,
    TorusCore.bandX_sI]
  congr 3
  unfold gR; rw [sI_eq]; ring

/-- **The floor chart at hole III**: the band chart of the forced parameter, `(3/4, loopOf z + gB3)`. -/
theorem floorChart_holeIII_floor {z : closedBall (0 : ℂ) 2} (hz : ‖(z : ℂ)‖ = 2) :
    TorusCore.floorChart (lnInv s (refHoleIII s s z)) =
      (((3 / 4 : ℝ) : AddCircle (1 : ℝ)), loopOf z hz + ((gB3 s : ℝ) : AddCircle (1 : ℝ))) := by
  rw [lnInv_refHoleIII, TorusCore.floorChart_holeIII (xor s true) (norm_gauge_exp s hz _)]
  have hb : ((TorusCore.sIII : ℝ), Complex.exp (((-2 * vR thF : ℝ) : ℂ) * Complex.I) * gaugeNormal s z) =
      bandPar s z (vR thF) := by
    unfold bandPar; congr 1; rw [sIII_eq]
  rw [hb, bandChart_bandPar s hz, show 2 * Real.pi - vR thF = TorusCore.sIII by rw [sIII_eq],
    TorusCore.bandX_sIII]
  congr 3
  unfold gB3; rw [sIII_eq]; ring

/-! ### The vertical shear `W` -/

section shear

variable (kW : ℤ)

/-- The forced band slope of the shear profile. -/
def gSlope : ℝ := -(nuC s) * (2 * (TorusCore.sIII - TorusCore.sI)) / Real.pi

/-- **The shear profile on one period `[-1/4, 3/4]`.** It is `1/4` near the corner column `|X| ≤ 1/40`, the forced
band value on `[1/4, 3/4]`, and linear in between, with net turn `kW`. -/
def G0 (x : ℝ) : ℝ :=
  (gB3 s - kW) + (1 / 4 - (gB3 s - kW)) * clampI ((x + 1 / 4) / (9 / 40)) +
    (gR s - 1 / 4) * clampI ((x - 1 / 40) / (9 / 40)) + gSlope s * max (x - 1 / 4) 0

theorem continuous_G0 : Continuous (G0 s kW) := by
  unfold G0; have := continuous_clampI; fun_prop

theorem G0_corner {x : ℝ} (h1 : -1 / 40 ≤ x) (h2 : x ≤ 1 / 40) : G0 s kW x = 1 / 4 := by
  unfold G0
  rw [clampI_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), clampI_of_nonpos (by
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith), max_eq_right (by linarith)]
  ring

theorem G0_quarter : G0 s kW (1 / 4) = gR s := by
  unfold G0
  rw [clampI_of_one_le (by norm_num), clampI_of_one_le (by norm_num), max_eq_left (by norm_num)]
  ring

theorem G0_neg_quarter : G0 s kW (-1 / 4) = gB3 s - kW := by
  unfold G0
  rw [clampI_of_nonpos (by norm_num), clampI_of_nonpos (by norm_num), max_eq_right (by norm_num)]
  ring

theorem G0_band {x : ℝ} (h1 : 1 / 4 ≤ x) :
    G0 s kW x = nuC s * (2 * Real.pi - TorusCore.bandXinv x) / Real.pi := by
  unfold G0 gR gSlope TorusCore.bandXinv
  rw [clampI_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
    clampI_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), max_eq_left (by linarith)]
  field_simp
  ring

theorem G0_three_quarter : G0 s kW (3 / 4) = gB3 s := by
  rw [G0_band s kW (by norm_num)]
  unfold gB3 TorusCore.bandXinv
  ring

/-- The periodic part of the shear profile. -/
def P0 (x : ℝ) : ℝ := G0 s kW x - kW * x

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem P0_period : P0 s kW (-1 / 4) = P0 s kW (-1 / 4 + 1) := by
  unfold P0
  rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num, G0_neg_quarter, G0_three_quarter]
  ring

/-- **The shear profile**: `G (x + 1) = G x + kW`. -/
def Gsh (x : ℝ) : ℝ := kW * x + AddCircle.liftIco 1 (-1 / 4) (P0 s kW) (x : AddCircle (1 : ℝ))

theorem continuous_Gsh : Continuous (Gsh s kW) := by
  unfold Gsh
  have hc := AddCircle.liftIco_continuous (P0_period s kW)
    (by unfold P0; exact ((continuous_G0 s kW).sub (by fun_prop)).continuousOn)
  exact (continuous_const.mul continuous_id).add (hc.comp (AddCircle.continuous_mk' 1))

theorem Gsh_add_one (x : ℝ) : Gsh s kW (x + 1) = Gsh s kW x + kW := by
  unfold Gsh
  rw [AddCircle.coe_add_period]
  ring

theorem Gsh_eq {x : ℝ} (h1 : -1 / 4 ≤ x) (h2 : x < 3 / 4) : Gsh s kW x = G0 s kW x := by
  unfold Gsh
  rw [AddCircle.liftIco_coe_apply ⟨h1, by linarith⟩]
  unfold P0; ring

/-- **The vertical shear `W` of the torus model**, with net turn `kW`. -/
def Wsh : Tor ≃ₜ Tor := TorusCore.vShearTor (Gsh s kW) (continuous_Gsh s kW) (Gsh_add_one s kW)

theorem Wsh_symm_π (z : ℂ) : (Wsh s kW).symm (π z) = π (z - ((Gsh s kW z.re : ℝ) : ℂ) * Complex.I) := by
  rw [Homeomorph.symm_apply_eq, Wsh, TorusCore.vShearTor_π]
  congr 1
  unfold TorusCore.vShear
  simp

end shear

/-! ### The normalized pants map -/

section lambda

variable (kW : ℤ) (h : HRegion s)

theorem lift_rep (t : AddCircle (1 : ℝ)) : ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ (y : AddCircle (1 : ℝ)) = t := by
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hm := toIcoMod_mem_Ico one_pos 0 y₀
  refine ⟨toIcoMod one_pos 0 y₀, hm.1, by simpa using hm.2, ?_⟩
  apply TorusCore.coe_eq_coe_iff_int.mpr
  refine ⟨-(toIcoDiv one_pos 0 y₀), ?_⟩
  rw [toIcoMod, zsmul_eq_mul]; push_cast; ring

theorem frac_rep (y : ℝ) : ∃ y0 : ℝ, 0 ≤ y0 ∧ y0 < 1 ∧ ∃ k : ℤ, y = y0 + k := by
  have hm := toIcoMod_mem_Ico one_pos 0 y
  refine ⟨toIcoMod one_pos 0 y, hm.1, by simpa using hm.2, toIcoDiv one_pos 0 y, ?_⟩
  rw [toIcoMod]; simp

theorem mem_Kpage_of {X Y : ℝ} (hX1 : -1 / 4 ≤ X) (hX2 : X ≤ 1 / 4) (hY0 : 0 ≤ Y) (hY1 : Y < 1)
    (hd : 1 / 40 ≤ ‖(⟨X, Y⟩ : ℂ) - OutsideCells.Target.c0‖) : (⟨X, Y⟩ : ℂ) ∈ Kpage := by
  rcases le_total Y (1 / 2) with hY | hY
  · exact Or.inl ⟨hX1, hX2, hY0, hY⟩
  · refine Or.inr ⟨⟨hX1, hX2, hY, hY1.le⟩, ?_⟩
    rw [mem_ball, dist_eq_norm, not_lt]; exact hd

/-- **A floor page point, sheared back, lands in the kept page part of the torus model.** -/
theorem Wsym_floor_mem {q : ℂ} (hq : q ∈ TorusCore.floorPage) :
    (Wsh s kW).symm (TorusCore.floorChart q) ∈ π '' Kpage := by
  have hm : TorusCore.floorChart q ∈ TorusCore.floorChart '' TorusCore.floorPage := ⟨q, hq, rfl⟩
  rw [TorusCore.image_floorChart] at hm
  obtain ⟨w, ⟨hw1, hw2, hw3⟩, hwe⟩ := hm
  rw [← hwe, Wsh_symm_π]
  obtain ⟨y0, hy0, hy1, k, hk⟩ := frac_rep (w.im - Gsh s kW w.re)
  have hr := abs_le.mp hw1
  have him := abs_le.mp hw2
  refine ⟨⟨w.re, y0⟩, mem_Kpage_of (by linarith [hr.1]) hr.2 hy0 hy1 ?_, ?_⟩
  · by_contra hlt
    have hlt' := not_le.mp hlt
    have hsq := OutsideCells.Target.normSq_sub_c0 (⟨w.re, y0⟩ : ℂ)
    simp only at hsq
    have h0 := norm_nonneg ((⟨w.re, y0⟩ : ℂ) - OutsideCells.Target.c0)
    have hlt2 : w.re ^ 2 + (y0 - 3 / 4) ^ 2 < 1 / 1600 := by nlinarith
    have hre : -1 / 40 ≤ w.re ∧ w.re ≤ 1 / 40 := by constructor <;> nlinarith [sq_nonneg (y0 - 3 / 4)]
    have hy : |y0 - 3 / 4| < 1 / 40 := by
      rw [abs_lt]; constructor <;> nlinarith [sq_nonneg w.re]
    have hG : Gsh s kW w.re = 1 / 4 := by
      rw [Gsh_eq s kW (by linarith) (by linarith), G0_corner s kW hre.1 hre.2]
    rw [hG] at hk
    have hy' := abs_lt.mp hy
    have hk' : k = -1 := by
      have h1 : k < 0 := by exact_mod_cast (show (k : ℝ) < 0 by linarith [him.2, hy'.1])
      have h2 : -2 < k := by exact_mod_cast (show (-2 : ℝ) < k by linarith [him.1, hy'.2])
      omega
    subst hk'
    push_cast at hk
    have : w.im = y0 - 3 / 4 := by linarith
    rw [this] at hw3
    linarith
  · apply TorusCore.π_eq_π_iff.mpr
    refine ⟨0, -k, ?_⟩
    apply Complex.ext
    · simp
    · simp; linarith

/-- The kept torus point of a reference pants point. -/
theorem lam_mem {q : ℂ} (hq : q ∈ refPants) :
    (Wsh s kW).symm (TorusCore.floorChart (lnInv s q)) ∈ π '' Kpage :=
  Wsym_floor_mem s kW (by rw [floorPage_eq_refPants]; exact lnInv_mem s hq)

open Classical in
/-- **The normalized pants map** `Λ_n = Gtor ∘ W⁻¹ ∘ floorChart ∘ levelNormal θF⁻¹`. -/
def lamN (q : ℂ) : Page s :=
  if hq : q ∈ refPants then Gtor s h ⟨_, lam_mem s kW hq⟩ else basePt s

theorem lamN_of_mem {q : ℂ} (hq : q ∈ refPants) : lamN s kW h q = Gtor s h ⟨_, lam_mem s kW hq⟩ := by
  unfold lamN; rw [dite_eq_left hq]

theorem Gtor_eq {p : Tor} (hp : p ∈ π '' Kpage) {w : ℂ} (hw : w ∈ Kpage) (he : p = π w) :
    Gtor s h ⟨p, hp⟩ = gK s h w := by
  subst he; exact Gtor_π s h hw

theorem lnInv_far {q : ℂ} (hq : ‖q‖ = 8) : lnInv s q = q := by
  have h1 : 1 / 4 ≤ ‖q - 1‖ := by have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith
  have h2 : 1 / 4 ≤ ‖q - (-1)‖ := by have := norm_sub_norm_le q (-1); rw [norm_neg, norm_one] at this; linarith
  unfold lnInv
  rw [holeTwist_of_far 1 _ h1, holeTwist_of_far (-1) _ h2]

/-- **`Λ_n` is a planar pants map with the receipt 53 markings**, for the gauge `rN = s`. -/
def lamNMap : PantsMap s s where
  toFun := lamN s kW h
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : refPants.domRestrict (lamN s kW h) = fun q : refPants => Gtor s h ⟨_, lam_mem s kW q.2⟩ := by
      funext q; exact lamN_of_mem s kW h q.2
    rw [he]
    have hc := TorusCore.continuousOn_floorChart.comp_continuous
      ((continuous_lnInv s).comp (continuous_subtype_val (p := fun q : ℂ => q ∈ refPants)))
      (fun q => by rw [floorPage_eq_refPants]; exact lnInv_mem s q.2)
    exact (continuous_Gtor s h).comp (Continuous.subtype_mk ((Wsh s kW).symm.continuous.comp hc) _)
  injOn := by
    intro q hq q' hq' he
    rw [lamN_of_mem s kW h hq, lamN_of_mem s kW h hq'] at he
    have h1 := congrArg Subtype.val (Gtor_injective s h he)
    have h2 := (Wsh s kW).symm.injective h1
    have h3 := TorusCore.injOn_floorChart (by rw [floorPage_eq_refPants]; exact lnInv_mem s hq)
      (by rw [floorPage_eq_refPants]; exact lnInv_mem s hq') h2
    exact lnInv_injective s h3
  mem_kept := by
    intro q hq
    rw [lamN_of_mem s kW h hq, ← range_Gtor s h]
    exact ⟨_, rfl⟩
  outer := by
    intro q hq
    have hmem : q ∈ refPants := by
      rw [← floorPage_eq_refPants]
      refine ⟨hq.le, ?_, ?_⟩
      · have := norm_sub_norm_le q 1; rw [norm_one] at this; linarith
      · have := norm_sub_norm_le q (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith
    rw [lamN_of_mem s kW h hmem]
    have hp : (Wsh s kW).symm (TorusCore.floorChart (lnInv s q)) = π (OutsideCells.Target.c0 + (5 * q)⁻¹) := by
      rw [lnInv_far s hq, TorusCore.floorChart_ring (by rw [hq]; norm_num) hq.le, TorusCore.ringChart,
        TorusCore.ringLift, Wsh_symm_π]
      have hn : ‖(5 * q)⁻¹‖ = 1 / 40 := by rw [norm_inv, norm_mul, hq]; norm_num
      have hre := abs_le.mp ((Complex.abs_re_le_norm (5 * q)⁻¹).trans hn.le)
      rw [Gsh_eq s kW (by linarith) (by linarith), G0_corner s kW (by linarith [hre.1]) hre.2]
      apply TorusCore.π_eq_π_iff.mpr
      refine ⟨0, -1, ?_⟩
      apply Complex.ext
      · simp [OutsideCells.Target.c0]
      · simp [OutsideCells.Target.c0]; ring
    rw [Gtor_eq s h _ (Or.inr (corner_mem_Oreg hq)) hp]
    exact gK_corner s h hq
  holeI := by
    intro z hz
    rw [lamN_of_mem s kW h (refHoleI_mem (s := s) s z hz)]
    obtain ⟨Y, hY0, hY1, hYe⟩ := lift_rep (loopOf z hz)
    have hp : (Wsh s kW).symm (TorusCore.floorChart (lnInv s (refHoleI s s z))) = π ⟨1 / 4, Y⟩ := by
      rw [floorChart_holeI_floor s hz]
      have h1 : ((((1 / 4 : ℝ)) : AddCircle (1 : ℝ)), loopOf z hz + ((gR s : ℝ) : AddCircle (1 : ℝ))) =
          π ⟨1 / 4, Y + gR s⟩ := by
        unfold TorusCore.π; simp only; rw [← hYe]; rfl
      rw [h1, Wsh_symm_π]
      simp only
      rw [Gsh_eq s kW (by norm_num) (by norm_num), G0_quarter]
      congr 1; apply Complex.ext <;> simp
    have hm : (⟨1 / 4, Y⟩ : ℂ) ∈ Kpage := mem_Kpage_of (by norm_num) le_rfl hY0 hY1 (by
      unfold OutsideCells.Target.c0
      have := Complex.abs_re_le_norm ((⟨1 / 4, Y⟩ : ℂ) - ⟨0, 3 / 4⟩)
      simp only [Complex.sub_re] at this
      norm_num at this ⊢; linarith)
    rw [Gtor_eq s h _ hm hp, gK_right s h hY0 hY1.le, hYe]
  holeIII := by
    intro z hz
    rw [lamN_of_mem s kW h (refHoleIII_mem (s := s) s z hz)]
    obtain ⟨Y, hY0, hY1, hYe⟩ := lift_rep (loopOf z hz)
    have hp : (Wsh s kW).symm (TorusCore.floorChart (lnInv s (refHoleIII s s z))) = π ⟨-1 / 4, Y⟩ := by
      rw [floorChart_holeIII_floor s hz]
      have h1 : ((((3 / 4 : ℝ)) : AddCircle (1 : ℝ)), loopOf z hz + ((gB3 s : ℝ) : AddCircle (1 : ℝ))) =
          π ⟨-1 / 4, Y + gB3 s⟩ := by
        unfold TorusCore.π; simp only; rw [← hYe]
        refine Prod.ext ?_ ?_
        · apply TorusCore.coe_eq_coe_iff_int.mpr; exact ⟨1, by push_cast; ring⟩
        · push_cast; rfl
      rw [h1, Wsh_symm_π]
      simp only
      rw [Gsh_eq s kW (by norm_num) (by norm_num), G0_neg_quarter]
      apply TorusCore.π_eq_π_iff.mpr
      refine ⟨0, kW, ?_⟩
      apply Complex.ext
      · simp
      · simp; ring
    have hm : (⟨-1 / 4, Y⟩ : ℂ) ∈ Kpage := mem_Kpage_of le_rfl (by norm_num) hY0 hY1 (by
      unfold OutsideCells.Target.c0
      have := Complex.abs_re_le_norm ((⟨-1 / 4, Y⟩ : ℂ) - ⟨0, 3 / 4⟩)
      simp only [Complex.sub_re] at this
      norm_num at this ⊢; linarith)
    rw [Gtor_eq s h _ hm hp, gK_left s h hY0 hY1.le, hYe]

end lambda

end Poincare4D.ActualBoundaryPsi
