import TubeGlue
import LocalLevelUnclasp

/-!
# An explicit chart of the standard Whitehead tube

A chart `tubeChart : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ)` of a thin tube around a smoothing of the
standard level-clasped loop `levelLoop`, with explicit inverse.  Source parameter `s` (global, `u = (s : Angle)`):

* arc I (`s ∈ [sW4, sW1]`): graph over the circle, unwrapped coordinate `ΘI s = 4 s - 3π + 3/4` from `-15/128` to
  `2π + 15/128`, core `WI` (`i/4`, then the connector to `1/4` near `θ = 3/8`), frame turning from `π/2` to `0`;
* hook A (`s ∈ [sW1, sW2]`): a flattened half-ellipse in the plane `(θ, Re w)` around `(15/128, 0)`, tip at `θ = 1/8`;
* arc III (`s ∈ [sW2, sW3]`): the mirror strand, unwrapped coordinate `ΘIII s = 9π - 3/4 - 4 s`, core `-WI`;
* hook B (`s ∈ [sW3, sW4 + 2π]`): the half-ellipse in the plane `(θ, Im w)` around `(-15/128, 0)`, tip at `θ = -1/8`.

The arcs are split at `θ̃ = π - 1/4` (graph charts cover less than a full turn); the walls between arcs and hooks are
handled by `junction`, and the four junction charts are glued by `glueCharts` with the explicit inverse `tubeG`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real Filter

attribute [local instance] Classical.propDecidable

/-! ### Constants -/

/-- Source radius and cross-section scale. -/
def wtR : ℝ := 3
def wtr : ℝ := 1 / 256
/-- Flattening of the hooks. -/
def wtε : ℝ := 1 / 32
/-- Hook centres. -/
def θA : ℝ := 15 / 128
def θB : ℝ := -(15 / 128)
/-- Walls (global source parameter). -/
def sW4 : ℝ := 3 * π / 4 - 111 / 512
def sW1 : ℝ := 5 * π / 4 - 81 / 512
def sW2 : ℝ := 7 * π / 4 - 111 / 512
def sW3 : ℝ := 9 * π / 4 - 81 / 512
/-- Splits of the arcs. -/
def mI : ℝ := π - 1 / 4
def mIII : ℝ := 2 * π - 1 / 8
/-- Length of a hook in the source parameter and its angular speed. -/
def LH : ℝ := π / 2 - 15 / 256
def κH : ℝ := π / LH
/-- Margin. -/
def wδ : ℝ := 1 / 64
/-- Centres of the pieces. -/
def cIa : ℝ := (sW4 + mI) / 2
def cIb : ℝ := (mI + sW1) / 2
def cA : ℝ := sW1 + LH / 2
def cIIIa : ℝ := (sW2 + mIII) / 2
def cIIIb : ℝ := (mIII + sW3) / 2
def cB : ℝ := sW3 + LH / 2
/-- Half-widths of the arc pieces. -/
def hS : ℝ := π / 8 - 1 / 1024
def hL : ℝ := π / 8 + 63 / 1024
/-- Half-width of the hook pieces. -/
def hH : ℝ := LH / 2 + wδ

theorem pi_gt' : 2 ≤ π := Real.two_le_pi
theorem pi_lt' : π ≤ 4 := Real.pi_le_four

theorem LH_pos : 0 < LH := by unfold LH; linarith [pi_gt']
theorem κH_mul_LH : κH * LH = π := by unfold κH; rw [div_mul_cancel₀ _ LH_pos.ne']
theorem κH_pos : 0 < κH := div_pos Real.pi_pos LH_pos
theorem κH_gt : 2 < κH := by
  unfold κH; rw [lt_div_iff₀ LH_pos]; unfold LH; linarith [pi_gt']
theorem κH_lt : κH < 3 := by
  unfold κH; rw [div_lt_iff₀ LH_pos]; unfold LH; linarith [pi_gt']

theorem cIa_eq : cIa = 7 * π / 8 - 239 / 1024 := by unfold cIa sW4 mI; ring
theorem cIb_eq : cIb = 9 * π / 8 - 209 / 1024 := by unfold cIb mI sW1; ring
theorem cA_eq : cA = 3 * π / 2 - 3 / 16 := by unfold cA sW1 LH; ring
theorem cIIIa_eq : cIIIa = 15 * π / 8 - 175 / 1024 := by unfold cIIIa sW2 mIII; ring
theorem cIIIb_eq : cIIIb = 17 * π / 8 - 145 / 1024 := by unfold cIIIb mIII sW3; ring
theorem cB_eq : cB = 5 * π / 2 - 3 / 16 := by unfold cB sW3 LH; ring

/-! ### The core curve and the frame of the arcs -/

/-- Connector parameter: `0` up to `θ̃ = 3/8 - 1/128`, `1` from `3/8 + 1/128`. -/
def kapS (θ : ℝ) : ℝ := clamp01 ((θ - (3 / 8 - 1 / 128)) * 64)

/-- Core of arc I as a function of the unwrapped circle coordinate. -/
def WI (θ : ℝ) : ℂ := liq + (kapS θ : ℂ) * (lq - liq)

/-- Frame angle of arc I: `π/2` up to `θ̃ = 1/2`, `0` from `θ̃ = 1`. -/
def AI (θ : ℝ) : ℝ := π / 2 * (1 - clamp01 (2 * (θ - 1 / 2)))

theorem continuous_kapS : Continuous kapS :=
  continuous_clamp01.comp ((continuous_id.sub continuous_const).mul continuous_const)

theorem continuous_WI : Continuous WI :=
  continuous_const.add ((Complex.continuous_ofReal.comp continuous_kapS).mul continuous_const)

theorem continuous_AI : Continuous AI :=
  continuous_const.mul (continuous_const.sub (continuous_clamp01.comp
    (continuous_const.mul (continuous_id.sub continuous_const))))

theorem WI_of_le {θ : ℝ} (h : θ ≤ 3 / 8 - 1 / 128) : WI θ = liq := by
  unfold WI kapS
  rw [clamp01_of_nonpos (by nlinarith)]
  simp

theorem WI_of_ge {θ : ℝ} (h : 3 / 8 + 1 / 128 ≤ θ) : WI θ = lq := by
  unfold WI kapS
  rw [clamp01_of_one_le (by nlinarith)]
  simp

theorem AI_of_le {θ : ℝ} (h : θ ≤ 1 / 2) : AI θ = π / 2 := by
  unfold AI
  rw [clamp01_of_nonpos (by linarith)]
  ring

theorem AI_of_ge {θ : ℝ} (h : 1 ≤ θ) : AI θ = 0 := by
  unfold AI
  rw [clamp01_of_one_le (by linarith)]
  ring

theorem WI_re (θ : ℝ) : (WI θ).re = kapS θ / 4 := by
  simp [WI, lq, liq]
  ring

theorem WI_im (θ : ℝ) : (WI θ).im = (1 - kapS θ) / 4 := by
  simp [WI, lq, liq]
  ring

theorem WI_re_add_im (θ : ℝ) : (WI θ).re + (WI θ).im = 1 / 4 := by
  rw [WI_re, WI_im]; ring

/-! ### The pieces -/

/-- An arc piece: the graph tube over the source arc `(c - h, c + h)` with unwrapped circle coordinate
`Θc + lam (s - c)`, core `W` and frame angle `A` (functions of the unwrapped coordinate). -/
def arcPiece (c h Θc lam : ℝ) (W : ℝ → ℂ) (A : ℝ → ℝ) (cj : Bool) (hW : Continuous W) (hA : Continuous A)
    (hlam : lam ≠ 0) (hrange : |lam| * h ≤ π) (hhπ : h < π) : GraphTubeData where
  c := (c : Real.Angle)
  u₀ := (Θc : Real.Angle)
  a := -h
  b := h
  lam := lam
  wc t := W (Θc + lam * t)
  α t := A (Θc + lam * t)
  cj := cj
  r := wtr
  R := wtR
  ha := by linarith
  hb := hhπ
  hlam := hlam
  hrange t ht := by
    rw [abs_mul]
    have ht' : |t| < h := abs_lt.2 ⟨ht.1, ht.2⟩
    calc |lam| * |t| < |lam| * h := mul_lt_mul_of_pos_left ht' (abs_pos.2 hlam)
      _ ≤ π := hrange
  hwc := hW.comp (continuous_const.add (continuous_const.mul continuous_id))
  hα := hA.comp (continuous_const.add (continuous_const.mul continuous_id))
  hr := by norm_num [wtr]

/-- The arc map at unwrapped coordinate `θ`. -/
def arcMap (W : ℝ → ℂ) (A : ℝ → ℝ) (cj : Bool) (θ : ℝ) (ζ : ℂ) : Real.Angle × ℂ :=
  ((θ : Real.Angle), W θ + (wtr : ℂ) * frameMap (A θ) cj ζ)

theorem arcPiece_toFun' {c h Θc lam : ℝ} {W : ℝ → ℂ} {A : ℝ → ℝ} {cj : Bool} {hW : Continuous W}
    {hA : Continuous A} {hlam : lam ≠ 0} {hrange : |lam| * h ≤ π} {hhπ : h < π}
    (x : Real.Angle × ℂ) {t : ℝ} (ht : (x.1 - (c : Real.Angle)).toReal = t) :
    (arcPiece c h Θc lam W A cj hW hA hlam hrange hhπ).toFun' x = arcMap W A cj (Θc + lam * t) x.2 := by
  unfold GraphTubeData.toFun' arcMap
  simp only [arcPiece]
  rw [ht, Real.Angle.coe_add]

theorem arcPiece_src {c h Θc lam : ℝ} {W : ℝ → ℂ} {A : ℝ → ℝ} {cj : Bool} {hW : Continuous W}
    {hA : Continuous A} {hlam : lam ≠ 0} {hrange : |lam| * h ≤ π} {hhπ : h < π}
    (x : Real.Angle × ℂ) : x ∈ (arcPiece c h Θc lam W A cj hW hA hlam hrange hhπ).src ↔
      (x.1 - (c : Real.Angle)).toReal ∈ Ioo (-h) h ∧ ‖x.2‖ < wtR := Iff.rfl

theorem hS_pos : 0 < hS := by unfold hS; linarith [pi_gt']
theorem hL_pos : 0 < hL := by unfold hL; linarith [pi_gt']
theorem hS_lt : hS < π := by unfold hS; linarith [pi_gt']
theorem hL_lt : hL < π := by unfold hL; linarith [pi_gt']
theorem four_hS : |(4 : ℝ)| * hS ≤ π := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; unfold hS; linarith [pi_gt']
theorem four_hL : |(4 : ℝ)| * hL ≤ π := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; unfold hL; linarith [pi_gt']
theorem neg_four_hS : |(-4 : ℝ)| * hS ≤ π := by
  rw [abs_of_neg (by norm_num : (-4 : ℝ) < 0)]; unfold hS; linarith [pi_gt']
theorem neg_four_hL : |(-4 : ℝ)| * hL ≤ π := by
  rw [abs_of_neg (by norm_num : (-4 : ℝ) < 0)]; unfold hL; linarith [pi_gt']

/-- Unwrapped circle coordinates of the arcs. -/
def ΘI (s : ℝ) : ℝ := 4 * s - 3 * π + 3 / 4
def ΘIII (s : ℝ) : ℝ := 9 * π - 3 / 4 - 4 * s

/-- Core and frame of arc III. -/
def WIII (θ : ℝ) : ℂ := -WI θ
def AIII (θ : ℝ) : ℝ := π + AI θ

theorem continuous_WIII : Continuous WIII := continuous_WI.neg
theorem continuous_AIII : Continuous AIII := continuous_const.add continuous_AI

def pIa : GraphTubeData :=
  arcPiece cIa hS (ΘI cIa) 4 WI AI false continuous_WI continuous_AI (by norm_num) four_hS hS_lt
def pIb : GraphTubeData :=
  arcPiece cIb hL (ΘI cIb) 4 WI AI false continuous_WI continuous_AI (by norm_num) four_hL hL_lt
def pIIIa : GraphTubeData :=
  arcPiece cIIIa hL (ΘIII cIIIa) (-4) WIII AIII true continuous_WIII continuous_AIII (by norm_num)
    neg_four_hL hL_lt
def pIIIb : GraphTubeData :=
  arcPiece cIIIb hS (ΘIII cIIIb) (-4) WIII AIII true continuous_WIII continuous_AIII (by norm_num)
    neg_four_hS hS_lt

theorem ΘI_add (c t : ℝ) : ΘI c + 4 * t = ΘI (c + t) := by unfold ΘI; ring
theorem ΘIII_add (c t : ℝ) : ΘIII c + -4 * t = ΘIII (c + t) := by unfold ΘIII; ring

theorem hH_lt : hH < π := by unfold hH LH wδ; linarith [pi_gt']

theorem hook_hφ (κ : ℝ) (hκ : |κ| = κH) : ∀ t ∈ Ioo (-hH) hH, |0 + κ * t - 0| < π := by
  intro t ht
  have ht' : |t| < hH := abs_lt.2 ⟨ht.1, ht.2⟩
  rw [zero_add, sub_zero, abs_mul, hκ]
  calc κH * |t| < κH * hH := mul_lt_mul_of_pos_left ht' κH_pos
    _ = π / 2 + κH / 64 := by unfold hH wδ; rw [mul_add, mul_div_assoc', κH_mul_LH]; ring
    _ < π := by linarith [κH_lt, pi_gt']

def pHA : PolarData where
  c := (cA : Real.Angle)
  a := -hH
  b := hH
  φ₀ := 0
  κ := -κH
  φm := 0
  θc := (θA : Real.Angle)
  wc := 0
  hookB := false
  ε := wtε
  ρ := 1 / 4
  r := wtr
  R := wtR
  ha := by linarith [hH_lt]
  hb := hH_lt
  hκ := by linarith [κH_pos]
  hφ := hook_hφ (-κH) (by rw [abs_neg, abs_of_pos κH_pos])
  hε := by norm_num [wtε]
  hr := by norm_num [wtr]
  hR := by norm_num [wtR]
  hrR := by norm_num [wtr, wtR]
  hρπ := by rw [abs_of_pos (by norm_num [wtε])]; norm_num [wtε, wtr, wtR]; linarith [pi_gt']

def pHB : PolarData where
  c := (cB : Real.Angle)
  a := -hH
  b := hH
  φ₀ := 0
  κ := κH
  φm := 0
  θc := (θB : Real.Angle)
  wc := 0
  hookB := true
  ε := -wtε
  ρ := 1 / 4
  r := wtr
  R := wtR
  ha := by linarith [hH_lt]
  hb := hH_lt
  hκ := κH_pos.ne'
  hφ := hook_hφ κH (abs_of_pos κH_pos)
  hε := by norm_num [wtε]
  hr := by norm_num [wtr]
  hR := by norm_num [wtR]
  hrR := by norm_num [wtr, wtR]
  hρπ := by rw [abs_neg, abs_of_pos (by norm_num [wtε])]; norm_num [wtε, wtr, wtR]; linarith [pi_gt']

/-! ### Piece formulas in the global source parameter -/

theorem coe_two_pi_add (y : ℝ) : ((2 * π + y : ℝ) : Real.Angle) = (y : Real.Angle) := by
  rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, zero_add]

theorem frameMap_zero_false (ζ : ℂ) : frameMap 0 false ζ = ζ := by
  simp [frameMap]

theorem frameMap_pi_div_two_false (ζ : ℂ) : frameMap (π / 2) false ζ = Complex.I * ζ := by
  unfold frameMap
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

theorem frameMap_pi_true (ζ : ℂ) : frameMap π true ζ = -(starRingEnd ℂ) ζ := by
  unfold frameMap
  simp only [↓reduceIte]
  rw [Complex.exp_pi_mul_I]
  ring

theorem frameMap_three_pi_div_two_true (ζ : ℂ) :
    frameMap (π + π / 2) true ζ = -(Complex.I * (starRingEnd ℂ) ζ) := by
  unfold frameMap
  simp only [↓reduceIte]
  rw [show ((π + π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + π / 2 * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

theorem pIa_apply {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cIa)
    (h2 : s - cIa ≤ π) : pIa.toFun' x = arcMap WI AI false (ΘI s) x.2 := by
  have ht : (x.1 - (cIa : Real.Angle)).toReal = s - cIa := by rw [hx]; exact toReal_coe_sub_coe h1 h2
  unfold pIa
  rw [arcPiece_toFun' x ht, ΘI_add, add_sub_cancel]

theorem pIb_apply {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cIb)
    (h2 : s - cIb ≤ π) : pIb.toFun' x = arcMap WI AI false (ΘI s) x.2 := by
  have ht : (x.1 - (cIb : Real.Angle)).toReal = s - cIb := by rw [hx]; exact toReal_coe_sub_coe h1 h2
  unfold pIb
  rw [arcPiece_toFun' x ht, ΘI_add, add_sub_cancel]

theorem pIIIa_apply {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cIIIa)
    (h2 : s - cIIIa ≤ π) : pIIIa.toFun' x = arcMap WIII AIII true (ΘIII s) x.2 := by
  have ht : (x.1 - (cIIIa : Real.Angle)).toReal = s - cIIIa := by rw [hx]; exact toReal_coe_sub_coe h1 h2
  unfold pIIIa
  rw [arcPiece_toFun' x ht, ΘIII_add, add_sub_cancel]

theorem pIIIb_apply {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cIIIb)
    (h2 : s - cIIIb ≤ π) : pIIIb.toFun' x = arcMap WIII AIII true (ΘIII s) x.2 := by
  have ht : (x.1 - (cIIIb : Real.Angle)).toReal = s - cIIIb := by rw [hx]; exact toReal_coe_sub_coe h1 h2
  unfold pIIIb
  rw [arcPiece_toFun' x ht, ΘIII_add, add_sub_cancel]

theorem mem_pIa_src {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : cIa - hS < s)
    (h2 : s < cIa + hS) (hζ : ‖x.2‖ < wtR) : x ∈ pIa.src := by
  have hlt := hS_lt
  refine ⟨?_, hζ⟩
  show (x.1 - (cIa : Real.Angle)).toReal ∈ Ioo (-hS) hS
  rw [hx, toReal_coe_sub_coe (by linarith) (by linarith)]
  exact ⟨by linarith, by linarith⟩

theorem mem_pIb_src {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : cIb - hL < s)
    (h2 : s < cIb + hL) (hζ : ‖x.2‖ < wtR) : x ∈ pIb.src := by
  have hlt := hL_lt
  refine ⟨?_, hζ⟩
  show (x.1 - (cIb : Real.Angle)).toReal ∈ Ioo (-hL) hL
  rw [hx, toReal_coe_sub_coe (by linarith) (by linarith)]
  exact ⟨by linarith, by linarith⟩

theorem mem_pIIIa_src {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : cIIIa - hL < s)
    (h2 : s < cIIIa + hL) (hζ : ‖x.2‖ < wtR) : x ∈ pIIIa.src := by
  have hlt := hL_lt
  refine ⟨?_, hζ⟩
  show (x.1 - (cIIIa : Real.Angle)).toReal ∈ Ioo (-hL) hL
  rw [hx, toReal_coe_sub_coe (by linarith) (by linarith)]
  exact ⟨by linarith, by linarith⟩

theorem mem_pIIIb_src {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : cIIIb - hS < s)
    (h2 : s < cIIIb + hS) (hζ : ‖x.2‖ < wtR) : x ∈ pIIIb.src := by
  have hlt := hS_lt
  refine ⟨?_, hζ⟩
  show (x.1 - (cIIIb : Real.Angle)).toReal ∈ Ioo (-hS) hS
  rw [hx, toReal_coe_sub_coe (by linarith) (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- Polar angles of the hooks. -/
def φA (s : ℝ) : ℝ := -κH * (s - cA)
def φB (s : ℝ) : ℝ := κH * (s - cB)

theorem pHA_angT (t : ℝ) : pHA.angT t = -κH * t := by show 0 + -κH * t = -κH * t; ring
theorem pHB_angT (t : ℝ) : pHB.angT t = κH * t := by show 0 + κH * t = κH * t; ring

theorem pHA_toReal {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cA)
    (h2 : s - cA ≤ π) : (x.1 - pHA.c).toReal = s - cA := by
  show (x.1 - (cA : Real.Angle)).toReal = s - cA
  rw [hx]; exact toReal_coe_sub_coe h1 h2

theorem pHB_toReal {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cB)
    (h2 : s - cB ≤ π) : (x.1 - pHB.c).toReal = s - cB := by
  show (x.1 - (cB : Real.Angle)).toReal = s - cB
  rw [hx]; exact toReal_coe_sub_coe h1 h2

theorem mem_pHA_src {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : cA - hH < s)
    (h2 : s < cA + hH) (hζ : ‖x.2‖ < wtR) : x ∈ pHA.src := by
  have hlt := hH_lt
  refine ⟨?_, hζ⟩
  rw [pHA_toReal hx (by linarith) (by linarith)]
  show s - cA ∈ Ioo (-hH) hH
  exact ⟨by linarith, by linarith⟩

theorem mem_pHB_src {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : cB - hH < s)
    (h2 : s < cB + hH) (hζ : ‖x.2‖ < wtR) : x ∈ pHB.src := by
  have hlt := hH_lt
  refine ⟨?_, hζ⟩
  rw [pHB_toReal hx (by linarith) (by linarith)]
  show s - cB ∈ Ioo (-hH) hH
  exact ⟨by linarith, by linarith⟩

theorem pHA_apply {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cA)
    (h2 : s - cA ≤ π) : pHA.toFun' x =
      ((θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * x.2.re) * Real.cos (φA s)) : ℝ) : Real.Angle),
        (((1 / 4 + wtr * x.2.re) * Real.sin (φA s) : ℝ) : ℂ) + ((wtr * x.2.im : ℝ) : ℂ) * Complex.I) := by
  have ht := pHA_toReal hx h1 h2
  show (pHA.θc + ((pHA.ε * (pHA.dOf x.2 * Real.cos (pHA.angT (x.1 - pHA.c).toReal)) : ℝ) : Real.Angle),
    pHA.wc + ((pHA.dOf x.2 * Real.sin (pHA.angT (x.1 - pHA.c).toReal) : ℝ) : ℂ) * eV pHA.hookB +
      ((pHA.r * x.2.im : ℝ) : ℂ) * nV pHA.hookB) = _
  rw [ht]
  refine Prod.ext ?_ ?_
  · show (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * x.2.re) * Real.cos (0 + -κH * (s - cA))) : ℝ) :
      Real.Angle) = _
    rw [zero_add]; rfl
  · show (0 : ℂ) + (((1 / 4 + wtr * x.2.re) * Real.sin (0 + -κH * (s - cA)) : ℝ) : ℂ) * eV false +
      ((wtr * x.2.im : ℝ) : ℂ) * nV false = _
    simp [eV, nV, φA]

theorem pHB_apply {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : -π < s - cB)
    (h2 : s - cB ≤ π) : pHB.toFun' x =
      ((θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * x.2.re) * Real.cos (φB s)) : ℝ) : Real.Angle),
        (((1 / 4 + wtr * x.2.re) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I - ((wtr * x.2.im : ℝ) : ℂ)) := by
  have ht := pHB_toReal hx h1 h2
  show (pHB.θc + ((pHB.ε * (pHB.dOf x.2 * Real.cos (pHB.angT (x.1 - pHB.c).toReal)) : ℝ) : Real.Angle),
    pHB.wc + ((pHB.dOf x.2 * Real.sin (pHB.angT (x.1 - pHB.c).toReal) : ℝ) : ℂ) * eV pHB.hookB +
      ((pHB.r * x.2.im : ℝ) : ℂ) * nV pHB.hookB) = _
  rw [ht]
  refine Prod.ext ?_ ?_
  · show (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * x.2.re) * Real.cos (0 + κH * (s - cB))) : ℝ) :
      Real.Angle) = _
    rw [zero_add]; rfl
  · show (0 : ℂ) + (((1 / 4 + wtr * x.2.re) * Real.sin (0 + κH * (s - cB)) : ℝ) : ℂ) * eV true +
      ((wtr * x.2.im : ℝ) : ℂ) * nV true = _
    simp [eV, nV, φB]
    ring

theorem φA_sW1 : φA sW1 = π / 2 := by
  unfold φA cA
  rw [show sW1 - (sW1 + LH / 2) = -(LH / 2) by ring, show -κH * -(LH / 2) = κH * LH / 2 by ring, κH_mul_LH]

theorem φA_sW2 : φA sW2 = -(π / 2) := by
  have h : sW2 = sW1 + LH := by unfold sW2 sW1 LH; ring
  unfold φA cA
  rw [h, show sW1 + LH - (sW1 + LH / 2) = LH / 2 by ring, show -κH * (LH / 2) = -(κH * LH / 2) by ring, κH_mul_LH]

theorem φB_sW3 : φB sW3 = -(π / 2) := by
  unfold φB cB
  rw [show sW3 - (sW3 + LH / 2) = -(LH / 2) by ring, show κH * -(LH / 2) = -(κH * LH / 2) by ring, κH_mul_LH]

theorem φB_sW4 : φB (sW4 + 2 * π) = π / 2 := by
  have h : sW4 + 2 * π = sW3 + LH := by unfold sW4 sW3 LH; ring
  unfold φB cB
  rw [h, show sW3 + LH - (sW3 + LH / 2) = LH / 2 by ring, show κH * (LH / 2) = κH * LH / 2 by ring, κH_mul_LH]

theorem ΘI_sW1 : ΘI sW1 = 2 * π + θA := by unfold ΘI sW1 θA; ring
theorem ΘI_sW4 : ΘI sW4 = θB := by unfold ΘI sW4 θB; ring
theorem ΘIII_sW2 : ΘIII sW2 = 2 * π + θA := by unfold ΘIII sW2 θA; ring
theorem ΘIII_sW3 : ΘIII sW3 = θB := by unfold ΘIII sW3 θB; ring
theorem ΘI_mI : ΘI mI = mI := by unfold ΘI mI; ring
theorem ΘIII_mIII : ΘIII mIII = mI := by unfold ΘIII mIII mI; ring

/-! ### Agreement on the walls and on the arc overlaps -/

theorem wall_W1 {x : Real.Angle × ℂ} (hx : x.1 = (sW1 : Real.Angle)) : pHA.toFun' x = pIb.toFun' x := by
  have hp := pi_gt'
  rw [pHA_apply hx (by unfold cA LH; linarith) (by unfold cA LH; linarith),
    pIb_apply hx (by unfold cIb mI sW1; linarith) (by unfold cIb mI sW1; linarith), φA_sW1,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  unfold arcMap
  rw [ΘI_sW1, WI_of_ge (by unfold θA; linarith), AI_of_ge (by unfold θA; linarith), frameMap_zero_false,
    coe_two_pi_add]
  refine Prod.ext ?_ ?_
  · simp
  · apply Complex.ext <;> simp [lq]

theorem wall_W2 {x : Real.Angle × ℂ} (hx : x.1 = (sW2 : Real.Angle)) : pHA.toFun' x = pIIIa.toFun' x := by
  have hp := pi_gt'
  have hsW : sW2 = sW1 + LH := by unfold sW2 sW1 LH; ring
  rw [pHA_apply hx (by unfold cA; rw [hsW]; unfold LH; linarith) (by unfold cA; rw [hsW]; unfold LH; linarith),
    pIIIa_apply hx (by unfold cIIIa mIII sW2; linarith) (by unfold cIIIa mIII sW2; linarith), φA_sW2,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  unfold arcMap
  rw [ΘIII_sW2]
  unfold WIII AIII
  rw [WI_of_ge (by unfold θA; linarith), AI_of_ge (by unfold θA; linarith), add_zero, frameMap_pi_true,
    coe_two_pi_add]
  refine Prod.ext ?_ ?_
  · simp
  · apply Complex.ext <;> simp [lq]
    ring

theorem wall_W3 {x : Real.Angle × ℂ} (hx : x.1 = (sW3 : Real.Angle)) : pHB.toFun' x = pIIIb.toFun' x := by
  have hp := pi_gt'
  rw [pHB_apply hx (by unfold cB LH; linarith) (by unfold cB LH; linarith),
    pIIIb_apply hx (by unfold cIIIb mIII sW3; linarith) (by unfold cIIIb mIII sW3; linarith), φB_sW3,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  unfold arcMap
  rw [ΘIII_sW3]
  unfold WIII AIII
  rw [WI_of_le (by unfold θB; norm_num), AI_of_le (by unfold θB; norm_num), frameMap_three_pi_div_two_true]
  refine Prod.ext ?_ ?_
  · simp
  · apply Complex.ext <;> simp [liq]
    ring

theorem wall_W4 {x : Real.Angle × ℂ} (hx : x.1 = (sW4 : Real.Angle)) : pHB.toFun' x = pIa.toFun' x := by
  have hp := pi_gt'
  have hx' : x.1 = ((sW4 + 2 * π : ℝ) : Real.Angle) := by rw [hx, add_comm, coe_two_pi_add]
  have hsW : sW4 + 2 * π = sW3 + LH := by unfold sW4 sW3 LH; ring
  rw [pHB_apply hx' (by unfold cB; rw [hsW]; unfold LH; linarith) (by unfold cB; rw [hsW]; unfold LH; linarith),
    pIa_apply hx (by unfold cIa mI sW4; linarith) (by unfold cIa mI sW4; linarith), φB_sW4,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  unfold arcMap
  rw [ΘI_sW4, WI_of_le (by unfold θB; norm_num), AI_of_le (by unfold θB; norm_num), frameMap_pi_div_two_false]
  refine Prod.ext ?_ ?_
  · simp
  · apply Complex.ext <;> simp [liq]

theorem overlap_I {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : mI - wδ < s)
    (h2 : s < mI + wδ) : pIa.toFun' x = pIb.toFun' x := by
  have hp := pi_gt'
  rw [pIa_apply hx (by unfold cIa mI sW4 at *; unfold wδ at *; linarith)
      (by unfold cIa mI sW4 at *; unfold wδ at *; linarith),
    pIb_apply hx (by unfold cIb mI sW1 at *; unfold wδ at *; linarith)
      (by unfold cIb mI sW1 at *; unfold wδ at *; linarith)]

theorem overlap_III {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : mIII - wδ < s)
    (h2 : s < mIII + wδ) : pIIIa.toFun' x = pIIIb.toFun' x := by
  have hp := pi_gt'
  rw [pIIIa_apply hx (by unfold cIIIa mIII sW2 at *; unfold wδ at *; linarith)
      (by unfold cIIIa mIII sW2 at *; unfold wδ at *; linarith),
    pIIIb_apply hx (by unfold cIIIb mIII sW3 at *; unfold wδ at *; linarith)
      (by unfold cIIIb mIII sW3 at *; unfold wδ at *; linarith)]

/-! ### Slabs, sides and side lemmas -/

/-- The slab `{lo < (θ - c).toReal < hi, ‖ζ‖ < R}`. -/
def wslab (c lo hi : ℝ) : Set (Real.Angle × ℂ) :=
  {x | (x.1 - (c : Real.Angle)).toReal ∈ Ioo lo hi ∧ ‖x.2‖ < wtR}

theorem isOpen_wslab (c lo hi : ℝ) (hhi : hi ≤ π) : IsOpen (wslab c lo hi) := by
  have hS : IsOpen {p : Real.Angle × ℂ | p.1 - (c : Real.Angle) ≠ π} :=
    isOpen_ne_fun (continuous_fst.sub continuous_const) continuous_const
  have hcont : ContinuousOn (fun p : Real.Angle × ℂ => ((p.1 - (c : Real.Angle)).toReal, ‖p.2‖))
      {p : Real.Angle × ℂ | p.1 - (c : Real.Angle) ≠ π} := fun p hp =>
    ((GraphTubeData.continuousAt_toReal_fst_sub _ hp).prodMk continuous_snd.norm.continuousAt).continuousWithinAt
  have heq : wslab c lo hi = {p : Real.Angle × ℂ | p.1 - (c : Real.Angle) ≠ π} ∩
      (fun p : Real.Angle × ℂ => ((p.1 - (c : Real.Angle)).toReal, ‖p.2‖)) ⁻¹' (Ioo lo hi ×ˢ Iio wtR) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, h2⟩
      intro hπ
      rw [hπ, Real.Angle.toReal_pi] at h1
      linarith [h1.2]
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage hS (isOpen_Ioo.prod isOpen_Iio)

theorem hookd_bounds {ζ : ℂ} (h : ‖ζ‖ < wtR) : 0 < 1 / 4 + wtr * ζ.re ∧ 1 / 4 + wtr * ζ.re < 1 := by
  have h' : ‖ζ‖ < 3 := h
  have hre := abs_le.1 ((Complex.abs_re_le_norm ζ).trans h'.le)
  unfold wtr
  constructor <;> linarith [hre.1, hre.2]

theorem κH_half : κH * (LH / 2 + 1 / 128) = π / 2 + κH / 128 := by
  have := κH_mul_LH
  linear_combination (1 / 2) * this

theorem cos_hook_nonneg_iff {σ : ℝ} (h1 : -wδ < σ) (h2 : σ < LH / 2 + 1 / 128) :
    0 ≤ Real.cos (π / 2 - κH * σ) ↔ 0 ≤ σ := by
  have hκ := κH_pos
  have hκ3 := κH_lt
  have hp := pi_gt'
  constructor
  · intro hc
    by_contra hneg
    have hσ : σ < 0 := not_le.1 hneg
    have hm : κH * σ < 0 := mul_neg_of_pos_of_neg hκ hσ
    have hw : κH * (-σ) < κH * wδ := mul_lt_mul_of_pos_left (by linarith) hκ
    have hlt : Real.cos (π / 2 - κH * σ) < 0 := by
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · linarith
      · unfold wδ at hw; linarith
    linarith
  · intro hσ
    apply Real.cos_nonneg_of_mem_Icc
    have hm : 0 ≤ κH * σ := mul_nonneg hκ.le hσ
    have hu : κH * σ < κH * (LH / 2 + 1 / 128) := mul_lt_mul_of_pos_left h2 hκ
    rw [κH_half] at hu
    constructor <;> linarith

theorem cos_hook_nonneg_iff' {σ : ℝ} (h1 : -(LH / 2 + 1 / 128) < σ) (h2 : σ < wδ) :
    0 ≤ Real.cos (π / 2 + κH * σ) ↔ σ ≤ 0 := by
  have h := cos_hook_nonneg_iff (σ := -σ) (by linarith) (by linarith)
  rw [show π / 2 - κH * -σ = π / 2 + κH * σ by ring] at h
  rw [h]
  constructor <;> intro h' <;> linarith

theorem epsA_mem_iff {d c : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hc : c ≤ 1) :
    wtε * (d * c) ∈ Icc 0 (1 / 8) ↔ 0 ≤ c := by
  have hε : (0 : ℝ) < wtε := by norm_num [wtε]
  constructor
  · rintro ⟨h0, -⟩
    by_contra hneg
    have : wtε * (d * c) < 0 := mul_neg_of_pos_of_neg hε (mul_neg_of_pos_of_neg hd0 (not_le.1 hneg))
    linarith
  · intro hc0
    refine ⟨mul_nonneg hε.le (mul_nonneg hd0.le hc0), ?_⟩
    have : d * c ≤ 1 := by nlinarith
    unfold wtε; nlinarith

theorem epsB_mem_iff {d c : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hc : c ≤ 1) :
    -wtε * (d * c) ∈ Icc (-(1 / 8)) 0 ↔ 0 ≤ c := by
  have h := epsA_mem_iff hd0 hd1 hc
  rw [← h]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

theorem toReal_coe_mem_Icc_iff {y : ℝ} (h1 : -π - 1 / 2 < y) (h2 : y < 1 / 16) :
    (y : Real.Angle).toReal ∈ Icc 0 (1 / 8) ↔ 0 ≤ y := by
  have hp := pi_gt'
  rcases lt_or_ge (-π) y with hy | hy
  · rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨hy, by linarith⟩]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by linarith⟩
  · have hc : (y : Real.Angle) = ((y + 2 * π : ℝ) : Real.Angle) := by
      rw [add_comm, coe_two_pi_add]
    rw [hc, Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩]
    constructor
    · rintro ⟨-, h⟩; linarith
    · intro h; linarith

theorem toReal_coe_mem_Icc_neg_iff {y : ℝ} (h1 : -(1 / 16) < y) (h2 : y < π) :
    (y : Real.Angle).toReal ∈ Icc (-(1 / 8)) 0 ↔ y ≤ 0 := by
  have hp := pi_gt'
  rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, h2.le⟩]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by linarith, h⟩

theorem sub_coe_θA (y : ℝ) : (((2 * π + (θA + y) : ℝ) : Real.Angle) - (θA : Real.Angle)) = (y : Real.Angle) := by
  rw [coe_two_pi_add, ← Real.Angle.coe_sub, add_sub_cancel_left]

theorem sub_coe_θB (y : ℝ) : (((θB + y : ℝ) : Real.Angle) - (θB : Real.Angle)) = (y : Real.Angle) := by
  rw [← Real.Angle.coe_sub, add_sub_cancel_left]

/-- The hook-A target band and the hook-B target band. -/
def tA : Set (Real.Angle × ℂ) := {q | (q.1 - (θA : Real.Angle)).toReal ∈ Icc 0 (1 / 8)}
def tB : Set (Real.Angle × ℂ) := {q | (q.1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0}

/-! ### Junction 1: hook A after the wall `sW1`, arc Ib before -/

def lo1 : ℝ := mI - wδ / 2 - sW1
def hi1 : ℝ := cA + wδ / 2 - sW1
def U1 : Set (Real.Angle × ℂ) := wslab sW1 lo1 hi1
def s1 : Set (Real.Angle × ℂ) := {x | 0 ≤ Real.Angle.sin (x.1 - (sW1 : Real.Angle))}

theorem hi1_eq : hi1 = LH / 2 + 1 / 128 := by unfold hi1 cA wδ; ring
theorem lo1_eq : lo1 = -(π / 4) - 51 / 512 := by unfold lo1 mI wδ sW1; ring
theorem hi1_le : hi1 ≤ π := by rw [hi1_eq]; unfold LH; linarith [pi_gt']

theorem H1 : ∀ x ∈ pHA.chart.source ∩ U1, pHA.chart x ∈ tA ↔ x ∈ s1 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo1_eq, hi1_eq] at hσ
  set σ := (x.1 - (sW1 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW1 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW1 - cA = -(LH / 2) := by unfold cA; ring
  have ht := pHA_toReal hx1 (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1])
    (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.2])
  have hsrc := hxs.1
  rw [ht] at hsrc
  have hsrc' : sW1 + σ - cA ∈ Ioo (-hH) hH := hsrc
  rw [add_sub_right_comm, hc] at hsrc'
  have hσ1 : -wδ < σ := by unfold hH at hsrc'; linarith [hsrc'.1]
  show ((pHA.toFun' x).1 - pHA.θc).toReal ∈ Icc 0 (1 / 8) ↔ 0 ≤ Real.Angle.sin (x.1 - (sW1 : Real.Angle))
  rw [PolarData.toReal_toFun' hxs, ht, pHA_angT, sin_nonneg_iff_toReal_nonneg, ← hσdef]
  rw [show -κH * (sW1 + σ - cA) = π / 2 - κH * σ by
    rw [add_sub_right_comm, hc]; have := κH_mul_LH; linear_combination (1 / 2) * this]
  obtain ⟨hd0, hd1⟩ := hookd_bounds hxs.2
  rw [← cos_hook_nonneg_iff hσ1 hσ.2]
  exact epsA_mem_iff hd0 hd1 (Real.cos_le_one _)

theorem H1' : ∀ x ∈ pIb.chart.source ∩ U1, pIb.chart x ∈ tA ↔ x ∈ s1 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo1_eq, hi1_eq] at hσ
  set σ := (x.1 - (sW1 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW1 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW1 - cIb = π / 8 + 47 / 1024 := by unfold cIb mI sW1; ring
  have h1 : -π < sW1 + σ - cIb := by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1]
  have h2 : sW1 + σ - cIb ≤ π := by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.2]
  have hsrc : (x.1 - (cIb : Real.Angle)).toReal ∈ Ioo (-hL) hL := hxs.1
  rw [hx1, toReal_coe_sub_coe h1 h2, add_sub_right_comm, hc] at hsrc
  have hσ2 : σ < wδ := by unfold hL wδ at *; linarith [hsrc.2]
  show ((pIb.toFun' x).1 - (θA : Real.Angle)).toReal ∈ Icc 0 (1 / 8) ↔
    0 ≤ Real.Angle.sin (x.1 - (sW1 : Real.Angle))
  rw [pIb_apply hx1 h1 h2, sin_nonneg_iff_toReal_nonneg, ← hσdef]
  show ((((ΘI (sW1 + σ)) : ℝ) : Real.Angle) - (θA : Real.Angle)).toReal ∈ Icc 0 (1 / 8) ↔ 0 ≤ σ
  rw [show ΘI (sW1 + σ) = 2 * π + (θA + 4 * σ) by unfold ΘI sW1 θA; ring, sub_coe_θA,
    toReal_coe_mem_Icc_iff (by linarith [hσ.1]) (by unfold wδ at hσ2; linarith)]
  constructor <;> intro h <;> linarith

theorem hfr1 : U1 ∩ frontier s1 ⊆ pHA.chart.source ∩ pIb.chart.source := by
  rintro x ⟨hxU, hxf⟩
  have hp := pi_gt'
  have hx : x.1 = (sW1 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonneg_subset _ hxf) (by linarith [hxU.1.2, hi1_le])
  refine ⟨mem_pHA_src (s := sW1) hx (by unfold cA hH wδ LH; linarith) (by unfold cA hH wδ LH; linarith) hxU.2,
    mem_pIb_src (s := sW1) hx (by unfold cIb hL mI sW1; linarith) (by unfold cIb hL mI sW1; linarith) hxU.2⟩

theorem heq1 : ∀ x ∈ U1 ∩ frontier s1, pHA.chart x = pIb.chart x := by
  rintro x ⟨hxU, hxf⟩
  have hx : x.1 = (sW1 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonneg_subset _ hxf) (by linarith [hxU.1.2, hi1_le])
  exact wall_W1 hx

/-- **Junction chart at the wall `sW1`.** -/
def E1 : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  junction pHA.chart pIb.chart U1 (isOpen_wslab _ _ _ hi1_le) s1 tA H1 H1' hfr1 heq1

/-! ### Junction 2: hook A before the wall `sW2`, arc IIIa after -/

def lo2 : ℝ := cA - wδ / 2 - sW2
def hi2 : ℝ := mIII + wδ / 2 - sW2
def U2 : Set (Real.Angle × ℂ) := wslab sW2 lo2 hi2
def s2 : Set (Real.Angle × ℂ) := {x | Real.Angle.sin (x.1 - (sW2 : Real.Angle)) ≤ 0}

theorem sW2_eq : sW2 = cA + LH / 2 := by unfold sW2 cA sW1 LH; ring
theorem lo2_eq : lo2 = -(LH / 2 + 1 / 128) := by unfold lo2 wδ; rw [sW2_eq]; ring
theorem hi2_eq : hi2 = π / 4 + 51 / 512 := by unfold hi2 mIII wδ sW2; ring
theorem hi2_le : hi2 ≤ π := by rw [hi2_eq]; linarith [pi_gt']

theorem H2 : ∀ x ∈ pHA.chart.source ∩ U2, pHA.chart x ∈ tA ↔ x ∈ s2 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo2_eq, hi2_eq] at hσ
  set σ := (x.1 - (sW2 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW2 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW2 - cA = LH / 2 := by rw [sW2_eq]; ring
  have ht := pHA_toReal hx1 (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1])
    (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.2])
  have hsrc := hxs.1
  rw [ht] at hsrc
  have hsrc' : sW2 + σ - cA ∈ Ioo (-hH) hH := hsrc
  rw [add_sub_right_comm, hc] at hsrc'
  have hσ2 : σ < wδ := by unfold hH at hsrc'; linarith [hsrc'.2]
  show ((pHA.toFun' x).1 - pHA.θc).toReal ∈ Icc 0 (1 / 8) ↔ Real.Angle.sin (x.1 - (sW2 : Real.Angle)) ≤ 0
  rw [PolarData.toReal_toFun' hxs, ht, pHA_angT, sin_nonpos_iff_toReal_nonpos (by
    rw [← hσdef]; linarith [hσ.2]), ← hσdef]
  rw [show -κH * (sW2 + σ - cA) = -(π / 2 + κH * σ) by
    rw [add_sub_right_comm, hc]; have := κH_mul_LH; linear_combination (-1 / 2) * this, Real.cos_neg]
  obtain ⟨hd0, hd1⟩ := hookd_bounds hxs.2
  rw [← cos_hook_nonneg_iff' hσ.1 hσ2]
  exact epsA_mem_iff hd0 hd1 (Real.cos_le_one _)

theorem H2' : ∀ x ∈ pIIIa.chart.source ∩ U2, pIIIa.chart x ∈ tA ↔ x ∈ s2 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo2_eq, hi2_eq] at hσ
  set σ := (x.1 - (sW2 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW2 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW2 - cIIIa = -(π / 8 + 47 / 1024) := by unfold cIIIa mIII sW2; ring
  have h1 : -π < sW2 + σ - cIIIa := by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1]
  have h2 : sW2 + σ - cIIIa ≤ π := by rw [add_sub_right_comm, hc]; linarith [hσ.2]
  have hsrc : (x.1 - (cIIIa : Real.Angle)).toReal ∈ Ioo (-hL) hL := hxs.1
  rw [hx1, toReal_coe_sub_coe h1 h2, add_sub_right_comm, hc] at hsrc
  have hσ1 : -wδ < σ := by unfold hL wδ at *; linarith [hsrc.1]
  show ((pIIIa.toFun' x).1 - (θA : Real.Angle)).toReal ∈ Icc 0 (1 / 8) ↔
    Real.Angle.sin (x.1 - (sW2 : Real.Angle)) ≤ 0
  rw [pIIIa_apply hx1 h1 h2, sin_nonpos_iff_toReal_nonpos (by rw [← hσdef]; linarith [hσ.2]), ← hσdef]
  show ((((ΘIII (sW2 + σ)) : ℝ) : Real.Angle) - (θA : Real.Angle)).toReal ∈ Icc 0 (1 / 8) ↔ σ ≤ 0
  rw [show ΘIII (sW2 + σ) = 2 * π + (θA + -4 * σ) by unfold ΘIII sW2 θA; ring, sub_coe_θA,
    toReal_coe_mem_Icc_iff (by linarith [hσ.2]) (by unfold wδ at hσ1; linarith)]
  constructor <;> intro h <;> linarith

theorem hfr2 : U2 ∩ frontier s2 ⊆ pHA.chart.source ∩ pIIIa.chart.source := by
  rintro x ⟨hxU, hxf⟩
  have hp := pi_gt'
  have hx : x.1 = (sW2 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonpos_subset _ hxf) (by linarith [hxU.1.2, hi2_le])
  refine ⟨mem_pHA_src (s := sW2) hx (by rw [sW2_eq]; unfold hH wδ LH; linarith)
    (by rw [sW2_eq]; unfold hH wδ LH; linarith) hxU.2,
    mem_pIIIa_src (s := sW2) hx (by unfold cIIIa hL mIII sW2; linarith) (by unfold cIIIa hL mIII sW2; linarith)
      hxU.2⟩

theorem heq2 : ∀ x ∈ U2 ∩ frontier s2, pHA.chart x = pIIIa.chart x := by
  rintro x ⟨hxU, hxf⟩
  have hx : x.1 = (sW2 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonpos_subset _ hxf) (by linarith [hxU.1.2, hi2_le])
  exact wall_W2 hx

/-- **Junction chart at the wall `sW2`.** -/
def E2 : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  junction pHA.chart pIIIa.chart U2 (isOpen_wslab _ _ _ hi2_le) s2 tA H2 H2' hfr2 heq2

/-! ### Junction 3: hook B after the wall `sW3`, arc IIIb before -/

def lo3 : ℝ := mIII - wδ / 2 - sW3
def hi3 : ℝ := cB + wδ / 2 - sW3
def U3 : Set (Real.Angle × ℂ) := wslab sW3 lo3 hi3
def s3 : Set (Real.Angle × ℂ) := {x | 0 ≤ Real.Angle.sin (x.1 - (sW3 : Real.Angle))}

theorem hi3_eq : hi3 = LH / 2 + 1 / 128 := by unfold hi3 cB wδ; ring
theorem lo3_eq : lo3 = -(π / 4) + 13 / 512 := by unfold lo3 mIII wδ sW3; ring
theorem hi3_le : hi3 ≤ π := by rw [hi3_eq]; unfold LH; linarith [pi_gt']

theorem H3 : ∀ x ∈ pHB.chart.source ∩ U3, pHB.chart x ∈ tB ↔ x ∈ s3 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo3_eq, hi3_eq] at hσ
  set σ := (x.1 - (sW3 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW3 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW3 - cB = -(LH / 2) := by unfold cB; ring
  have ht := pHB_toReal hx1 (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1])
    (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.2])
  have hsrc := hxs.1
  rw [ht] at hsrc
  have hsrc' : sW3 + σ - cB ∈ Ioo (-hH) hH := hsrc
  rw [add_sub_right_comm, hc] at hsrc'
  have hσ1 : -wδ < σ := by unfold hH at hsrc'; linarith [hsrc'.1]
  show ((pHB.toFun' x).1 - pHB.θc).toReal ∈ Icc (-(1 / 8)) 0 ↔ 0 ≤ Real.Angle.sin (x.1 - (sW3 : Real.Angle))
  rw [PolarData.toReal_toFun' hxs, ht, pHB_angT, sin_nonneg_iff_toReal_nonneg, ← hσdef]
  rw [show κH * (sW3 + σ - cB) = -(π / 2 - κH * σ) by
    rw [add_sub_right_comm, hc]; have := κH_mul_LH; linear_combination (-1 / 2) * this, Real.cos_neg]
  obtain ⟨hd0, hd1⟩ := hookd_bounds hxs.2
  rw [← cos_hook_nonneg_iff hσ1 hσ.2]
  exact epsB_mem_iff hd0 hd1 (Real.cos_le_one _)

theorem H3' : ∀ x ∈ pIIIb.chart.source ∩ U3, pIIIb.chart x ∈ tB ↔ x ∈ s3 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo3_eq, hi3_eq] at hσ
  set σ := (x.1 - (sW3 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW3 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW3 - cIIIb = π / 8 - 17 / 1024 := by unfold cIIIb mIII sW3; ring
  have h1 : -π < sW3 + σ - cIIIb := by rw [add_sub_right_comm, hc]; linarith [hσ.1]
  have h2 : sW3 + σ - cIIIb ≤ π := by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.2]
  have hsrc : (x.1 - (cIIIb : Real.Angle)).toReal ∈ Ioo (-hS) hS := hxs.1
  rw [hx1, toReal_coe_sub_coe h1 h2, add_sub_right_comm, hc] at hsrc
  have hσ2 : σ < wδ := by unfold hS wδ at *; linarith [hsrc.2]
  show ((pIIIb.toFun' x).1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 ↔
    0 ≤ Real.Angle.sin (x.1 - (sW3 : Real.Angle))
  rw [pIIIb_apply hx1 h1 h2, sin_nonneg_iff_toReal_nonneg, ← hσdef]
  show ((((ΘIII (sW3 + σ)) : ℝ) : Real.Angle) - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 ↔ 0 ≤ σ
  rw [show ΘIII (sW3 + σ) = θB + -4 * σ by unfold ΘIII sW3 θB; ring, sub_coe_θB,
    toReal_coe_mem_Icc_neg_iff (by unfold wδ at hσ2; linarith) (by linarith [hσ.1])]
  constructor <;> intro h <;> linarith

theorem hfr3 : U3 ∩ frontier s3 ⊆ pHB.chart.source ∩ pIIIb.chart.source := by
  rintro x ⟨hxU, hxf⟩
  have hp := pi_gt'
  have hx : x.1 = (sW3 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonneg_subset _ hxf) (by linarith [hxU.1.2, hi3_le])
  refine ⟨mem_pHB_src (s := sW3) hx (by unfold cB hH wδ LH; linarith) (by unfold cB hH wδ LH; linarith) hxU.2,
    mem_pIIIb_src (s := sW3) hx (by unfold cIIIb hS mIII sW3; linarith) (by unfold cIIIb hS mIII sW3; linarith)
      hxU.2⟩

theorem heq3 : ∀ x ∈ U3 ∩ frontier s3, pHB.chart x = pIIIb.chart x := by
  rintro x ⟨hxU, hxf⟩
  have hx : x.1 = (sW3 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonneg_subset _ hxf) (by linarith [hxU.1.2, hi3_le])
  exact wall_W3 hx

/-- **Junction chart at the wall `sW3`.** -/
def E3 : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  junction pHB.chart pIIIb.chart U3 (isOpen_wslab _ _ _ hi3_le) s3 tB H3 H3' hfr3 heq3

/-! ### Junction 4: hook B before the wall `sW4 ≡ sW4 + 2π`, arc Ia after -/

def lo4 : ℝ := cB - wδ / 2 - (sW4 + 2 * π)
def hi4 : ℝ := mI + wδ / 2 - sW4
def U4 : Set (Real.Angle × ℂ) := wslab sW4 lo4 hi4
def s4 : Set (Real.Angle × ℂ) := {x | Real.Angle.sin (x.1 - (sW4 : Real.Angle)) ≤ 0}

theorem sW4_eq : sW4 + 2 * π = cB + LH / 2 := by unfold sW4 cB sW3 LH; ring
theorem lo4_eq : lo4 = -(LH / 2 + 1 / 128) := by unfold lo4 wδ; rw [sW4_eq]; ring
theorem hi4_eq : hi4 = π / 4 - 13 / 512 := by unfold hi4 mI wδ sW4; ring
theorem hi4_le : hi4 ≤ π := by rw [hi4_eq]; linarith [pi_gt']

theorem H4 : ∀ x ∈ pHB.chart.source ∩ U4, pHB.chart x ∈ tB ↔ x ∈ s4 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo4_eq, hi4_eq] at hσ
  set σ := (x.1 - (sW4 : Real.Angle)).toReal with hσdef
  have hx0 : x.1 = ((sW4 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hx1 : x.1 = ((sW4 + 2 * π + σ : ℝ) : Real.Angle) := by
    rw [hx0, show sW4 + 2 * π + σ = 2 * π + (sW4 + σ) by ring, coe_two_pi_add]
  have hc : sW4 + 2 * π - cB = LH / 2 := by rw [sW4_eq]; ring
  have ht := pHB_toReal hx1 (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1])
    (by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.2])
  have hsrc := hxs.1
  rw [ht] at hsrc
  have hsrc' : sW4 + 2 * π + σ - cB ∈ Ioo (-hH) hH := hsrc
  rw [add_sub_right_comm, hc] at hsrc'
  have hσ2 : σ < wδ := by unfold hH at hsrc'; linarith [hsrc'.2]
  show ((pHB.toFun' x).1 - pHB.θc).toReal ∈ Icc (-(1 / 8)) 0 ↔ Real.Angle.sin (x.1 - (sW4 : Real.Angle)) ≤ 0
  rw [PolarData.toReal_toFun' hxs, ht, pHB_angT, sin_nonpos_iff_toReal_nonpos (by
    rw [← hσdef]; linarith [hσ.2]), ← hσdef]
  rw [show κH * (sW4 + 2 * π + σ - cB) = π / 2 + κH * σ by
    rw [add_sub_right_comm, hc]; have := κH_mul_LH; linear_combination (1 / 2) * this]
  obtain ⟨hd0, hd1⟩ := hookd_bounds hxs.2
  rw [← cos_hook_nonneg_iff' hσ.1 hσ2]
  exact epsB_mem_iff hd0 hd1 (Real.cos_le_one _)

theorem H4' : ∀ x ∈ pIa.chart.source ∩ U4, pIa.chart x ∈ tB ↔ x ∈ s4 := by
  rintro x ⟨hxs, hxU⟩
  have hp := pi_gt'
  have hσ := hxU.1
  rw [lo4_eq, hi4_eq] at hσ
  set σ := (x.1 - (sW4 : Real.Angle)).toReal with hσdef
  have hx1 : x.1 = ((sW4 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
  have hc : sW4 - cIa = -(π / 8 - 17 / 1024) := by unfold cIa mI sW4; ring
  have h1 : -π < sW4 + σ - cIa := by rw [add_sub_right_comm, hc]; unfold LH at *; linarith [hσ.1]
  have h2 : sW4 + σ - cIa ≤ π := by rw [add_sub_right_comm, hc]; linarith [hσ.2]
  have hsrc : (x.1 - (cIa : Real.Angle)).toReal ∈ Ioo (-hS) hS := hxs.1
  rw [hx1, toReal_coe_sub_coe h1 h2, add_sub_right_comm, hc] at hsrc
  have hσ1 : -wδ < σ := by unfold hS wδ at *; linarith [hsrc.1]
  show ((pIa.toFun' x).1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 ↔
    Real.Angle.sin (x.1 - (sW4 : Real.Angle)) ≤ 0
  rw [pIa_apply hx1 h1 h2, sin_nonpos_iff_toReal_nonpos (by rw [← hσdef]; linarith [hσ.2]), ← hσdef]
  show ((((ΘI (sW4 + σ)) : ℝ) : Real.Angle) - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 ↔ σ ≤ 0
  rw [show ΘI (sW4 + σ) = θB + 4 * σ by unfold ΘI sW4 θB; ring, sub_coe_θB,
    toReal_coe_mem_Icc_neg_iff (by unfold wδ at hσ1; linarith) (by linarith [hσ.2])]
  constructor <;> intro h <;> linarith

theorem hfr4 : U4 ∩ frontier s4 ⊆ pHB.chart.source ∩ pIa.chart.source := by
  rintro x ⟨hxU, hxf⟩
  have hp := pi_gt'
  have hx : x.1 = (sW4 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonpos_subset _ hxf) (by linarith [hxU.1.2, hi4_le])
  have hx' : x.1 = ((sW4 + 2 * π : ℝ) : Real.Angle) := by rw [hx, add_comm, coe_two_pi_add]
  refine ⟨mem_pHB_src hx' (by rw [sW4_eq]; unfold hH wδ LH; linarith) (by rw [sW4_eq]; unfold hH wδ LH; linarith)
    hxU.2, mem_pIa_src (s := sW4) hx (by unfold cIa hS mI sW4; linarith) (by unfold cIa hS mI sW4; linarith) hxU.2⟩

theorem heq4 : ∀ x ∈ U4 ∩ frontier s4, pHB.chart x = pIa.chart x := by
  rintro x ⟨hxU, hxf⟩
  have hx : x.1 = (sW4 : Real.Angle) :=
    eq_of_mem_frontier_sin (frontier_sin_nonpos_subset _ hxf) (by linarith [hxU.1.2, hi4_le])
  exact wall_W4 hx

/-- **Junction chart at the wall `sW4`.** -/
def E4 : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  junction pHB.chart pIa.chart U4 (isOpen_wslab _ _ _ hi4_le) s4 tB H4 H4' hfr4 heq4

end Poincare4D.BingShrinking.Whitehead
