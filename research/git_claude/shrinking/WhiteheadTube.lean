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

/-! ### The global forward map and the global inverse -/

theorem cIa_add_hS : cIa + hS = mI + wδ := by unfold cIa hS mI sW4 wδ; ring
theorem cIa_sub_hS : cIa - hS = sW4 - wδ := by unfold cIa hS mI sW4 wδ; ring
theorem cIb_add_hL : cIb + hL = sW1 + wδ := by unfold cIb hL mI sW1 wδ; ring
theorem cIb_sub_hL : cIb - hL = mI - wδ := by unfold cIb hL mI sW1 wδ; ring
theorem cIIIa_add_hL : cIIIa + hL = mIII + wδ := by unfold cIIIa hL mIII sW2 wδ; ring
theorem cIIIa_sub_hL : cIIIa - hL = sW2 - wδ := by unfold cIIIa hL mIII sW2 wδ; ring
theorem cIIIb_add_hS : cIIIb + hS = sW3 + wδ := by unfold cIIIb hS mIII sW3 wδ; ring
theorem cIIIb_sub_hS : cIIIb - hS = mIII - wδ := by unfold cIIIb hS mIII sW3 wδ; ring
theorem cA_add_hH : cA + hH = sW2 + wδ := by unfold hH; rw [sW2_eq]; ring
theorem cA_sub_hH : cA - hH = sW1 - wδ := by unfold hH cA; ring
theorem cB_add_hH : cB + hH = sW4 + 2 * π + wδ := by unfold hH; rw [sW4_eq]; ring
theorem cB_sub_hH : cB - hH = sW3 - wδ := by unfold hH cB; ring

/-- The global source parameter in the window `(sW4, sW4 + 2π]`. -/
def sOf (u : Real.Angle) : ℝ := (sW4 + π) + (u - ((sW4 + π : ℝ) : Real.Angle)).toReal

theorem sOf_coe {u : Real.Angle} {s : ℝ} (hu : u = (s : Real.Angle)) (h1 : sW4 < s) (h2 : s ≤ sW4 + 2 * π) :
    sOf u = s := by
  unfold sOf
  rw [hu, toReal_coe_sub_coe (by linarith) (by linarith)]
  ring

/-- **The forward map**: the piece selected by the global source parameter. -/
def tubeF (p : Real.Angle × ℂ) : Real.Angle × ℂ :=
  if sOf p.1 ≤ mI then pIa.toFun' p
  else if sOf p.1 < sW1 then pIb.toFun' p
  else if sOf p.1 ≤ sW2 then pHA.toFun' p
  else if sOf p.1 ≤ mIII then pIIIa.toFun' p
  else if sOf p.1 < sW3 then pIIIb.toFun' p
  else pHB.toFun' p

section Order
variable {p : Real.Angle × ℂ} {s : ℝ} (hx : p.1 = (s : Real.Angle))
include hx

theorem tubeF_Ia (h1 : sW4 < s) (h2 : s ≤ mI) : tubeF p = pIa.toFun' p := by
  have hp := pi_gt'
  unfold tubeF
  rw [sOf_coe hx h1 (by unfold mI sW4 at *; linarith)]
  simp only [h2, ↓reduceIte]

theorem tubeF_Ib (h1 : mI < s) (h2 : s < sW1) : tubeF p = pIb.toFun' p := by
  have hp := pi_gt'
  unfold tubeF
  rw [sOf_coe hx (by unfold mI sW4 at *; linarith) (by unfold sW1 sW4 at *; linarith)]
  simp only [not_le.2 h1, h2, ↓reduceIte]

theorem tubeF_HA (h1 : sW1 ≤ s) (h2 : s ≤ sW2) : tubeF p = pHA.toFun' p := by
  have hp := pi_gt'
  have hm : mI < s := by unfold mI sW1 at *; linarith
  unfold tubeF
  rw [sOf_coe hx (by unfold sW1 sW4 at *; linarith) (by unfold sW2 sW4 at *; linarith)]
  simp only [not_le.2 hm, not_lt.2 h1, h2, ↓reduceIte]

theorem tubeF_IIIa (h1 : sW2 < s) (h2 : s ≤ mIII) : tubeF p = pIIIa.toFun' p := by
  have hp := pi_gt'
  have hm : mI < s := by unfold mI sW2 at *; linarith
  have hw : sW1 ≤ s := by unfold sW1 sW2 at *; linarith
  unfold tubeF
  rw [sOf_coe hx (by unfold sW2 sW4 at *; linarith) (by unfold mIII sW4 at *; linarith)]
  simp only [not_le.2 hm, not_lt.2 hw, not_le.2 h1, h2, ↓reduceIte]

theorem tubeF_IIIb (h1 : mIII < s) (h2 : s < sW3) : tubeF p = pIIIb.toFun' p := by
  have hp := pi_gt'
  have hm : mI < s := by unfold mI mIII at *; linarith
  have hw : sW1 ≤ s := by unfold sW1 mIII at *; linarith
  have hw2 : sW2 < s := by unfold sW2 mIII at *; linarith
  unfold tubeF
  rw [sOf_coe hx (by unfold mIII sW4 at *; linarith) (by unfold sW3 sW4 at *; linarith)]
  simp only [not_le.2 hm, not_lt.2 hw, not_le.2 hw2, not_le.2 h1, h2, ↓reduceIte]

theorem tubeF_HB (h1 : sW3 ≤ s) (h2 : s ≤ sW4 + 2 * π) : tubeF p = pHB.toFun' p := by
  have hp := pi_gt'
  have hm : mI < s := by unfold mI sW3 at *; linarith
  have hw : sW1 ≤ s := by unfold sW1 sW3 at *; linarith
  have hw2 : sW2 < s := by unfold sW2 sW3 at *; linarith
  have hm3 : mIII < s := by unfold mIII sW3 at *; linarith
  unfold tubeF
  rw [sOf_coe hx (by unfold sW3 sW4 at *; linarith) h2]
  simp only [not_le.2 hm, not_lt.2 hw, not_le.2 hw2, not_le.2 hm3, not_lt.2 h1, ↓reduceIte]

end Order

/-- Target regions of the hooks. -/
def inRegA (q : Real.Angle × ℂ) : Prop := (q.1 - (θA : Real.Angle)).toReal ∈ Icc 0 (1 / 8) ∧ |q.2.im| < 1 / 8
def inRegB (q : Real.Angle × ℂ) : Prop :=
  (q.1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 ∧ |q.2.re| < 1 / 8
/-- Selection between the two pieces of an arc. -/
def selIa (q : Real.Angle × ℂ) : Prop :=
  (q.1.toReal ∈ Ioo (-(1 / 4)) (1 / 4) ∧ q.2.re < q.2.im) ∨ q.1.toReal ∈ Icc (1 / 4) mI
def selIIIb (q : Real.Angle × ℂ) : Prop :=
  (q.1.toReal ∈ Ioo (-(1 / 4)) (1 / 4) ∧ q.2.im < q.2.re) ∨ q.1.toReal ∈ Icc (1 / 4) mI

/-- **The inverse map** (a decision tree on the target). -/
def tubeG (q : Real.Angle × ℂ) : Real.Angle × ℂ :=
  if inRegA q then pHA.invFun' q
  else if inRegB q then pHB.invFun' q
  else if 0 < q.2.re + q.2.im then (if selIa q then pIa.invFun' q else pIb.invFun' q)
  else (if selIIIb q then pIIIb.invFun' q else pIIIa.invFun' q)

section Decide
variable {q : Real.Angle × ℂ}

theorem tubeG_A (h : inRegA q) : tubeG q = pHA.invFun' q := by
  unfold tubeG; simp only [h, ↓reduceIte]

theorem tubeG_B (hA : ¬inRegA q) (h : inRegB q) : tubeG q = pHB.invFun' q := by
  unfold tubeG; simp only [hA, h, ↓reduceIte]

theorem tubeG_Ia (hA : ¬inRegA q) (hB : ¬inRegB q) (hp : 0 < q.2.re + q.2.im) (h : selIa q) :
    tubeG q = pIa.invFun' q := by
  unfold tubeG; simp only [hA, hB, hp, h, ↓reduceIte]

theorem tubeG_Ib (hA : ¬inRegA q) (hB : ¬inRegB q) (hp : 0 < q.2.re + q.2.im) (h : ¬selIa q) :
    tubeG q = pIb.invFun' q := by
  unfold tubeG; simp only [hA, hB, hp, h, ↓reduceIte]

theorem tubeG_IIIb (hA : ¬inRegA q) (hB : ¬inRegB q) (hp : ¬0 < q.2.re + q.2.im) (h : selIIIb q) :
    tubeG q = pIIIb.invFun' q := by
  unfold tubeG; simp only [hA, hB, hp, h, ↓reduceIte]

theorem tubeG_IIIa (hA : ¬inRegA q) (hB : ¬inRegB q) (hp : ¬0 < q.2.re + q.2.im) (h : ¬selIIIb q) :
    tubeG q = pIIIa.invFun' q := by
  unfold tubeG; simp only [hA, hB, hp, h, ↓reduceIte]

end Decide

/-! ### Location of image points -/

theorem norm_wtr_frame_lt (α : ℝ) (cj : Bool) {ζ : ℂ} (hζ : ‖ζ‖ < wtR) :
    ‖(wtr : ℂ) * frameMap α cj ζ‖ < 3 / 256 := by
  rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
  have h : ‖ζ‖ < 3 := hζ
  unfold wtr
  linarith

theorem arcMap_re_im (W : ℝ → ℂ) (A : ℝ → ℝ) (cj : Bool) (θ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < wtR) :
    |(arcMap W A cj θ ζ).2.re - (W θ).re| < 3 / 256 ∧ |(arcMap W A cj θ ζ).2.im - (W θ).im| < 3 / 256 := by
  have hn := norm_wtr_frame_lt (A θ) cj hζ
  constructor
  · show |(W θ + (wtr : ℂ) * frameMap (A θ) cj ζ).re - (W θ).re| < 3 / 256
    rw [Complex.add_re, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans_lt hn
  · show |(W θ + (wtr : ℂ) * frameMap (A θ) cj ζ).im - (W θ).im| < 3 / 256
    rw [Complex.add_im, add_sub_cancel_left]
    exact (Complex.abs_im_le_norm _).trans_lt hn

theorem arcI_loc {θ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ < wtR) :
    let q := arcMap WI AI false θ ζ;
    1 / 4 - 6 / 256 < q.2.re + q.2.im ∧ q.2.re + q.2.im < 1 / 4 + 6 / 256 ∧
    (3 / 8 + 1 / 128 ≤ θ → 1 / 4 - 3 / 256 < q.2.re ∧ |q.2.im| < 3 / 256) ∧
    (θ ≤ 3 / 8 - 1 / 128 → |q.2.re| < 3 / 256 ∧ 1 / 4 - 3 / 256 < q.2.im) := by
  intro q
  obtain ⟨h1, h2⟩ := arcMap_re_im WI AI false θ hζ
  have hs := WI_re_add_im θ
  rw [abs_lt] at h1 h2
  refine ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2], fun h => ?_, fun h => ?_⟩
  · have hw := WI_of_ge h
    rw [hw] at h1 h2
    simp only [lq, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    exact ⟨by linarith [h1.1], abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  · have hw := WI_of_le h
    rw [hw] at h1 h2
    simp only [liq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h1 h2
    norm_num at h1 h2
    exact ⟨abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1]⟩

theorem arcIII_loc {θ : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ < wtR) :
    let q := arcMap WIII AIII true θ ζ;
    -(1 / 4) - 6 / 256 < q.2.re + q.2.im ∧ q.2.re + q.2.im < -(1 / 4) + 6 / 256 ∧
    (3 / 8 + 1 / 128 ≤ θ → q.2.re < -(1 / 4) + 3 / 256 ∧ |q.2.im| < 3 / 256) ∧
    (θ ≤ 3 / 8 - 1 / 128 → |q.2.re| < 3 / 256 ∧ q.2.im < -(1 / 4) + 3 / 256) := by
  intro q
  obtain ⟨h1, h2⟩ := arcMap_re_im WIII AIII true θ hζ
  have hs := WI_re_add_im θ
  rw [show (WIII θ).re = -(WI θ).re from Complex.neg_re _] at h1
  rw [show (WIII θ).im = -(WI θ).im from Complex.neg_im _] at h2
  rw [abs_lt] at h1 h2
  refine ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2], fun h => ?_, fun h => ?_⟩
  · have hw := WI_of_ge h
    rw [hw] at h1 h2
    simp only [lq, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    exact ⟨by linarith [h1.2], abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  · have hw := WI_of_le h
    rw [hw] at h1 h2
    simp only [liq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h1 h2
    norm_num at h1 h2
    exact ⟨abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.2]⟩

theorem toReal_coe_sub_two_pi {θ : ℝ} (h1 : π < θ) (h2 : θ ≤ 3 * π) : (θ : Real.Angle).toReal = θ - 2 * π := by
  have hc : ((θ - 2 * π : ℝ) : Real.Angle) = (θ : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  rw [← hc, Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩]

theorem pHA_snd_im (x : Real.Angle × ℂ) : (pHA.toFun' x).2.im = wtr * x.2.im := by
  show (pHA.wc + ((pHA.dOf x.2 * Real.sin (pHA.angT (x.1 - pHA.c).toReal) : ℝ) : ℂ) * eV pHA.hookB +
    ((pHA.r * x.2.im : ℝ) : ℂ) * nV pHA.hookB).im = _
  show ((0 : ℂ) + ((pHA.dOf x.2 * Real.sin (pHA.angT (x.1 - pHA.c).toReal) : ℝ) : ℂ) * eV false +
    ((wtr * x.2.im : ℝ) : ℂ) * nV false).im = _
  simp [eV, nV]

theorem pHB_snd_re (x : Real.Angle × ℂ) : (pHB.toFun' x).2.re = -(wtr * x.2.im) := by
  show (pHB.wc + ((pHB.dOf x.2 * Real.sin (pHB.angT (x.1 - pHB.c).toReal) : ℝ) : ℂ) * eV pHB.hookB +
    ((pHB.r * x.2.im : ℝ) : ℂ) * nV pHB.hookB).re = _
  show ((0 : ℂ) + ((pHB.dOf x.2 * Real.sin (pHB.angT (x.1 - pHB.c).toReal) : ℝ) : ℂ) * eV true +
    ((wtr * x.2.im : ℝ) : ℂ) * nV true).re = _
  simp [eV, nV]

theorem abs_wtr_mul_lt {ζ : ℂ} (hζ : ‖ζ‖ < wtR) : |wtr * ζ.im| < 1 / 8 := by
  have h : ‖ζ‖ < 3 := hζ
  have hi := Complex.abs_im_le_norm ζ
  rw [abs_mul, abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
  unfold wtr
  linarith

/-! ### Verification on the junction charts -/

theorem E1_apply_of_mem {x : Real.Angle × ℂ} (hx : x ∈ s1) : E1 x = pHA.toFun' x := by
  unfold E1; exact junction_apply_of_mem _ _ _ _ _ _ _ _ _ _ hx
theorem E1_apply_of_notMem {x : Real.Angle × ℂ} (hx : x ∉ s1) : E1 x = pIb.toFun' x := by
  unfold E1; exact junction_apply_of_notMem _ _ _ _ _ _ _ _ _ _ hx
theorem E2_apply_of_mem {x : Real.Angle × ℂ} (hx : x ∈ s2) : E2 x = pHA.toFun' x := by
  unfold E2; exact junction_apply_of_mem _ _ _ _ _ _ _ _ _ _ hx
theorem E2_apply_of_notMem {x : Real.Angle × ℂ} (hx : x ∉ s2) : E2 x = pIIIa.toFun' x := by
  unfold E2; exact junction_apply_of_notMem _ _ _ _ _ _ _ _ _ _ hx
theorem E3_apply_of_mem {x : Real.Angle × ℂ} (hx : x ∈ s3) : E3 x = pHB.toFun' x := by
  unfold E3; exact junction_apply_of_mem _ _ _ _ _ _ _ _ _ _ hx
theorem E3_apply_of_notMem {x : Real.Angle × ℂ} (hx : x ∉ s3) : E3 x = pIIIb.toFun' x := by
  unfold E3; exact junction_apply_of_notMem _ _ _ _ _ _ _ _ _ _ hx
theorem E4_apply_of_mem {x : Real.Angle × ℂ} (hx : x ∈ s4) : E4 x = pHB.toFun' x := by
  unfold E4; exact junction_apply_of_mem _ _ _ _ _ _ _ _ _ _ hx
theorem E4_apply_of_notMem {x : Real.Angle × ℂ} (hx : x ∉ s4) : E4 x = pIa.toFun' x := by
  unfold E4; exact junction_apply_of_notMem _ _ _ _ _ _ _ _ _ _ hx

theorem not_inRegB_of_re {q : Real.Angle × ℂ} (h : 1 / 8 ≤ |q.2.re|) : ¬inRegB q := fun hB => by
  linarith [hB.2]
theorem not_inRegA_of_im {q : Real.Angle × ℂ} (h : 1 / 8 ≤ |q.2.im|) : ¬inRegA q := fun hA => by
  linarith [hA.2]

/-- A point of the hook-B band is not in the hook-A region. -/
theorem not_inRegA_of_tB {q : Real.Angle × ℂ} (hτ : (q.1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0) :
    ¬inRegA q := by
  rintro ⟨h, -⟩
  have hp := Real.pi_pos
  have hθ : θB - θA = -(30 / 128) := by unfold θA θB; norm_num
  set τ := (q.1 - (θB : Real.Angle)).toReal with hτdef
  have hsh := toReal_sub_coe_shift (θ := q.1) (c₁ := θB) (c₂ := θA) (x := τ) hτdef.symm
    (by linarith [hτ.1, pi_gt']) (by linarith [hτ.2])
  rw [hsh] at h
  linarith [h.1, hτ.2]

theorem hF1 : EqOn tubeF E1 E1.source := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs1⟩ | ⟨⟨hxs, hxU⟩, hxs1⟩
  · rw [E1_apply_of_mem hxs1]
    have hσ := hxU.1
    rw [lo1_eq, hi1_eq] at hσ
    have hσ0 : 0 ≤ (x.1 - (sW1 : Real.Angle)).toReal := (sin_nonneg_iff_toReal_nonneg _).1 hxs1
    set σ := (x.1 - (sW1 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW1 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    exact tubeF_HA hx1 (by linarith) (by rw [sW2_eq]; unfold cA LH at *; linarith [hσ.2])
  · rw [E1_apply_of_notMem hxs1]
    have hσ := hxU.1
    rw [lo1_eq, hi1_eq] at hσ
    have hσ0 : (x.1 - (sW1 : Real.Angle)).toReal < 0 :=
      not_le.1 fun h => hxs1 ((sin_nonneg_iff_toReal_nonneg _).2 h)
    set σ := (x.1 - (sW1 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW1 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    by_cases hm : sW1 + σ ≤ mI
    · rw [tubeF_Ia hx1 (by unfold sW1 sW4 at *; linarith [hσ.1]) hm]
      exact overlap_I hx1 (by unfold sW1 mI wδ at *; linarith [hσ.1]) (by unfold wδ; linarith)
    · exact tubeF_Ib hx1 (not_le.1 hm) (by linarith)

theorem hF4 : EqOn tubeF E4 E4.source := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs4⟩ | ⟨⟨hxs, hxU⟩, hxs4⟩
  · rw [E4_apply_of_mem hxs4]
    have hσ := hxU.1
    rw [lo4_eq, hi4_eq] at hσ
    have hσ0 : (x.1 - (sW4 : Real.Angle)).toReal ≤ 0 :=
      (sin_nonpos_iff_toReal_nonpos (by linarith [hσ.2])).1 hxs4
    set σ := (x.1 - (sW4 : Real.Angle)).toReal
    have hx0 : x.1 = ((sW4 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    have hx1 : x.1 = ((sW4 + 2 * π + σ : ℝ) : Real.Angle) := by
      rw [hx0, show sW4 + 2 * π + σ = 2 * π + (sW4 + σ) by ring, coe_two_pi_add]
    exact tubeF_HB hx1 (by rw [sW4_eq]; unfold cB LH at *; linarith [hσ.1]) (by linarith)
  · rw [E4_apply_of_notMem hxs4]
    have hσ := hxU.1
    rw [lo4_eq, hi4_eq] at hσ
    have hσ0 : 0 < (x.1 - (sW4 : Real.Angle)).toReal :=
      not_le.1 fun h => hxs4 ((sin_nonpos_iff_toReal_nonpos (by linarith [hσ.2])).2 h)
    set σ := (x.1 - (sW4 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW4 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    by_cases hm : sW4 + σ ≤ mI
    · exact tubeF_Ia hx1 (by linarith) hm
    · rw [tubeF_Ib hx1 (not_le.1 hm) (by unfold sW1 sW4 at *; linarith [hσ.2])]
      exact (overlap_I hx1 (by unfold wδ; linarith [not_le.1 hm])
        (by unfold sW4 mI wδ at *; linarith [hσ.2])).symm

theorem hG1 : ∀ x ∈ E1.source, tubeG (E1 x) = x := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs1⟩ | ⟨⟨hxs, hxU⟩, hxs1⟩
  · have hreg : inRegA (pHA.toFun' x) :=
      ⟨(H1 x ⟨hxs, hxU⟩).2 hxs1, by rw [pHA_snd_im]; exact abs_wtr_mul_lt hxs.2⟩
    rw [E1_apply_of_mem hxs1, tubeG_A hreg]
    exact pHA.left_inv'' hxs
  · rw [E1_apply_of_notMem hxs1]
    have hA : ¬inRegA (pIb.toFun' x) := fun h => hxs1 ((H1' x ⟨hxs, hxU⟩).1 h.1)
    have hσ := hxU.1
    rw [lo1_eq, hi1_eq] at hσ
    have hσ0 : (x.1 - (sW1 : Real.Angle)).toReal < 0 :=
      not_le.1 fun h => hxs1 ((sin_nonneg_iff_toReal_nonneg _).2 h)
    set σ := (x.1 - (sW1 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW1 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    have happ := pIb_apply hx1 (by unfold cIb mI sW1 at *; linarith [hσ.1]) (by unfold cIb mI sW1 at *; linarith)
    have hΘ : ΘI (sW1 + σ) = 2 * π + θA + 4 * σ := by unfold ΘI sW1 θA; ring
    have hθge : 3 / 8 + 1 / 128 ≤ ΘI (sW1 + σ) := by rw [hΘ]; unfold θA; linarith [hσ.1]
    obtain ⟨hs1, -, hloc, -⟩ := arcI_loc (θ := ΘI (sW1 + σ)) hxs.2
    obtain ⟨hre, him⟩ := hloc hθge
    rw [← happ] at hs1 hre him
    have hB : ¬inRegB (pIb.toFun' x) := not_inRegB_of_re (by rw [abs_of_pos (by linarith)]; linarith)
    have hpos : 0 < (pIb.toFun' x).2.re + (pIb.toFun' x).2.im := by linarith
    have hfst : (pIb.toFun' x).1 = ((ΘI (sW1 + σ) : ℝ) : Real.Angle) := by rw [happ]; rfl
    by_cases hm : sW1 + σ ≤ mI
    · have hov := overlap_I hx1 (by unfold sW1 mI wδ at *; linarith [hσ.1]) (by unfold wδ; linarith)
      have hsel : selIa (pIb.toFun' x) := by
        right
        have hΘle : ΘI (sW1 + σ) ≤ mI := by rw [← ΘI_mI]; unfold ΘI; linarith
        rw [hfst, Real.Angle.toReal_coe_eq_self_iff.2 ⟨by rw [hΘ]; unfold θA; linarith [hσ.1],
          by unfold mI at hΘle; linarith⟩]
        exact ⟨by rw [hΘ]; unfold θA; linarith [hσ.1], hΘle⟩
      rw [tubeG_Ia hA hB hpos hsel, ← hov]
      exact pIa.left_inv'' (mem_pIa_src hx1 (by rw [cIa_sub_hS]; unfold sW1 sW4 wδ at *; linarith [hσ.1])
        (by rw [cIa_add_hS]; unfold wδ; linarith) hxs.2)
    · have hsel : ¬selIa (pIb.toFun' x) := by
        rintro (⟨-, h⟩ | h)
        · rw [abs_lt] at him; linarith [him.2]
        · have hΘgt : mI < ΘI (sW1 + σ) := by rw [← ΘI_mI]; unfold ΘI; linarith [not_le.1 hm]
          rw [hfst] at h
          rcases le_or_gt (ΘI (sW1 + σ)) π with hle | hgt
          · rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, hle⟩] at h
            linarith [h.2]
          · rw [toReal_coe_sub_two_pi hgt (by rw [hΘ]; unfold θA; linarith)] at h
            rw [hΘ] at h; unfold θA at h; linarith [h.1]
      rw [tubeG_Ib hA hB hpos hsel]
      exact pIb.left_inv'' hxs

theorem hG4 : ∀ x ∈ E4.source, tubeG (E4 x) = x := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs4⟩ | ⟨⟨hxs, hxU⟩, hxs4⟩
  · rw [E4_apply_of_mem hxs4]
    have hτ := (H4 x ⟨hxs, hxU⟩).2 hxs4
    have hτ' : ((pHB.toFun' x).1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 := hτ
    have hA : ¬inRegA (pHB.toFun' x) := not_inRegA_of_tB hτ'
    rw [tubeG_B hA ⟨hτ', by rw [pHB_snd_re, abs_neg]; exact abs_wtr_mul_lt hxs.2⟩]
    exact pHB.left_inv'' hxs
  · rw [E4_apply_of_notMem hxs4]
    have hB : ¬inRegB (pIa.toFun' x) := fun h => hxs4 ((H4' x ⟨hxs, hxU⟩).1 h.1)
    have hσ := hxU.1
    rw [lo4_eq, hi4_eq] at hσ
    have hσ0 : 0 < (x.1 - (sW4 : Real.Angle)).toReal :=
      not_le.1 fun h => hxs4 ((sin_nonpos_iff_toReal_nonpos (by linarith [hσ.2])).2 h)
    set σ := (x.1 - (sW4 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW4 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    have happ := pIa_apply hx1 (by unfold cIa mI sW4 at *; linarith) (by unfold cIa mI sW4 at *; linarith [hσ.2])
    have hΘ : ΘI (sW4 + σ) = θB + 4 * σ := by unfold ΘI sW4 θB; ring
    have hfst : (pIa.toFun' x).1 = ((ΘI (sW4 + σ) : ℝ) : Real.Angle) := by rw [happ]; rfl
    have hΘr : (((ΘI (sW4 + σ)) : ℝ) : Real.Angle).toReal = ΘI (sW4 + σ) :=
      Real.Angle.toReal_coe_eq_self_iff.2 ⟨by rw [hΘ]; unfold θB; linarith, by rw [hΘ]; unfold θB; linarith [hσ.2]⟩
    obtain ⟨hs1, -, hlocge, hlocle⟩ := arcI_loc (θ := ΘI (sW4 + σ)) hxs.2
    rw [← happ] at hs1 hlocge hlocle
    have hpos : 0 < (pIa.toFun' x).2.re + (pIa.toFun' x).2.im := by linarith
    have hA : ¬inRegA (pIa.toFun' x) := by
      rintro ⟨h, hi⟩
      rw [hfst, toReal_coe_sub_coe (by rw [hΘ]; unfold θA θB; linarith)
        (by rw [hΘ]; unfold θA θB; linarith [hσ.2])] at h
      have hle : ΘI (sW4 + σ) ≤ 3 / 8 - 1 / 128 := by unfold θA at h; linarith [h.2]
      obtain ⟨-, him⟩ := hlocle hle
      rw [abs_lt] at hi; linarith [hi.2]
    by_cases hm : sW4 + σ ≤ mI
    · have hsel : selIa (pIa.toFun' x) := by
        rw [selIa, hfst, hΘr]
        rcases lt_or_ge (ΘI (sW4 + σ)) (1 / 4) with hlt | hge
        · left
          obtain ⟨hre, him⟩ := hlocle (by linarith)
          rw [abs_lt] at hre
          exact ⟨⟨by rw [hΘ]; unfold θB; linarith, hlt⟩, by linarith [hre.2]⟩
        · right
          exact ⟨hge, by rw [← ΘI_mI]; unfold ΘI; linarith⟩
      rw [tubeG_Ia hA hB hpos hsel]
      exact pIa.left_inv'' hxs
    · have hov := overlap_I hx1 (by unfold wδ; linarith [not_le.1 hm]) (by unfold sW4 mI wδ at *; linarith [hσ.2])
      have hsel : ¬selIa (pIa.toFun' x) := by
        have hΘgt : mI < ΘI (sW4 + σ) := by rw [← ΘI_mI]; unfold ΘI; linarith [not_le.1 hm]
        rw [selIa, hfst, hΘr]
        rintro (⟨h, -⟩ | h)
        · unfold mI at hΘgt; linarith [h.2]
        · linarith [h.2]
      rw [tubeG_Ib hA hB hpos hsel, hov]
      exact pIb.left_inv'' (mem_pIb_src hx1 (by rw [cIb_sub_hL]; unfold wδ; linarith [not_le.1 hm])
        (by rw [cIb_add_hL]; unfold sW1 sW4 wδ at *; linarith [hσ.2]) hxs.2)

theorem hF2 : EqOn tubeF E2 E2.source := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs2⟩ | ⟨⟨hxs, hxU⟩, hxs2⟩
  · rw [E2_apply_of_mem hxs2]
    have hσ := hxU.1
    rw [lo2_eq, hi2_eq] at hσ
    have hσ0 : (x.1 - (sW2 : Real.Angle)).toReal ≤ 0 :=
      (sin_nonpos_iff_toReal_nonpos (by linarith [hσ.2])).1 hxs2
    set σ := (x.1 - (sW2 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW2 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    exact tubeF_HA hx1 (by rw [sW2_eq]; unfold cA LH at *; linarith [hσ.1]) (by linarith)
  · rw [E2_apply_of_notMem hxs2]
    have hσ := hxU.1
    rw [lo2_eq, hi2_eq] at hσ
    have hσ0 : 0 < (x.1 - (sW2 : Real.Angle)).toReal :=
      not_le.1 fun h => hxs2 ((sin_nonpos_iff_toReal_nonpos (by linarith [hσ.2])).2 h)
    set σ := (x.1 - (sW2 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW2 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    by_cases hm : sW2 + σ ≤ mIII
    · exact tubeF_IIIa hx1 (by linarith) hm
    · rw [tubeF_IIIb hx1 (not_le.1 hm) (by unfold sW2 sW3 at *; linarith [hσ.2])]
      exact (overlap_III hx1 (by unfold wδ; linarith [not_le.1 hm])
        (by unfold sW2 mIII wδ at *; linarith [hσ.2])).symm

theorem hF3 : EqOn tubeF E3 E3.source := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs3⟩ | ⟨⟨hxs, hxU⟩, hxs3⟩
  · rw [E3_apply_of_mem hxs3]
    have hσ := hxU.1
    rw [lo3_eq, hi3_eq] at hσ
    have hσ0 : 0 ≤ (x.1 - (sW3 : Real.Angle)).toReal := (sin_nonneg_iff_toReal_nonneg _).1 hxs3
    set σ := (x.1 - (sW3 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW3 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    exact tubeF_HB hx1 (by linarith) (by rw [sW4_eq]; unfold cB LH at *; linarith [hσ.2])
  · rw [E3_apply_of_notMem hxs3]
    have hσ := hxU.1
    rw [lo3_eq, hi3_eq] at hσ
    have hσ0 : (x.1 - (sW3 : Real.Angle)).toReal < 0 :=
      not_le.1 fun h => hxs3 ((sin_nonneg_iff_toReal_nonneg _).2 h)
    set σ := (x.1 - (sW3 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW3 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    by_cases hm : sW3 + σ ≤ mIII
    · rw [tubeF_IIIa hx1 (by unfold sW2 sW3 at *; linarith [hσ.1]) hm]
      exact overlap_III hx1 (by unfold sW3 mIII wδ at *; linarith [hσ.1]) (by unfold wδ; linarith)
    · exact tubeF_IIIb hx1 (not_le.1 hm) (by linarith)

theorem hG2 : ∀ x ∈ E2.source, tubeG (E2 x) = x := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs2⟩ | ⟨⟨hxs, hxU⟩, hxs2⟩
  · have hreg : inRegA (pHA.toFun' x) :=
      ⟨(H2 x ⟨hxs, hxU⟩).2 hxs2, by rw [pHA_snd_im]; exact abs_wtr_mul_lt hxs.2⟩
    rw [E2_apply_of_mem hxs2, tubeG_A hreg]
    exact pHA.left_inv'' hxs
  · rw [E2_apply_of_notMem hxs2]
    have hA : ¬inRegA (pIIIa.toFun' x) := fun h => hxs2 ((H2' x ⟨hxs, hxU⟩).1 h.1)
    have hσ := hxU.1
    rw [lo2_eq, hi2_eq] at hσ
    have hσ0 : 0 < (x.1 - (sW2 : Real.Angle)).toReal :=
      not_le.1 fun h => hxs2 ((sin_nonpos_iff_toReal_nonpos (by linarith [hσ.2])).2 h)
    set σ := (x.1 - (sW2 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW2 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    have happ := pIIIa_apply hx1 (by unfold cIIIa mIII sW2 at *; linarith)
      (by unfold cIIIa mIII sW2 at *; linarith [hσ.2])
    have hΘ : ΘIII (sW2 + σ) = 2 * π + θA - 4 * σ := by unfold ΘIII sW2 θA; ring
    have hθge : 3 / 8 + 1 / 128 ≤ ΘIII (sW2 + σ) := by rw [hΘ]; unfold θA; linarith [hσ.2]
    obtain ⟨-, hs2, hloc, -⟩ := arcIII_loc (θ := ΘIII (sW2 + σ)) hxs.2
    obtain ⟨hre, him⟩ := hloc hθge
    rw [← happ] at hs2 hre him
    have hB : ¬inRegB (pIIIa.toFun' x) := not_inRegB_of_re (by rw [abs_of_neg (by linarith)]; linarith)
    have hneg : ¬0 < (pIIIa.toFun' x).2.re + (pIIIa.toFun' x).2.im := by linarith
    have hfst : (pIIIa.toFun' x).1 = ((ΘIII (sW2 + σ) : ℝ) : Real.Angle) := by rw [happ]; rfl
    by_cases hm : mIII ≤ sW2 + σ
    · have hov := overlap_III hx1 (by unfold wδ; linarith) (by unfold sW2 mIII wδ at *; linarith [hσ.2])
      have hsel : selIIIb (pIIIa.toFun' x) := by
        right
        have hΘle : ΘIII (sW2 + σ) ≤ mI := by rw [← ΘIII_mIII]; unfold ΘIII; linarith
        rw [hfst, Real.Angle.toReal_coe_eq_self_iff.2 ⟨by rw [hΘ]; unfold θA; linarith [hσ.2],
          by unfold mI at hΘle; linarith⟩]
        exact ⟨by rw [hΘ]; unfold θA; linarith [hσ.2], hΘle⟩
      rw [tubeG_IIIb hA hB hneg hsel, hov]
      exact pIIIb.left_inv'' (mem_pIIIb_src hx1 (by rw [cIIIb_sub_hS]; unfold wδ; linarith)
        (by rw [cIIIb_add_hS]; unfold sW2 sW3 wδ at *; linarith [hσ.2]) hxs.2)
    · have hsel : ¬selIIIb (pIIIa.toFun' x) := by
        rintro (⟨-, h⟩ | h)
        · rw [abs_lt] at him; linarith [him.1]
        · have hΘgt : mI < ΘIII (sW2 + σ) := by rw [← ΘIII_mIII]; unfold ΘIII; linarith [not_le.1 hm]
          rw [hfst] at h
          rcases le_or_gt (ΘIII (sW2 + σ)) π with hle | hgt
          · rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, hle⟩] at h
            linarith [h.2]
          · rw [toReal_coe_sub_two_pi hgt (by rw [hΘ]; unfold θA; linarith)] at h
            rw [hΘ] at h; unfold θA at h; linarith [h.1]
      rw [tubeG_IIIa hA hB hneg hsel]
      exact pIIIa.left_inv'' hxs

theorem hG3 : ∀ x ∈ E3.source, tubeG (E3 x) = x := by
  intro x hx
  have hp := pi_gt'
  rcases hx with ⟨⟨hxs, hxU⟩, hxs3⟩ | ⟨⟨hxs, hxU⟩, hxs3⟩
  · rw [E3_apply_of_mem hxs3]
    have hτ' : ((pHB.toFun' x).1 - (θB : Real.Angle)).toReal ∈ Icc (-(1 / 8)) 0 := (H3 x ⟨hxs, hxU⟩).2 hxs3
    rw [tubeG_B (not_inRegA_of_tB hτ') ⟨hτ', by rw [pHB_snd_re, abs_neg]; exact abs_wtr_mul_lt hxs.2⟩]
    exact pHB.left_inv'' hxs
  · rw [E3_apply_of_notMem hxs3]
    have hB : ¬inRegB (pIIIb.toFun' x) := fun h => hxs3 ((H3' x ⟨hxs, hxU⟩).1 h.1)
    have hσ := hxU.1
    rw [lo3_eq, hi3_eq] at hσ
    have hσ0 : (x.1 - (sW3 : Real.Angle)).toReal < 0 :=
      not_le.1 fun h => hxs3 ((sin_nonneg_iff_toReal_nonneg _).2 h)
    set σ := (x.1 - (sW3 : Real.Angle)).toReal
    have hx1 : x.1 = ((sW3 + σ : ℝ) : Real.Angle) := eq_coe_of_toReal_sub rfl
    have happ := pIIIb_apply hx1 (by unfold cIIIb mIII sW3 at *; linarith [hσ.1])
      (by unfold cIIIb mIII sW3 at *; linarith)
    have hΘ : ΘIII (sW3 + σ) = θB - 4 * σ := by unfold ΘIII sW3 θB; ring
    have hfst : (pIIIb.toFun' x).1 = ((ΘIII (sW3 + σ) : ℝ) : Real.Angle) := by rw [happ]; rfl
    have hΘr : (((ΘIII (sW3 + σ)) : ℝ) : Real.Angle).toReal = ΘIII (sW3 + σ) :=
      Real.Angle.toReal_coe_eq_self_iff.2 ⟨by rw [hΘ]; unfold θB; linarith,
        by rw [hΘ]; unfold θB; linarith [hσ.1]⟩
    obtain ⟨-, hs2, hlocge, hlocle⟩ := arcIII_loc (θ := ΘIII (sW3 + σ)) hxs.2
    rw [← happ] at hs2 hlocge hlocle
    have hneg : ¬0 < (pIIIb.toFun' x).2.re + (pIIIb.toFun' x).2.im := by linarith
    have hA : ¬inRegA (pIIIb.toFun' x) := by
      rintro ⟨h, hi⟩
      rw [hfst, toReal_coe_sub_coe (by rw [hΘ]; unfold θA θB; linarith)
        (by rw [hΘ]; unfold θA θB; linarith [hσ.1])] at h
      have hle : ΘIII (sW3 + σ) ≤ 3 / 8 - 1 / 128 := by unfold θA at h; linarith [h.2]
      obtain ⟨-, him⟩ := hlocle hle
      rw [abs_lt] at hi; linarith [hi.1]
    by_cases hm : mIII ≤ sW3 + σ
    · have hsel : selIIIb (pIIIb.toFun' x) := by
        rw [selIIIb, hfst, hΘr]
        rcases lt_or_ge (ΘIII (sW3 + σ)) (1 / 4) with hlt | hge
        · left
          obtain ⟨hre, him⟩ := hlocle (by linarith)
          rw [abs_lt] at hre
          exact ⟨⟨by rw [hΘ]; unfold θB; linarith, hlt⟩, by linarith [hre.1]⟩
        · right
          exact ⟨hge, by rw [← ΘIII_mIII]; unfold ΘIII; linarith⟩
      rw [tubeG_IIIb hA hB hneg hsel]
      exact pIIIb.left_inv'' hxs
    · have hov := overlap_III hx1 (by unfold sW3 mIII wδ at *; linarith [hσ.1]) (by unfold wδ; linarith [not_le.1 hm])
      have hsel : ¬selIIIb (pIIIb.toFun' x) := by
        have hΘgt : mI < ΘIII (sW3 + σ) := by rw [← ΘIII_mIII]; unfold ΘIII; linarith [not_le.1 hm]
        rw [selIIIb, hfst, hΘr]
        rintro (⟨h, -⟩ | h)
        · unfold mI at hΘgt; linarith [h.2]
        · linarith [h.2]
      rw [tubeG_IIIa hA hB hneg hsel, ← hov]
      exact pIIIa.left_inv'' (mem_pIIIa_src hx1 (by rw [cIIIa_sub_hL]; unfold sW2 sW3 wδ at *; linarith [hσ.1])
        (by rw [cIIIa_add_hL]; unfold wδ; linarith [not_le.1 hm]) hxs.2)

/-! ### The glued chart -/

/-- The four junction charts. -/
def tubePieces : Fin 4 → OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ)
  | 0 => E1
  | 1 => E2
  | 2 => E3
  | 3 => E4

theorem tubePieces_hF : ∀ i, EqOn tubeF (tubePieces i) (tubePieces i).source := by
  intro i
  fin_cases i
  · exact hF1
  · exact hF2
  · exact hF3
  · exact hF4

theorem tubePieces_hG : ∀ i, ∀ x ∈ (tubePieces i).source, tubeG (tubePieces i x) = x := by
  intro i
  fin_cases i
  · exact hG1
  · exact hG2
  · exact hG3
  · exact hG4

/-- **The chart of the standard Whitehead tube** (explicit forward map `tubeF`, explicit inverse `tubeG`). -/
def tubeChart : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) :=
  glueCharts tubePieces tubeF tubeG tubePieces_hF tubePieces_hG

theorem tubeChart_apply (x : Real.Angle × ℂ) : tubeChart x = tubeF x := rfl
theorem tubeChart_symm_apply (q : Real.Angle × ℂ) : tubeChart.symm q = tubeG q := rfl

theorem mI_sub_sW4 : mI - sW4 = π / 4 - 17 / 512 := by unfold mI sW4; ring
theorem sW1_sub_mI : sW1 - mI = π / 4 + 47 / 512 := by unfold mI sW1; ring
theorem mIII_sub_sW2 : mIII - sW2 = π / 4 + 47 / 512 := by unfold mIII sW2; ring
theorem sW3_sub_mIII : sW3 - mIII = π / 4 - 17 / 512 := by unfold mIII sW3; ring
theorem LH_eq : LH = π / 2 - 15 / 256 := rfl

theorem sOf_mem (u : Real.Angle) : sW4 < sOf u ∧ sOf u ≤ sW4 + 2 * π := by
  unfold sOf
  have h1 := Real.Angle.neg_pi_lt_toReal (u - ((sW4 + π : ℝ) : Real.Angle))
  have h2 := Real.Angle.toReal_le_pi (u - ((sW4 + π : ℝ) : Real.Angle))
  constructor <;> linarith

theorem coe_sOf (u : Real.Angle) : ((sOf u : ℝ) : Real.Angle) = u := by
  unfold sOf
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, add_sub_cancel]

theorem sin_pos_of_toReal {θ : Real.Angle} (h1 : 0 < θ.toReal) (h2 : θ.toReal < π) : 0 < Real.Angle.sin θ := by
  rw [← Real.Angle.sin_toReal]; exact Real.sin_pos_of_pos_of_lt_pi h1 h2

/-- **Source.** The chart is defined on `Real.Angle × ball 0 3`. -/
theorem mem_tubeChart_source {x : Real.Angle × ℂ} (hx : ‖x.2‖ < wtR) : x ∈ tubeChart.source := by
  have hp := pi_gt'
  set s := sOf x.1 with hsdef
  have hs := sOf_mem x.1
  rw [← hsdef] at hs
  have hx1 : x.1 = (s : Real.Angle) := (coe_sOf x.1).symm
  rcases le_or_gt s mI with h1 | h1
  · refine mem_iUnion.2 ⟨3, ?_⟩
    have hσ : (x.1 - (sW4 : Real.Angle)).toReal = s - sW4 := by
      rw [hx1]; exact toReal_coe_sub_coe (by linarith [hs.1]) (by linarith [mI_sub_sW4])
    refine Or.inr ⟨⟨mem_pIa_src hx1 (by rw [cIa_sub_hS]; unfold wδ; linarith [hs.1])
      (by rw [cIa_add_hS]; unfold wδ; linarith) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo4_eq, hi4_eq]
      constructor
      · unfold LH; linarith [hs.1]
      · linarith [mI_sub_sW4]
    · intro h4
      have h4' : Real.Angle.sin (x.1 - (sW4 : Real.Angle)) ≤ 0 := h4
      have := sin_pos_of_toReal (θ := x.1 - (sW4 : Real.Angle)) (by rw [hσ]; linarith [hs.1])
        (by rw [hσ]; linarith [mI_sub_sW4])
      linarith
  rcases lt_or_ge s sW1 with h2 | h2
  · refine mem_iUnion.2 ⟨0, ?_⟩
    have hσ : (x.1 - (sW1 : Real.Angle)).toReal = s - sW1 := by
      rw [hx1]; exact toReal_coe_sub_coe (by linarith [sW1_sub_mI]) (by linarith)
    refine Or.inr ⟨⟨mem_pIb_src hx1 (by rw [cIb_sub_hL]; unfold wδ; linarith)
      (by rw [cIb_add_hL]; unfold wδ; linarith) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo1_eq, hi1_eq]
      constructor
      · linarith [sW1_sub_mI]
      · unfold LH; linarith
    · intro h0
      have h0' : 0 ≤ Real.Angle.sin (x.1 - (sW1 : Real.Angle)) := h0
      rw [sin_nonneg_iff_toReal_nonneg, hσ] at h0'
      linarith
  rcases le_or_gt s cA with h3 | h3
  · refine mem_iUnion.2 ⟨0, ?_⟩
    have hσ : (x.1 - (sW1 : Real.Angle)).toReal = s - sW1 := by
      rw [hx1]; exact toReal_coe_sub_coe (by linarith) (by unfold cA at h3; rw [LH_eq] at h3; linarith)
    refine Or.inl ⟨⟨mem_pHA_src hx1 (by rw [cA_sub_hH]; unfold wδ; linarith)
      (by rw [cA_add_hH, sW2_eq]; unfold wδ LH; linarith) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo1_eq, hi1_eq]
      constructor
      · linarith
      · unfold cA at h3; linarith
    · show 0 ≤ Real.Angle.sin (x.1 - (sW1 : Real.Angle))
      rw [sin_nonneg_iff_toReal_nonneg, hσ]
      linarith
  rcases le_or_gt s sW2 with h4 | h4
  · refine mem_iUnion.2 ⟨1, ?_⟩
    have hσ : (x.1 - (sW2 : Real.Angle)).toReal = s - sW2 := by
      rw [hx1]; exact toReal_coe_sub_coe (by rw [sW2_eq]; unfold LH; linarith) (by linarith)
    refine Or.inl ⟨⟨mem_pHA_src hx1 (by rw [cA_sub_hH]; unfold wδ; linarith)
      (by rw [cA_add_hH]; unfold wδ; linarith) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo2_eq, hi2_eq]
      constructor
      · rw [sW2_eq]; linarith
      · linarith
    · show Real.Angle.sin (x.1 - (sW2 : Real.Angle)) ≤ 0
      rw [sin_nonpos_iff_toReal_nonpos (by rw [hσ]; linarith), hσ]
      linarith
  rcases le_or_gt s mIII with h5 | h5
  · refine mem_iUnion.2 ⟨1, ?_⟩
    have hσ : (x.1 - (sW2 : Real.Angle)).toReal = s - sW2 := by
      rw [hx1]; exact toReal_coe_sub_coe (by linarith) (by linarith [mIII_sub_sW2])
    refine Or.inr ⟨⟨mem_pIIIa_src hx1 (by rw [cIIIa_sub_hL]; unfold wδ; linarith)
      (by rw [cIIIa_add_hL]; unfold wδ; linarith) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo2_eq, hi2_eq]
      constructor
      · unfold LH; linarith
      · linarith [mIII_sub_sW2]
    · intro h0
      have h0' : Real.Angle.sin (x.1 - (sW2 : Real.Angle)) ≤ 0 := h0
      have := sin_pos_of_toReal (θ := x.1 - (sW2 : Real.Angle)) (by rw [hσ]; linarith)
        (by rw [hσ]; linarith [mIII_sub_sW2])
      linarith
  rcases lt_or_ge s sW3 with h6 | h6
  · refine mem_iUnion.2 ⟨2, ?_⟩
    have hσ : (x.1 - (sW3 : Real.Angle)).toReal = s - sW3 := by
      rw [hx1]; exact toReal_coe_sub_coe (by linarith [sW3_sub_mIII]) (by linarith)
    refine Or.inr ⟨⟨mem_pIIIb_src hx1 (by rw [cIIIb_sub_hS]; unfold wδ; linarith)
      (by rw [cIIIb_add_hS]; unfold wδ; linarith) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo3_eq, hi3_eq]
      constructor
      · linarith [sW3_sub_mIII]
      · unfold LH; linarith
    · intro h0
      have h0' : 0 ≤ Real.Angle.sin (x.1 - (sW3 : Real.Angle)) := h0
      rw [sin_nonneg_iff_toReal_nonneg, hσ] at h0'
      linarith
  rcases le_or_gt s cB with h7 | h7
  · refine mem_iUnion.2 ⟨2, ?_⟩
    have hσ : (x.1 - (sW3 : Real.Angle)).toReal = s - sW3 := by
      rw [hx1]; exact toReal_coe_sub_coe (by linarith) (by unfold cB at h7; rw [LH_eq] at h7; linarith)
    refine Or.inl ⟨⟨mem_pHB_src hx1 (by rw [cB_sub_hH]; unfold wδ; linarith)
      (by rw [cB_add_hH]; unfold wδ; linarith [hs.2]) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo3_eq, hi3_eq]
      constructor
      · linarith
      · unfold cB at h7; linarith
    · show 0 ≤ Real.Angle.sin (x.1 - (sW3 : Real.Angle))
      rw [sin_nonneg_iff_toReal_nonneg, hσ]
      linarith
  · refine mem_iUnion.2 ⟨3, ?_⟩
    have hσ : (x.1 - (sW4 : Real.Angle)).toReal = s - (sW4 + 2 * π) := by
      have hlo : cB < s := h7
      have hsW : sW4 + 2 * π = cB + LH / 2 := sW4_eq
      rw [hx1, ← Real.Angle.coe_sub, show ((s - sW4 : ℝ) : Real.Angle) = ((s - (sW4 + 2 * π) : ℝ) : Real.Angle) by
        rw [show s - sW4 = 2 * π + (s - (sW4 + 2 * π)) by ring, coe_two_pi_add],
        Real.Angle.toReal_coe_eq_self_iff.2 ⟨by rw [LH_eq] at hsW; linarith, by linarith [hs.2]⟩]
    refine Or.inl ⟨⟨mem_pHB_src hx1 (by rw [cB_sub_hH]; unfold wδ; linarith)
      (by rw [cB_add_hH]; unfold wδ; linarith [hs.2]) hx, ⟨?_, hx⟩⟩, ?_⟩
    · rw [hσ, lo4_eq, hi4_eq]
      constructor
      · rw [sW4_eq]; linarith
      · linarith [hs.2]
    · show Real.Angle.sin (x.1 - (sW4 : Real.Angle)) ≤ 0
      rw [sin_nonpos_iff_toReal_nonpos (by rw [hσ]; linarith [hs.2]), hσ]
      linarith [hs.2]

/-! ### The image lies in the standard level tube -/

theorem dist_le_of_norm {q y : Real.Angle × ℂ} {r : ℝ} (h1 : ‖q.1 - y.1‖ ≤ r) (h2 : ‖q.2 - y.2‖ ≤ r) :
    dist q y ≤ r := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_le h1 h2

theorem norm_coe_sub_coe' {a b : ℝ} (h : |a - b| ≤ π) : ‖(a : Real.Angle) - (b : Real.Angle)‖ = |a - b| := by
  rw [← Real.Angle.coe_sub, norm_angle_coe h]

theorem mem_levelTube_of {q y : Real.Angle × ℂ} (hy : y ∈ levelLoop) (h : dist q y ≤ 1 / 64) :
    q ∈ levelTube (1 / 64) :=
  mem_iUnion₂.2 ⟨y, hy, mem_closedBall.2 h⟩

theorem norm_wtr_frame_le (α : ℝ) (cj : Bool) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    ‖(wtr : ℂ) * frameMap α cj ζ‖ ≤ 1 / 128 := by
  rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos (by norm_num [wtr])]
  unfold wtr; linarith

theorem WI_eq_smul (θ : ℝ) : WI θ = (1 - kapS θ) • liq + kapS θ • lq := by
  unfold WI; simp only [Complex.real_smul]; push_cast; ring

theorem WIII_eq_smul (θ : ℝ) : WIII θ = (1 - kapS θ) • (-liq) + kapS θ • (-lq) := by
  unfold WIII; rw [WI_eq_smul]; simp only [smul_neg]; ring

theorem norm_coe_sub_two_pi (θ : ℝ) : ‖(θ : Real.Angle) - ((θ - 2 * π : ℝ) : Real.Angle)‖ = 0 := by
  rw [← Real.Angle.coe_sub, show θ - (θ - 2 * π) = 2 * π by ring, Real.Angle.coe_two_pi, norm_zero]

theorem arc_mem_levelTube (W : ℝ → ℂ) (A : ℝ → ℝ) (cj : Bool) (wB wA : ℂ)
    (hconn : ∀ θ, lpt (3 / 8) (W θ) ∈ levelLoop)
    (hB : ∀ θ, -(1 / 8) ≤ θ → θ ≤ 3 / 8 → lpt θ wB ∈ levelLoop)
    (hR : ∀ θ, 3 / 8 ≤ θ → θ ≤ π → lpt θ wA ∈ levelLoop)
    (hL : ∀ θ, -π ≤ θ → θ ≤ -(3 / 8) → lpt θ wA ∈ levelLoop)
    (hA : ∀ θ, -(3 / 8) ≤ θ → θ ≤ 1 / 8 → lpt θ wA ∈ levelLoop)
    (hWB : ∀ θ, θ ≤ 3 / 8 - 1 / 128 → W θ = wB) (hWA : ∀ θ, 3 / 8 + 1 / 128 ≤ θ → W θ = wA)
    {θ : ℝ} {ζ : ℂ} (h1 : θB ≤ θ) (h2 : θ ≤ 2 * π + θA) (hζ : ‖ζ‖ ≤ 2) :
    arcMap W A cj θ ζ ∈ levelTube (1 / 64) := by
  have hp := pi_gt'
  have hfr := norm_wtr_frame_le (A θ) cj hζ
  have hw : ∀ w : ℂ, W θ = w → ‖(arcMap W A cj θ ζ).2 - w‖ ≤ 1 / 64 := by
    intro w hw
    show ‖W θ + (wtr : ℂ) * frameMap (A θ) cj ζ - w‖ ≤ 1 / 64
    rw [hw, add_sub_cancel_left]; linarith
  rcases le_or_gt θ (3 / 8 - 1 / 128) with ha | ha
  · refine mem_levelTube_of (hB θ (by unfold θB at h1; linarith) (by linarith)) (dist_le_of_norm ?_ (hw _ (hWB θ ha)))
    show ‖(θ : Real.Angle) - (θ : Real.Angle)‖ ≤ 1 / 64
    rw [sub_self, norm_zero]; norm_num
  rcases lt_or_ge θ (3 / 8 + 1 / 128) with hb | hb
  · refine mem_levelTube_of (hconn θ) (dist_le_of_norm ?_ (hw _ rfl))
    show ‖(θ : Real.Angle) - ((3 / 8 : ℝ) : Real.Angle)‖ ≤ 1 / 64
    rw [norm_coe_sub_coe' (by rw [abs_le]; constructor <;> linarith)]
    rw [abs_le]; constructor <;> linarith
  rcases le_or_gt θ π with hc | hc
  · refine mem_levelTube_of (hR θ (by linarith) hc) (dist_le_of_norm ?_ (hw _ (hWA θ hb)))
    show ‖(θ : Real.Angle) - (θ : Real.Angle)‖ ≤ 1 / 64
    rw [sub_self, norm_zero]; norm_num
  rcases le_or_gt θ (2 * π - 3 / 8) with hd | hd
  · refine mem_levelTube_of (hL (θ - 2 * π) (by linarith) (by linarith)) (dist_le_of_norm ?_ (hw _ (hWA θ hb)))
    show ‖(θ : Real.Angle) - ((θ - 2 * π : ℝ) : Real.Angle)‖ ≤ 1 / 64
    rw [norm_coe_sub_two_pi]; norm_num
  · refine mem_levelTube_of (hA (θ - 2 * π) (by linarith) (by unfold θA at h2; linarith))
      (dist_le_of_norm ?_ (hw _ (hWA θ hb)))
    show ‖(θ : Real.Angle) - ((θ - 2 * π : ℝ) : Real.Angle)‖ ≤ 1 / 64
    rw [norm_coe_sub_two_pi]; norm_num

theorem arcI_mem_levelTube {θ : ℝ} {ζ : ℂ} (h1 : θB ≤ θ) (h2 : θ ≤ 2 * π + θA) (hζ : ‖ζ‖ ≤ 2) :
    arcMap WI AI false θ ζ ∈ levelTube (1 / 64) :=
  arc_mem_levelTube WI AI false liq lq
    (fun θ => by
      have h : lpt (3 / 8) (WI θ) ∈ lConn liq lq :=
        ⟨kapS θ, ⟨clamp01_nonneg _, clamp01_le_one _⟩, by rw [WI_eq_smul]⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ liq ∈ lHookBLeg liq := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ lq ∈ lStrandR lq := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or])
    (fun θ h1 h2 => by
      have h : lpt θ lq ∈ lStrandL lq := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ lq ∈ lHookALeg lq := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h => WI_of_le h) (fun θ h => WI_of_ge h) h1 h2 hζ

theorem arcIII_mem_levelTube {θ : ℝ} {ζ : ℂ} (h1 : θB ≤ θ) (h2 : θ ≤ 2 * π + θA) (hζ : ‖ζ‖ ≤ 2) :
    arcMap WIII AIII true θ ζ ∈ levelTube (1 / 64) :=
  arc_mem_levelTube WIII AIII true (-liq) (-lq)
    (fun θ => by
      have h : lpt (3 / 8) (WIII θ) ∈ lConn (-liq) (-lq) :=
        ⟨kapS θ, ⟨clamp01_nonneg _, clamp01_le_one _⟩, by rw [WIII_eq_smul]⟩
      simp only [levelLoop, mem_union, h, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ (-liq) ∈ lHookBLeg (-liq) := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ (-lq) ∈ lStrandR (-lq) := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ (-lq) ∈ lStrandL (-lq) := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h1 h2 => by
      have h : lpt θ (-lq) ∈ lHookALeg (-lq) := ⟨θ, ⟨h1, h2⟩, rfl⟩
      simp only [levelLoop, mem_union, h, true_or, or_true])
    (fun θ h => by unfold WIII; rw [WI_of_le h]) (fun θ h => by unfold WIII; rw [WI_of_ge h]) h1 h2 hζ

theorem hook_bounds {φ : ℝ} {ζ : ℂ} (hφ : |φ| ≤ π / 2) (hζ : ‖ζ‖ ≤ 2) :
    0 ≤ wtε * ((1 / 4 + wtr * ζ.re) * Real.cos φ) ∧ wtε * ((1 / 4 + wtr * ζ.re) * Real.cos φ) ≤ 1 / 64 ∧
      ‖(((1 / 4 + wtr * ζ.re) * Real.sin φ : ℝ) : ℂ) - (((1 / 4) * Real.sin φ : ℝ) : ℂ)‖ ≤ 1 / 128 := by
  have hp := pi_gt'
  have hre := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζ)
  have hc0 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hφ).1], (abs_le.1 hφ).2⟩
  have hc1 := Real.cos_le_one φ
  have hs := Real.abs_sin_le_one φ
  have hd0 : 0 < 1 / 4 + wtr * ζ.re := by unfold wtr; linarith [hre.1]
  have hd1 : 1 / 4 + wtr * ζ.re ≤ 1 / 2 := by unfold wtr; linarith [hre.2]
  refine ⟨mul_nonneg (by norm_num [wtε]) (mul_nonneg hd0.le hc0), ?_, ?_⟩
  · have : (1 / 4 + wtr * ζ.re) * Real.cos φ ≤ 1 / 2 := by nlinarith
    unfold wtε; linarith
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (1 / 4 + wtr * ζ.re) * Real.sin φ - 1 / 4 * Real.sin φ = wtr * ζ.re * Real.sin φ by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
    have hre' : |ζ.re| ≤ 2 := abs_le.2 hre
    calc wtr * |ζ.re| * |Real.sin φ| ≤ wtr * 2 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hre' (by norm_num [wtr])) hs (abs_nonneg _)
          norm_num [wtr]
      _ = 1 / 128 := by norm_num [wtr]

theorem norm_wtr_im_I {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) : ‖((wtr * ζ.im : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 128 := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num [wtr] : (0 : ℝ) < wtr)]
  have := (Complex.abs_im_le_norm ζ).trans hζ
  unfold wtr; linarith

theorem hookA_mem_levelTube {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : sW1 ≤ s)
    (h2 : s ≤ sW2) (hζ : ‖x.2‖ ≤ 2) : pHA.toFun' x ∈ levelTube (1 / 64) := by
  have hp := pi_gt'
  have hκ := κH_pos
  have hsc : s - cA ∈ Icc (-(LH / 2)) (LH / 2) := by
    rw [sW2_eq] at h2; unfold cA at *; constructor <;> linarith
  rw [pHA_apply hx (by rw [LH_eq] at hsc; linarith [hsc.1]) (by rw [LH_eq] at hsc; linarith [hsc.2])]
  have hφ : |φA s| ≤ π / 2 := by
    unfold φA
    rw [abs_mul, abs_neg, abs_of_pos hκ]
    calc κH * |s - cA| ≤ κH * (LH / 2) := mul_le_mul_of_nonneg_left (abs_le.2 hsc) hκ.le
      _ = π / 2 := by rw [mul_div_assoc', κH_mul_LH]
  obtain ⟨hb0, hb1, hbw⟩ := hook_bounds hφ hζ
  have hbar : lpt (1 / 8) (((1 / 4) * Real.sin (φA s) : ℝ) : ℂ) ∈ levelLoop := by
    have hs := Real.abs_sin_le_one (φA s)
    rw [abs_le] at hs
    have h : lpt (1 / 8) (((1 / 4) * Real.sin (φA s) : ℝ) : ℂ) ∈ lHookABar :=
      ⟨(1 / 4) * Real.sin (φA s), ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    simp only [levelLoop, mem_union, h, true_or, or_true]
  refine mem_levelTube_of hbar (dist_le_of_norm ?_ ?_)
  · show ‖(θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * x.2.re) * Real.cos (φA s)) : ℝ) : Real.Angle) -
      ((1 / 8 : ℝ) : Real.Angle)‖ ≤ 1 / 64
    rw [← Real.Angle.coe_add, norm_coe_sub_coe' (by rw [abs_le]; unfold θA; constructor <;> linarith)]
    rw [abs_le]; unfold θA; constructor <;> linarith
  · show ‖(((1 / 4 + wtr * x.2.re) * Real.sin (φA s) : ℝ) : ℂ) + ((wtr * x.2.im : ℝ) : ℂ) * Complex.I -
      (((1 / 4) * Real.sin (φA s) : ℝ) : ℂ)‖ ≤ 1 / 64
    rw [add_sub_right_comm]
    calc _ ≤ ‖(((1 / 4 + wtr * x.2.re) * Real.sin (φA s) : ℝ) : ℂ) - (((1 / 4) * Real.sin (φA s) : ℝ) : ℂ)‖ +
          ‖((wtr * x.2.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 1 / 128 + 1 / 128 := add_le_add hbw (norm_wtr_im_I hζ)
      _ = 1 / 64 := by norm_num

theorem hookB_mem_levelTube {x : Real.Angle × ℂ} {s : ℝ} (hx : x.1 = (s : Real.Angle)) (h1 : sW3 ≤ s)
    (h2 : s ≤ sW4 + 2 * π) (hζ : ‖x.2‖ ≤ 2) : pHB.toFun' x ∈ levelTube (1 / 64) := by
  have hp := pi_gt'
  have hκ := κH_pos
  have hsc : s - cB ∈ Icc (-(LH / 2)) (LH / 2) := by
    rw [sW4_eq] at h2; unfold cB at *; constructor <;> linarith
  rw [pHB_apply hx (by rw [LH_eq] at hsc; linarith [hsc.1]) (by rw [LH_eq] at hsc; linarith [hsc.2])]
  have hφ : |φB s| ≤ π / 2 := by
    unfold φB
    rw [abs_mul, abs_of_pos hκ]
    calc κH * |s - cB| ≤ κH * (LH / 2) := mul_le_mul_of_nonneg_left (abs_le.2 hsc) hκ.le
      _ = π / 2 := by rw [mul_div_assoc', κH_mul_LH]
  obtain ⟨hb0, hb1, hbw⟩ := hook_bounds hφ hζ
  have hbar : lpt (-(1 / 8)) ((((1 / 4) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I) ∈ levelLoop := by
    have hs := Real.abs_sin_le_one (φB s)
    rw [abs_le] at hs
    have h : lpt (-(1 / 8)) ((((1 / 4) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I) ∈ lHookBBar :=
      ⟨(1 / 4) * Real.sin (φB s), ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
    simp only [levelLoop, mem_union, h, true_or, or_true]
  refine mem_levelTube_of hbar (dist_le_of_norm ?_ ?_)
  · show ‖(θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * x.2.re) * Real.cos (φB s)) : ℝ) : Real.Angle) -
      ((-(1 / 8) : ℝ) : Real.Angle)‖ ≤ 1 / 64
    rw [← Real.Angle.coe_add, norm_coe_sub_coe' (by rw [abs_le]; unfold θB; constructor <;> linarith)]
    rw [abs_le]; unfold θB; constructor <;> linarith
  · show ‖(((1 / 4 + wtr * x.2.re) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I - ((wtr * x.2.im : ℝ) : ℂ) -
      (((1 / 4) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 64
    rw [show (((1 / 4 + wtr * x.2.re) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I - ((wtr * x.2.im : ℝ) : ℂ) -
        (((1 / 4) * Real.sin (φB s) : ℝ) : ℂ) * Complex.I =
        ((((1 / 4 + wtr * x.2.re) * Real.sin (φB s) : ℝ) : ℂ) - (((1 / 4) * Real.sin (φB s) : ℝ) : ℂ)) * Complex.I -
          ((wtr * x.2.im : ℝ) : ℂ) by ring]
    have him : ‖((wtr * x.2.im : ℝ) : ℂ)‖ ≤ 1 / 128 := by
      have h := norm_wtr_im_I hζ
      rwa [norm_mul, Complex.norm_I, mul_one] at h
    calc _ ≤ ‖((((1 / 4 + wtr * x.2.re) * Real.sin (φB s) : ℝ) : ℂ) - (((1 / 4) * Real.sin (φB s) : ℝ) : ℂ)) *
          Complex.I‖ + ‖((wtr * x.2.im : ℝ) : ℂ)‖ := _root_.norm_sub_le _ _
      _ ≤ 1 / 128 + 1 / 128 := by
          rw [norm_mul, Complex.norm_I, mul_one]; exact add_le_add hbw him
      _ = 1 / 64 := by norm_num

/-- **The image of the closed tube of radius 2 lies in the standard level tube `levelTube (1/64)`.** -/
theorem tubeChart_mem_levelTube {x : Real.Angle × ℂ} (hζ : ‖x.2‖ ≤ 2) : tubeChart x ∈ levelTube (1 / 64) := by
  have hp := pi_gt'
  rw [tubeChart_apply]
  set s := sOf x.1 with hsdef
  have hs := sOf_mem x.1
  rw [← hsdef] at hs
  have hx1 : x.1 = (s : Real.Angle) := (coe_sOf x.1).symm
  rcases le_or_gt s mI with h1 | h1
  · rw [tubeF_Ia hx1 hs.1 h1, pIa_apply hx1 (by unfold cIa; linarith [hs.1, mI_sub_sW4])
      (by unfold cIa; linarith [mI_sub_sW4])]
    exact arcI_mem_levelTube (by rw [← ΘI_sW4]; unfold ΘI; linarith [hs.1])
      (by unfold ΘI θA; unfold mI at h1; linarith) hζ
  rcases lt_or_ge s sW1 with h2 | h2
  · rw [tubeF_Ib hx1 h1 h2, pIb_apply hx1 (by unfold cIb; linarith [sW1_sub_mI]) (by unfold cIb; linarith [sW1_sub_mI])]
    exact arcI_mem_levelTube (by rw [← ΘI_sW4]; unfold ΘI; linarith [hs.1, mI_sub_sW4])
      (by rw [← ΘI_sW1]; unfold ΘI; linarith) hζ
  rcases le_or_gt s sW2 with h3 | h3
  · rw [tubeF_HA hx1 h2 h3]
    exact hookA_mem_levelTube hx1 h2 h3 hζ
  rcases le_or_gt s mIII with h4 | h4
  · rw [tubeF_IIIa hx1 h3 h4, pIIIa_apply hx1 (by unfold cIIIa; linarith [mIII_sub_sW2])
      (by unfold cIIIa; linarith [mIII_sub_sW2])]
    exact arcIII_mem_levelTube (by rw [← ΘIII_sW3]; unfold ΘIII; linarith [sW3_sub_mIII, mIII_sub_sW2])
      (by rw [← ΘIII_sW2]; unfold ΘIII; linarith) hζ
  rcases lt_or_ge s sW3 with h5 | h5
  · rw [tubeF_IIIb hx1 h4 h5, pIIIb_apply hx1 (by unfold cIIIb; linarith [sW3_sub_mIII])
      (by unfold cIIIb; linarith [sW3_sub_mIII])]
    exact arcIII_mem_levelTube (by rw [← ΘIII_sW3]; unfold ΘIII; linarith)
      (by rw [← ΘIII_sW2]; unfold ΘIII; linarith [mIII_sub_sW2]) hζ
  · rw [tubeF_HB hx1 h5 hs.2]
    exact hookB_mem_levelTube hx1 h5 hs.2 hζ

/-! ### The plane slice -/

theorem locθ₀_eq : locθ₀ = (mI : Real.Angle) := rfl

/-- **On the plane slice `θ = locθ₀` the chart is `ζ ↦ lq + r ζ`.** -/
theorem tubeChart_locθ₀ (ζ : ℂ) : tubeChart (locθ₀, ζ) = (locθ₀, lq + (wtr : ℂ) * ζ) := by
  have hp := pi_gt'
  have hx : ((locθ₀, ζ) : Real.Angle × ℂ).1 = (mI : Real.Angle) := rfl
  rw [tubeChart_apply, tubeF_Ia hx (by linarith [mI_sub_sW4]) le_rfl,
    pIa_apply hx (by unfold cIa; linarith [mI_sub_sW4]) (by unfold cIa; linarith [mI_sub_sW4]), ΘI_mI]
  unfold arcMap
  rw [WI_of_ge (by unfold mI; linarith), AI_of_ge (by unfold mI; linarith), frameMap_zero_false]
  rfl

/-- **A chart point on the plane slice near `lq` comes from the plane slice.** -/
theorem fst_eq_locθ₀_of_tubeChart {x : Real.Angle × ℂ} (hx : x ∈ tubeChart.source)
    (h1 : (tubeChart x).1 = locθ₀) (h2 : ‖(tubeChart x).2 - lq‖ ≤ 1 / 64) : x.1 = locθ₀ := by
  have hp := pi_gt'
  set q := tubeChart x with hqdef
  have hxq : x = tubeG q := (tubeChart.left_inv hx).symm
  have hre := re_im_le h2
  simp only [lq, Complex.ofReal_re, Complex.ofReal_im] at hre
  rw [abs_le, abs_le] at hre
  have hq1 : q.1 = (mI : Real.Angle) := h1
  have hA : ¬inRegA q := by
    rintro ⟨h, -⟩
    rw [hq1, toReal_coe_sub_coe (by unfold mI θA; linarith) (by unfold mI θA; linarith)] at h
    unfold mI θA at h; linarith [h.2]
  have hB : ¬inRegB q := by
    rintro ⟨h, -⟩
    rw [hq1, toReal_coe_sub_coe (by unfold mI θB; linarith) (by unfold mI θB; linarith)] at h
    unfold mI θB at h; linarith [h.2]
  have hpos : 0 < q.2.re + q.2.im := by linarith [hre.1.1, hre.2.1]
  have hsel : selIa q := by
    right
    rw [hq1, Real.Angle.toReal_coe_eq_self_iff.2 ⟨by unfold mI; linarith, by unfold mI; linarith⟩]
    exact ⟨by unfold mI; linarith, le_rfl⟩
  rw [hxq, tubeG_Ia hA hB hpos hsel]
  show (pIa.c + ((pIa.tOf q : ℝ) : Real.Angle)) = locθ₀
  have ht : pIa.tOf q = mI - cIa := by
    show (q.1 - (ΘI cIa : Real.Angle)).toReal / 4 = mI - cIa
    have hm : mI = π - 1 / 4 := rfl
    have hs4 : sW4 = 3 * π / 4 - 111 / 512 := rfl
    rw [hq1, toReal_coe_sub_coe (by unfold ΘI cIa; linarith) (by unfold ΘI cIa; linarith)]
    unfold ΘI mI; ring
  rw [ht]
  show ((cIa : ℝ) : Real.Angle) + ((mI - cIa : ℝ) : Real.Angle) = locθ₀
  rw [← Real.Angle.coe_add, add_sub_cancel]
  rfl

end Poincare4D.BingShrinking.Whitehead
