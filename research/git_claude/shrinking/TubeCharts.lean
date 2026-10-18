import LevelLoop

/-!
# Explicit tube charts in the 3-dimensional level

Building blocks for an explicit chart of a Whitehead double inside the model solid torus `Real.Angle × ℂ`: open
partial homeomorphisms with explicit inverses (Mathlib has no invariance of domain, so stage charts of a concrete
Whitehead decomposition must come with their inverses).

* `frameMap`, `frameInv`: unit-modulus cross-section frames `ζ ↦ e^{iα} ζ` or `ζ ↦ e^{iα} ζ̄`;
* `GraphTubeData.chart`: the tube of radius `r · R` around a curve that is a graph over the circle coordinate,
  `t ↦ (u₀ + λ t, w_c t)`, with cross-sections in the planes `{θ = const}` and a continuously varying frame.

Later files: polar corners, bars, and the gluing into a chart of a tube around the standard level-clasped loop.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### Cross-section frames -/

/-- The frame `ζ ↦ e^{iα} ζ` (or `e^{iα} ζ̄`). -/
def frameMap (α : ℝ) (cj : Bool) (ζ : ℂ) : ℂ :=
  Complex.exp ((α : ℂ) * Complex.I) * (if cj then (starRingEnd ℂ) ζ else ζ)

/-- Its inverse. -/
def frameInv (α : ℝ) (cj : Bool) (v : ℂ) : ℂ :=
  if cj then (starRingEnd ℂ) (Complex.exp (-((α : ℂ) * Complex.I)) * v)
  else Complex.exp (-((α : ℂ) * Complex.I)) * v

theorem exp_neg_mul_exp (α : ℝ) :
    Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp ((α : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem exp_mul_exp_neg (α : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((α : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem frameInv_frameMap (α : ℝ) (cj : Bool) (ζ : ℂ) : frameInv α cj (frameMap α cj ζ) = ζ := by
  unfold frameInv frameMap
  cases cj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← mul_assoc, exp_neg_mul_exp, one_mul]
  · simp only [↓reduceIte]
    rw [← mul_assoc, exp_neg_mul_exp, one_mul, Complex.conj_conj]

theorem frameMap_frameInv (α : ℝ) (cj : Bool) (v : ℂ) : frameMap α cj (frameInv α cj v) = v := by
  unfold frameInv frameMap
  cases cj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← mul_assoc, exp_mul_exp_neg, one_mul]
  · simp only [↓reduceIte]
    rw [Complex.conj_conj, ← mul_assoc, exp_mul_exp_neg, one_mul]

theorem norm_exp_ofReal_mul_I' (α : ℝ) : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I α

theorem norm_exp_neg_ofReal_mul_I (α : ℝ) : ‖Complex.exp (-((α : ℂ) * Complex.I))‖ = 1 := by
  rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_frameMap (α : ℝ) (cj : Bool) (ζ : ℂ) : ‖frameMap α cj ζ‖ = ‖ζ‖ := by
  unfold frameMap
  rw [norm_mul, norm_exp_ofReal_mul_I', one_mul]
  cases cj
  · rfl
  · exact Complex.norm_conj ζ

theorem norm_frameInv (α : ℝ) (cj : Bool) (v : ℂ) : ‖frameInv α cj v‖ = ‖v‖ := by
  unfold frameInv
  cases cj
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [norm_mul, norm_exp_neg_ofReal_mul_I, one_mul]
  · simp only [↓reduceIte]
    rw [Complex.norm_conj, norm_mul, norm_exp_neg_ofReal_mul_I, one_mul]

theorem continuous_frameMap (cj : Bool) : Continuous fun p : ℝ × ℂ => frameMap p.1 cj p.2 := by
  unfold frameMap
  refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).mul ?_
  cases cj
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact continuous_snd
  · simp only [↓reduceIte]; exact Complex.continuous_conj.comp continuous_snd

theorem continuous_frameInv (cj : Bool) : Continuous fun p : ℝ × ℂ => frameInv p.1 cj p.2 := by
  unfold frameInv
  have h : Continuous fun p : ℝ × ℂ => Complex.exp (-((p.1 : ℂ) * Complex.I)) * p.2 :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg).mul
      continuous_snd
  cases cj
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact h
  · simp only [↓reduceIte]; exact Complex.continuous_conj.comp h

/-! ### Graph tubes over the circle coordinate -/

/-- Data of a graph tube: the curve `t ↦ (u₀ + λ t, w_c t)` for `t ∈ (a, b)`, the model parameter `c + t`, the frame
angle `α t`, radius `r · R`. -/
structure GraphTubeData where
  c : Real.Angle
  u₀ : Real.Angle
  a : ℝ
  b : ℝ
  lam : ℝ
  wc : ℝ → ℂ
  α : ℝ → ℝ
  cj : Bool
  r : ℝ
  R : ℝ
  ha : -π < a
  hb : b < π
  hlam : lam ≠ 0
  hrange : ∀ t ∈ Ioo a b, |lam * t| < π
  hwc : Continuous wc
  hα : Continuous α
  hr : 0 < r

namespace GraphTubeData

variable (D : GraphTubeData)

/-- The tube map. -/
def toFun' (p : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (D.u₀ + ((D.lam * (p.1 - D.c).toReal : ℝ) : Real.Angle),
    D.wc (p.1 - D.c).toReal + (D.r : ℂ) * frameMap (D.α (p.1 - D.c).toReal) D.cj p.2)

/-- The model parameter of an image point. -/
def tOf (q : Real.Angle × ℂ) : ℝ := (q.1 - D.u₀).toReal / D.lam

/-- The inverse map. -/
def invFun' (q : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (D.c + ((D.tOf q : ℝ) : Real.Angle), frameInv (D.α (D.tOf q)) D.cj ((q.2 - D.wc (D.tOf q)) / (D.r : ℂ)))

def src : Set (Real.Angle × ℂ) := {p | (p.1 - D.c).toReal ∈ Ioo D.a D.b ∧ ‖p.2‖ < D.R}
def tgt : Set (Real.Angle × ℂ) := {q | D.tOf q ∈ Ioo D.a D.b ∧ ‖q.2 - D.wc (D.tOf q)‖ < D.r * D.R}

theorem toReal_coe_of_mem {t : ℝ} (ht : t ∈ Ioo D.a D.b) : ((t : ℝ) : Real.Angle).toReal = t := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  exact ⟨D.ha.trans ht.1, (ht.2.trans D.hb).le⟩

theorem toReal_lam_of_mem {t : ℝ} (ht : t ∈ Ioo D.a D.b) : ((D.lam * t : ℝ) : Real.Angle).toReal = D.lam * t := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  have := D.hrange t ht
  rw [abs_lt] at this
  exact ⟨this.1, this.2.le⟩

theorem tOf_toFun' {p : Real.Angle × ℂ} (hp : (p.1 - D.c).toReal ∈ Ioo D.a D.b) :
    D.tOf (D.toFun' p) = (p.1 - D.c).toReal := by
  unfold tOf toFun'
  simp only
  rw [add_sub_cancel_left, D.toReal_lam_of_mem hp, mul_div_cancel_left₀ _ D.hlam]

theorem toReal_sub_invFun' {q : Real.Angle × ℂ} (hq : D.tOf q ∈ Ioo D.a D.b) :
    ((D.invFun' q).1 - D.c).toReal = D.tOf q := by
  unfold invFun'
  simp only
  rw [add_sub_cancel_left, D.toReal_coe_of_mem hq]

theorem lam_tOf (q : Real.Angle × ℂ) : D.lam * D.tOf q = (q.1 - D.u₀).toReal := by
  unfold tOf; rw [mul_div_cancel₀ _ D.hlam]

/-- `(θ - c).toReal` is continuous where `θ - c ≠ π`. -/
theorem continuousAt_toReal_sub (c : Real.Angle) {θ : Real.Angle} (h : θ - c ≠ π) :
    ContinuousAt (fun θ : Real.Angle => (θ - c).toReal) θ :=
  ContinuousAt.comp (f := fun θ : Real.Angle => θ - c) (continuousAt_toReal h)
    (continuous_id.sub continuous_const).continuousAt

theorem ne_pi_of_toReal_mem {θ c : Real.Angle} {a b : ℝ} (hb : b < π) (h : (θ - c).toReal ∈ Ioo a b) :
    θ - c ≠ π := by
  intro hπ
  rw [hπ, Real.Angle.toReal_pi] at h
  linarith [h.2]

theorem r_ne_zero : (D.r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 D.hr.ne'

theorem ne_pi_of_mem_tgt {q : Real.Angle × ℂ} (hq : D.tOf q ∈ Ioo D.a D.b) : q.1 - D.u₀ ≠ π := by
  intro hπ
  have h := D.hrange _ hq
  rw [D.lam_tOf, hπ, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos] at h
  exact lt_irrefl _ h

theorem map_src {p : Real.Angle × ℂ} (hp : p ∈ D.src) : D.toFun' p ∈ D.tgt := by
  obtain ⟨h1, h2⟩ := hp
  refine ⟨by rw [D.tOf_toFun' h1]; exact h1, ?_⟩
  rw [D.tOf_toFun' h1]
  show ‖D.wc (p.1 - D.c).toReal + (D.r : ℂ) * frameMap (D.α (p.1 - D.c).toReal) D.cj p.2 -
    D.wc (p.1 - D.c).toReal‖ < D.r * D.R
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.hr, norm_frameMap]
  exact mul_lt_mul_of_pos_left h2 D.hr

theorem map_tgt {q : Real.Angle × ℂ} (hq : q ∈ D.tgt) : D.invFun' q ∈ D.src := by
  obtain ⟨h1, h2⟩ := hq
  refine ⟨by rw [D.toReal_sub_invFun' h1]; exact h1, ?_⟩
  show ‖frameInv (D.α (D.tOf q)) D.cj ((q.2 - D.wc (D.tOf q)) / (D.r : ℂ))‖ < D.R
  rw [norm_frameInv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos D.hr, div_lt_iff₀ D.hr]
  linarith

theorem left_inv'' {p : Real.Angle × ℂ} (hp : p ∈ D.src) : D.invFun' (D.toFun' p) = p := by
  have ht := D.tOf_toFun' hp.1
  unfold invFun'
  rw [ht]
  refine Prod.ext ?_ ?_
  · show D.c + (((p.1 - D.c).toReal : ℝ) : Real.Angle) = p.1
    rw [Real.Angle.coe_toReal, add_sub_cancel]
  · show frameInv (D.α (p.1 - D.c).toReal) D.cj ((D.wc (p.1 - D.c).toReal + (D.r : ℂ) *
      frameMap (D.α (p.1 - D.c).toReal) D.cj p.2 - D.wc (p.1 - D.c).toReal) / (D.r : ℂ)) = p.2
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ D.r_ne_zero, frameInv_frameMap]

theorem right_inv'' {q : Real.Angle × ℂ} (hq : q ∈ D.tgt) : D.toFun' (D.invFun' q) = q := by
  have ht := D.toReal_sub_invFun' hq.1
  unfold toFun'
  rw [ht]
  refine Prod.ext ?_ ?_
  · show D.u₀ + ((D.lam * D.tOf q : ℝ) : Real.Angle) = q.1
    rw [D.lam_tOf, Real.Angle.coe_toReal, add_sub_cancel]
  · show D.wc (D.tOf q) + (D.r : ℂ) * frameMap (D.α (D.tOf q)) D.cj
      (frameInv (D.α (D.tOf q)) D.cj ((q.2 - D.wc (D.tOf q)) / (D.r : ℂ))) = q.2
    rw [frameMap_frameInv, mul_div_cancel₀ _ D.r_ne_zero, add_sub_cancel]

theorem continuousAt_toReal_fst_sub (c : Real.Angle) {p : Real.Angle × ℂ} (h : p.1 - c ≠ π) :
    ContinuousAt (fun p : Real.Angle × ℂ => (p.1 - c).toReal) p :=
  ContinuousAt.comp (f := Prod.fst) (continuousAt_toReal_sub c h) continuous_fst.continuousAt

theorem isOpen_src : IsOpen D.src := by
  have hS : IsOpen {p : Real.Angle × ℂ | p.1 - D.c ≠ π} :=
    isOpen_ne_fun (continuous_fst.sub continuous_const) continuous_const
  have hcont : ContinuousOn (fun p : Real.Angle × ℂ => ((p.1 - D.c).toReal, ‖p.2‖))
      {p : Real.Angle × ℂ | p.1 - D.c ≠ π} := fun p hp =>
    ((continuousAt_toReal_fst_sub D.c hp).prodMk continuous_snd.norm.continuousAt).continuousWithinAt
  have heq : D.src = {p : Real.Angle × ℂ | p.1 - D.c ≠ π} ∩
      (fun p : Real.Angle × ℂ => ((p.1 - D.c).toReal, ‖p.2‖)) ⁻¹' (Ioo D.a D.b ×ˢ Iio D.R) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ne_pi_of_toReal_mem D.hb h1, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage hS (isOpen_Ioo.prod isOpen_Iio)

theorem continuousAt_tOf {q : Real.Angle × ℂ} (h : q.1 - D.u₀ ≠ π) : ContinuousAt D.tOf q :=
  (continuousAt_toReal_fst_sub D.u₀ h).div_const _

theorem isOpen_tgt : IsOpen D.tgt := by
  have hS : IsOpen {q : Real.Angle × ℂ | q.1 - D.u₀ ≠ π} :=
    isOpen_ne_fun (continuous_fst.sub continuous_const) continuous_const
  have hcont : ContinuousOn (fun q : Real.Angle × ℂ => (D.tOf q, ‖q.2 - D.wc (D.tOf q)‖))
      {q : Real.Angle × ℂ | q.1 - D.u₀ ≠ π} := fun q hq =>
    ((D.continuousAt_tOf hq).prodMk (continuous_snd.continuousAt.sub
      (D.hwc.continuousAt.comp (D.continuousAt_tOf hq))).norm).continuousWithinAt
  have heq : D.tgt = {q : Real.Angle × ℂ | q.1 - D.u₀ ≠ π} ∩
      (fun q : Real.Angle × ℂ => (D.tOf q, ‖q.2 - D.wc (D.tOf q)‖)) ⁻¹' (Ioo D.a D.b ×ˢ Iio (D.r * D.R)) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨D.ne_pi_of_mem_tgt h1, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage hS (isOpen_Ioo.prod isOpen_Iio)

theorem continuousOn_toFun' : ContinuousOn D.toFun' D.src := by
  intro p hp
  have hne : p.1 - D.c ≠ π := ne_pi_of_toReal_mem D.hb hp.1
  have ht := continuousAt_toReal_fst_sub D.c hne
  refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
  · exact continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp (continuousAt_const.mul ht))
  · exact (D.hwc.continuousAt.comp ht).add (continuousAt_const.mul
      ((continuous_frameMap D.cj).continuousAt.comp ((D.hα.continuousAt.comp ht).prodMk continuous_snd.continuousAt)))

theorem continuousOn_invFun' : ContinuousOn D.invFun' D.tgt := by
  intro q hq
  have ht := D.continuousAt_tOf (D.ne_pi_of_mem_tgt hq.1)
  refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
  · exact continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp ht)
  · exact (continuous_frameInv D.cj).continuousAt.comp ((D.hα.continuousAt.comp ht).prodMk
      ((continuous_snd.continuousAt.sub (D.hwc.continuousAt.comp ht)).div_const _))

/-- **The graph tube chart.** -/
def chart : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) where
  toFun := D.toFun'
  invFun := D.invFun'
  source := D.src
  target := D.tgt
  map_source' _ hp := D.map_src hp
  map_target' _ hq := D.map_tgt hq
  left_inv' _ hp := D.left_inv'' hp
  right_inv' _ hq := D.right_inv'' hq
  open_source := D.isOpen_src
  open_target := D.isOpen_tgt
  continuousOn_toFun := D.continuousOn_toFun'
  continuousOn_invFun := D.continuousOn_invFun'

theorem chart_apply (p : Real.Angle × ℂ) : D.chart p = D.toFun' p := rfl
theorem chart_source : D.chart.source = D.src := rfl
theorem chart_target : D.chart.target = D.tgt := rfl

end GraphTubeData

/-! ### Polar pieces: corners and flattened half-ellipse hooks -/

/-- The in-plane direction of a hook: `1` (hook A, plane `(θ, Re w)`) or `i` (hook B, plane `(θ, Im w)`). -/
def eV (hookB : Bool) : ℂ := if hookB then Complex.I else 1
/-- The normal direction of a hook: `i` (hook A) or `-1` (hook B). -/
def nV (hookB : Bool) : ℂ := if hookB then -1 else Complex.I

theorem eV_nV_decomp (hookB : Bool) (v : ℂ) :
    (((v * (starRingEnd ℂ) (eV hookB)).re : ℝ) : ℂ) * eV hookB +
      (((v * (starRingEnd ℂ) (nV hookB)).re : ℝ) : ℂ) * nV hookB = v := by
  cases hookB <;> apply Complex.ext <;> simp [eV, nV]

theorem re_comb_conj_eV (hookB : Bool) (x y : ℝ) :
    (((x : ℂ) * eV hookB + (y : ℂ) * nV hookB) * (starRingEnd ℂ) (eV hookB)).re = x := by
  cases hookB <;> simp [eV, nV]

theorem re_comb_conj_nV (hookB : Bool) (x y : ℝ) :
    (((x : ℂ) * eV hookB + (y : ℂ) * nV hookB) * (starRingEnd ℂ) (nV hookB)).re = y := by
  cases hookB <;> simp [eV, nV]

theorem norm_rot (φ : ℝ) : ‖Complex.exp (-((φ : ℂ) * Complex.I))‖ = 1 := norm_exp_neg_ofReal_mul_I φ

/-- `cos φ + sin φ · i = e^{iφ}`. -/
theorem cos_add_sin_mul_I_eq (φ : ℝ) :
    ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * Complex.I = Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Data of a polar piece: a turn of the tube around the centre `(θc, wc)` in the plane spanned by the circle
direction (scaled by `ε`) and `eV hookB`, at radius `ρ`, swept by the angle `φ₀ + κ t` (a range shorter than `2π`),
cross-section radius `r · R`.  With `ε = 1` it is a circular corner; with small `|ε|` and a half-turn it is a
flattened half-ellipse, i.e. a whole hook. -/
structure PolarData where
  c : Real.Angle
  a : ℝ
  b : ℝ
  φ₀ : ℝ
  κ : ℝ
  φm : ℝ
  θc : Real.Angle
  wc : ℂ
  hookB : Bool
  ε : ℝ
  ρ : ℝ
  r : ℝ
  R : ℝ
  ha : -π < a
  hb : b < π
  hκ : κ ≠ 0
  hφ : ∀ t ∈ Ioo a b, |φ₀ + κ * t - φm| < π
  hε : ε ≠ 0
  hr : 0 < r
  hR : 0 < R
  hrR : r * R < ρ
  hρπ : |ε| * (ρ + r * R) < π

namespace PolarData

variable (D : PolarData)

def dOf (ζ : ℂ) : ℝ := D.ρ + D.r * ζ.re
def angT (t : ℝ) : ℝ := D.φ₀ + D.κ * t

/-- The polar map. -/
def toFun' (p : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (D.θc + ((D.ε * (D.dOf p.2 * Real.cos (D.angT (p.1 - D.c).toReal)) : ℝ) : Real.Angle),
    D.wc + ((D.dOf p.2 * Real.sin (D.angT (p.1 - D.c).toReal) : ℝ) : ℂ) * eV D.hookB +
      ((D.r * p.2.im : ℝ) : ℂ) * nV D.hookB)

def aOf (q : Real.Angle × ℂ) : ℝ := (q.1 - D.θc).toReal / D.ε
def bOf (q : Real.Angle × ℂ) : ℝ := ((q.2 - D.wc) * (starRingEnd ℂ) (eV D.hookB)).re
def mOf (q : Real.Angle × ℂ) : ℝ := ((q.2 - D.wc) * (starRingEnd ℂ) (nV D.hookB)).re
def zOf (q : Real.Angle × ℂ) : ℂ := (D.aOf q : ℂ) + (D.bOf q : ℂ) * Complex.I
def rotM : ℂ := Complex.exp (-((D.φm : ℂ) * Complex.I))
def angOf (q : Real.Angle × ℂ) : ℝ := D.φm + Complex.arg (D.zOf q * D.rotM)
def tOf (q : Real.Angle × ℂ) : ℝ := (D.angOf q - D.φ₀) / D.κ
def ζOf (q : Real.Angle × ℂ) : ℂ := (((‖D.zOf q‖ - D.ρ) / D.r : ℝ) : ℂ) + ((D.mOf q / D.r : ℝ) : ℂ) * Complex.I

/-- The inverse map. -/
def invFun' (q : Real.Angle × ℂ) : Real.Angle × ℂ := (D.c + ((D.tOf q : ℝ) : Real.Angle), D.ζOf q)

def src : Set (Real.Angle × ℂ) := {p | (p.1 - D.c).toReal ∈ Ioo D.a D.b ∧ ‖p.2‖ < D.R}
def tgt : Set (Real.Angle × ℂ) :=
  {q | q.1 - D.θc ≠ π ∧ D.zOf q * D.rotM ∈ Complex.slitPlane ∧ D.tOf q ∈ Ioo D.a D.b ∧ ‖D.ζOf q‖ < D.R}

theorem dOf_bounds {ζ : ℂ} (hζ : ‖ζ‖ < D.R) : 0 < D.dOf ζ ∧ |D.ε| * D.dOf ζ < π := by
  have h1 : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
  have h2 : D.r * |ζ.re| < D.r * D.R := mul_lt_mul_of_pos_left (h1.trans_lt hζ) D.hr
  have h3 := abs_le.1 (show |D.r * ζ.re| ≤ D.r * |ζ.re| by rw [abs_mul, abs_of_pos D.hr])
  have hd1 : D.dOf ζ < D.ρ + D.r * D.R := by unfold dOf; linarith
  refine ⟨by unfold dOf; linarith [D.hrR], ?_⟩
  calc |D.ε| * D.dOf ζ ≤ |D.ε| * (D.ρ + D.r * D.R) := mul_le_mul_of_nonneg_left hd1.le (abs_nonneg _)
    _ < π := D.hρπ

theorem abs_eps_mul_lt {ζ : ℂ} (hζ : ‖ζ‖ < D.R) (x : ℝ) : |D.ε * (D.dOf ζ * Real.cos x)| < π := by
  obtain ⟨hd0, hdπ⟩ := D.dOf_bounds hζ
  rw [abs_mul, abs_mul, abs_of_pos hd0]
  calc |D.ε| * (D.dOf ζ * |Real.cos x|) ≤ |D.ε| * (D.dOf ζ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) hd0.le) (abs_nonneg _)
    _ < π := by rw [mul_one]; exact hdπ

theorem toReal_coe_of_mem {t : ℝ} (ht : t ∈ Ioo D.a D.b) : ((t : ℝ) : Real.Angle).toReal = t := by
  rw [Real.Angle.toReal_coe_eq_self_iff]
  exact ⟨D.ha.trans ht.1, (ht.2.trans D.hb).le⟩

section OfSrc

variable {D} {p : Real.Angle × ℂ} (hp : p ∈ D.src)
include hp

theorem toReal_toFun' :
    ((D.toFun' p).1 - D.θc).toReal = D.ε * (D.dOf p.2 * Real.cos (D.angT (p.1 - D.c).toReal)) := by
  unfold toFun'
  simp only
  rw [add_sub_cancel_left, Real.Angle.toReal_coe_eq_self_iff]
  have hb := abs_lt.1 (D.abs_eps_mul_lt hp.2 (D.angT (p.1 - D.c).toReal))
  exact ⟨hb.1, hb.2.le⟩

theorem aOf_toFun' : D.aOf (D.toFun' p) = D.dOf p.2 * Real.cos (D.angT (p.1 - D.c).toReal) := by
  unfold aOf
  rw [toReal_toFun' hp, mul_div_cancel_left₀ _ D.hε]

omit hp in
theorem bOf_toFun' : D.bOf (D.toFun' p) = D.dOf p.2 * Real.sin (D.angT (p.1 - D.c).toReal) := by
  unfold bOf toFun'
  simp only
  rw [add_assoc, add_sub_cancel_left]
  exact re_comb_conj_eV _ _ _

omit hp in
theorem mOf_toFun' : D.mOf (D.toFun' p) = D.r * p.2.im := by
  unfold mOf toFun'
  simp only
  rw [add_assoc, add_sub_cancel_left]
  exact re_comb_conj_nV _ _ _

theorem zOf_toFun' : D.zOf (D.toFun' p) =
    (D.dOf p.2 : ℂ) * Complex.exp ((D.angT (p.1 - D.c).toReal : ℂ) * Complex.I) := by
  unfold zOf
  rw [aOf_toFun' hp, bOf_toFun', ← cos_add_sin_mul_I_eq]
  push_cast
  ring

theorem zOf_rot_toFun' : D.zOf (D.toFun' p) * D.rotM =
    (D.dOf p.2 : ℂ) * (Complex.cos ((D.angT (p.1 - D.c).toReal - D.φm : ℝ) : ℂ) +
      Complex.sin ((D.angT (p.1 - D.c).toReal - D.φm : ℝ) : ℂ) * Complex.I) := by
  rw [zOf_toFun' hp, ← Complex.exp_mul_I, rotM, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem arg_zOf_rot_toFun' :
    Complex.arg (D.zOf (D.toFun' p) * D.rotM) = D.angT (p.1 - D.c).toReal - D.φm := by
  obtain ⟨hd0, -⟩ := D.dOf_bounds hp.2
  have hψ := D.hφ _ hp.1
  rw [abs_lt] at hψ
  rw [zOf_rot_toFun' hp, Complex.arg_mul_cos_add_sin_mul_I hd0 ⟨by unfold angT; linarith [Real.pi_pos],
    by unfold angT; linarith [Real.pi_pos]⟩]

theorem angOf_toFun' : D.angOf (D.toFun' p) = D.angT (p.1 - D.c).toReal := by
  unfold angOf
  rw [arg_zOf_rot_toFun' hp]
  ring

theorem tOf_toFun' : D.tOf (D.toFun' p) = (p.1 - D.c).toReal := by
  unfold tOf
  rw [angOf_toFun' hp]
  unfold angT
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ D.hκ]

theorem norm_zOf_toFun' : ‖D.zOf (D.toFun' p)‖ = D.dOf p.2 := by
  obtain ⟨hd0, -⟩ := D.dOf_bounds hp.2
  rw [zOf_toFun' hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem ζOf_toFun' : D.ζOf (D.toFun' p) = p.2 := by
  unfold ζOf
  rw [norm_zOf_toFun' hp, mOf_toFun']
  unfold dOf
  apply Complex.ext <;> simp [D.hr.ne']

end OfSrc

theorem zOf_eq_polar (q : Real.Angle × ℂ) :
    D.zOf q = (‖D.zOf q‖ : ℂ) * Complex.exp ((D.angOf q : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (D.zOf q * D.rotM)
  have hn : ‖D.zOf q * D.rotM‖ = ‖D.zOf q‖ := by rw [norm_mul, rotM, norm_rot, mul_one]
  rw [hn] at h
  have hexp : D.rotM * Complex.exp ((D.φm : ℂ) * Complex.I) = 1 := by
    rw [rotM, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc D.zOf q = D.zOf q * D.rotM * Complex.exp ((D.φm : ℂ) * Complex.I) := by rw [mul_assoc, hexp, mul_one]
    _ = (‖D.zOf q‖ : ℂ) * Complex.exp ((Complex.arg (D.zOf q * D.rotM) : ℂ) * Complex.I) *
        Complex.exp ((D.φm : ℂ) * Complex.I) := by rw [h]
    _ = (‖D.zOf q‖ : ℂ) * Complex.exp ((D.angOf q : ℂ) * Complex.I) := by
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        unfold angOf
        push_cast
        ring

theorem norm_mul_cos_angOf (q : Real.Angle × ℂ) : ‖D.zOf q‖ * Real.cos (D.angOf q) = D.aOf q := by
  have h := congrArg Complex.re (D.zOf_eq_polar q)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  simp only [zOf, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, mul_one, add_zero] at h
  exact h.symm

theorem norm_mul_sin_angOf (q : Real.Angle × ℂ) : ‖D.zOf q‖ * Real.sin (D.angOf q) = D.bOf q := by
  have h := congrArg Complex.im (D.zOf_eq_polar q)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  simp only [zOf, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_add, mul_one, add_zero, zero_mul] at h
  exact h.symm

theorem map_src {p : Real.Angle × ℂ} (hp : p ∈ D.src) : D.toFun' p ∈ D.tgt := by
  obtain ⟨hd0, -⟩ := D.dOf_bounds hp.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hπ
    have h := toReal_toFun' hp
    rw [hπ, Real.Angle.toReal_pi] at h
    have hb := D.abs_eps_mul_lt hp.2 (D.angT (p.1 - D.c).toReal)
    rw [← h, abs_of_pos Real.pi_pos] at hb
    exact lt_irrefl _ hb
  · have hψ := D.hφ _ hp.1
    rw [abs_lt] at hψ
    rw [Complex.mem_slitPlane_iff_arg, arg_zOf_rot_toFun' hp]
    refine ⟨by unfold angT; linarith, ?_⟩
    rw [zOf_rot_toFun' hp]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 hd0.ne') ?_
    rw [← Complex.exp_mul_I]
    exact Complex.exp_ne_zero _
  · rw [tOf_toFun' hp]; exact hp.1
  · rw [ζOf_toFun' hp]; exact hp.2

theorem map_tgt {q : Real.Angle × ℂ} (hq : q ∈ D.tgt) : D.invFun' q ∈ D.src := by
  refine ⟨?_, hq.2.2.2⟩
  show ((D.c + ((D.tOf q : ℝ) : Real.Angle)) - D.c).toReal ∈ Ioo D.a D.b
  rw [add_sub_cancel_left, D.toReal_coe_of_mem hq.2.2.1]
  exact hq.2.2.1

theorem left_inv'' {p : Real.Angle × ℂ} (hp : p ∈ D.src) : D.invFun' (D.toFun' p) = p := by
  unfold invFun'
  rw [tOf_toFun' hp, ζOf_toFun' hp, Real.Angle.coe_toReal, add_sub_cancel]

theorem right_inv'' {q : Real.Angle × ℂ} (hq : q ∈ D.tgt) : D.toFun' (D.invFun' q) = q := by
  have ht : ((D.invFun' q).1 - D.c).toReal = D.tOf q := by
    show ((D.c + ((D.tOf q : ℝ) : Real.Angle)) - D.c).toReal = D.tOf q
    rw [add_sub_cancel_left, D.toReal_coe_of_mem hq.2.2.1]
  have hang : D.angT (D.tOf q) = D.angOf q := by
    unfold angT tOf
    rw [mul_div_cancel₀ _ D.hκ]
    ring
  have hd : D.dOf (D.invFun' q).2 = ‖D.zOf q‖ := by
    show D.ρ + D.r * (D.ζOf q).re = ‖D.zOf q‖
    unfold ζOf
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]
    field_simp [D.hr.ne']
    ring
  have him : D.r * (D.invFun' q).2.im = D.mOf q := by
    show D.r * (D.ζOf q).im = D.mOf q
    unfold ζOf
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, zero_add, mul_one, add_zero]
    field_simp [D.hr.ne']
  unfold toFun'
  rw [ht, hang, hd, him, D.norm_mul_cos_angOf, D.norm_mul_sin_angOf]
  refine Prod.ext ?_ ?_
  · show D.θc + ((D.ε * D.aOf q : ℝ) : Real.Angle) = q.1
    unfold aOf
    rw [mul_div_cancel₀ _ D.hε, Real.Angle.coe_toReal, add_sub_cancel]
  · show D.wc + ((D.bOf q : ℝ) : ℂ) * eV D.hookB + ((D.mOf q : ℝ) : ℂ) * nV D.hookB = q.2
    unfold bOf mOf
    rw [add_assoc, eV_nV_decomp, add_sub_cancel]

theorem continuousAt_aOf {q : Real.Angle × ℂ} (h : q.1 - D.θc ≠ π) : ContinuousAt D.aOf q :=
  (GraphTubeData.continuousAt_toReal_fst_sub D.θc h).div_const _

theorem continuousAt_zOf {q : Real.Angle × ℂ} (h : q.1 - D.θc ≠ π) : ContinuousAt D.zOf q := by
  unfold zOf bOf
  exact (Complex.continuous_ofReal.continuousAt.comp (D.continuousAt_aOf h)).add
    ((Complex.continuous_ofReal.continuousAt.comp (Complex.continuous_re.continuousAt.comp
      ((continuous_snd.sub continuous_const).mul continuous_const).continuousAt)).mul continuousAt_const)

theorem continuousAt_tOf {q : Real.Angle × ℂ} (h : q.1 - D.θc ≠ π) (hs : D.zOf q * D.rotM ∈ Complex.slitPlane) :
    ContinuousAt D.tOf q := by
  have hz : ContinuousAt (fun q' : Real.Angle × ℂ => D.zOf q' * D.rotM) q :=
    (D.continuousAt_zOf h).mul continuousAt_const
  have harg : ContinuousAt (fun q' : Real.Angle × ℂ => Complex.arg (D.zOf q' * D.rotM)) q :=
    ContinuousAt.comp (g := Complex.arg) (f := fun q' : Real.Angle × ℂ => D.zOf q' * D.rotM) (x := q)
      (Complex.continuousAt_arg hs) hz
  have hang : ContinuousAt D.angOf q := continuousAt_const.add harg
  unfold tOf
  exact (hang.sub continuousAt_const).div_const _

theorem continuousAt_ζOf {q : Real.Angle × ℂ} (h : q.1 - D.θc ≠ π) : ContinuousAt D.ζOf q := by
  unfold ζOf mOf
  exact (Complex.continuous_ofReal.continuousAt.comp (((D.continuousAt_zOf h).norm.sub continuousAt_const).div_const
    _)).add ((Complex.continuous_ofReal.continuousAt.comp ((Complex.continuous_re.continuousAt.comp
      ((continuous_snd.sub continuous_const).mul continuous_const).continuousAt).div_const _)).mul continuousAt_const)

theorem isOpen_src : IsOpen D.src := by
  have hS : IsOpen {p : Real.Angle × ℂ | p.1 - D.c ≠ π} :=
    isOpen_ne_fun (continuous_fst.sub continuous_const) continuous_const
  have hcont : ContinuousOn (fun p : Real.Angle × ℂ => ((p.1 - D.c).toReal, ‖p.2‖))
      {p : Real.Angle × ℂ | p.1 - D.c ≠ π} := fun p hp =>
    ((GraphTubeData.continuousAt_toReal_fst_sub D.c hp).prodMk continuous_snd.norm.continuousAt).continuousWithinAt
  have heq : D.src = {p : Real.Angle × ℂ | p.1 - D.c ≠ π} ∩
      (fun p : Real.Angle × ℂ => ((p.1 - D.c).toReal, ‖p.2‖)) ⁻¹' (Ioo D.a D.b ×ˢ Iio D.R) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨GraphTubeData.ne_pi_of_toReal_mem D.hb h1, h1, h2⟩
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
  rw [heq]
  exact hcont.isOpen_inter_preimage hS (isOpen_Ioo.prod isOpen_Iio)

theorem isOpen_tgt : IsOpen D.tgt := by
  have hS₁ : IsOpen {q : Real.Angle × ℂ | q.1 - D.θc ≠ π} :=
    isOpen_ne_fun (continuous_fst.sub continuous_const) continuous_const
  have hc₁ : ContinuousOn (fun q : Real.Angle × ℂ => D.zOf q * D.rotM) {q : Real.Angle × ℂ | q.1 - D.θc ≠ π} :=
    fun q hq => ((D.continuousAt_zOf hq).mul continuousAt_const).continuousWithinAt
  have hS₂ := hc₁.isOpen_inter_preimage hS₁ Complex.isOpen_slitPlane
  have hc₂ : ContinuousOn (fun q : Real.Angle × ℂ => (D.tOf q, ‖D.ζOf q‖))
      ({q : Real.Angle × ℂ | q.1 - D.θc ≠ π} ∩ (fun q => D.zOf q * D.rotM) ⁻¹' Complex.slitPlane) :=
    fun q hq => ((D.continuousAt_tOf hq.1 hq.2).prodMk (D.continuousAt_ζOf hq.1).norm).continuousWithinAt
  have heq : D.tgt = ({q : Real.Angle × ℂ | q.1 - D.θc ≠ π} ∩ (fun q => D.zOf q * D.rotM) ⁻¹' Complex.slitPlane) ∩
      (fun q : Real.Angle × ℂ => (D.tOf q, ‖D.ζOf q‖)) ⁻¹' (Ioo D.a D.b ×ˢ Iio D.R) := by
    ext q
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, h2, h3, h4⟩
  rw [heq]
  exact hc₂.isOpen_inter_preimage hS₂ (isOpen_Ioo.prod isOpen_Iio)

theorem continuousOn_toFun' : ContinuousOn D.toFun' D.src := by
  intro p hp
  have hne : p.1 - D.c ≠ π := GraphTubeData.ne_pi_of_toReal_mem D.hb hp.1
  have ht := GraphTubeData.continuousAt_toReal_fst_sub D.c hne
  have hang : ContinuousAt (fun p : Real.Angle × ℂ => D.angT (p.1 - D.c).toReal) p := by
    unfold angT; exact continuousAt_const.add (continuousAt_const.mul ht)
  have hd : ContinuousAt (fun p : Real.Angle × ℂ => D.dOf p.2) p := by
    unfold dOf; exact continuousAt_const.add (continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp continuous_snd.continuousAt))
  refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ ?_)
  · exact continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp
      (continuousAt_const.mul (hd.mul (Real.continuous_cos.continuousAt.comp hang))))
  · exact (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
      (hd.mul (Real.continuous_sin.continuousAt.comp hang))).mul continuousAt_const)).add
      ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
        (Complex.continuous_im.continuousAt.comp continuous_snd.continuousAt))).mul continuousAt_const)

theorem continuousOn_invFun' : ContinuousOn D.invFun' D.tgt := by
  intro q hq
  refine ContinuousAt.continuousWithinAt (ContinuousAt.prodMk ?_ (D.continuousAt_ζOf hq.1))
  exact continuousAt_const.add (Real.Angle.continuous_coe.continuousAt.comp (D.continuousAt_tOf hq.1 hq.2.1))

/-- **The polar chart.** -/
def chart : OpenPartialHomeomorph (Real.Angle × ℂ) (Real.Angle × ℂ) where
  toFun := D.toFun'
  invFun := D.invFun'
  source := D.src
  target := D.tgt
  map_source' _ hp := D.map_src hp
  map_target' _ hq := D.map_tgt hq
  left_inv' _ hp := D.left_inv'' hp
  right_inv' _ hq := D.right_inv'' hq
  open_source := D.isOpen_src
  open_target := D.isOpen_tgt
  continuousOn_toFun := D.continuousOn_toFun'
  continuousOn_invFun := D.continuousOn_invFun'

theorem chart_apply (p : Real.Angle × ℂ) : D.chart p = D.toFun' p := rfl
theorem chart_source : D.chart.source = D.src := rfl
theorem chart_target : D.chart.target = D.tgt := rfl
theorem chart_symm_apply (q : Real.Angle × ℂ) : D.chart.symm q = D.invFun' q := rfl

end PolarData

end Poincare4D.BingShrinking.Whitehead
