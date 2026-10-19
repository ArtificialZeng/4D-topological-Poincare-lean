import MoveTools

/-!
# Unclasping the standard Whitehead loop: Addendum B on the model

Freedman 1982, Theorem 7.4, Addendum B (pp. 423–424): the defining sequence of a Whitehead decomposition consists of
4-dimensional solid tori `T_{i+1} ⊂ interior T_i`, the inclusions are "null isotopic (homotopy implies isotopy for
1-complexes in 4-manifolds) so `T_{i+1}` may be shrunk small inside `T_i`"; Addendum D (p. 424) applies this to
the §6 decomposition. The proof of Theorem 7.4 (p. 423) describes the move: a *lift* ("shears in the fourth
coordinate to exchange self-clasping … with clasping" of two different levels) followed by a *twist* placing the
next stage in a fixed rod, tapered to the identity near the boundary.

This file carries that out explicitly on the standard model `Ambient = S¹ × ℝ × ℂ` (`WhiteheadModel`) for the
**standard clasped loop** `whiteheadLoop ⊂ solidTorus (1/2)`: a rectilinear closed curve of winding number `0`
consisting of two long strands `P`, `Q` at fibre positions `(±1/2, -1/4)`, a hook 1 in the plane `y₂ = -1/4`
(legs at `y₁ = ±1/2`, crossbar at `θ₁ = -π/8`), a hook 2 in the plane `y₁ = 0` (legs at `y₂ = ±1/2`, crossbar at
`θ₂ = -3π/16`), and two L-shaped connectors at `θ = π/4`. The crossbar of hook 2 pierces the rectangle spanned by
hook 1 exactly once (at `(θ₂, 0, -1/4, 0)`): the two hooks are clasped, and the loop is Freedman's Whitehead curve.

The moves (all explicit homeomorphisms of the model with explicit inverses, supported in `solidTorus (7/8)`):

* `unclaspTwist` — the lift: a `fibreTwist` rotating the fibre plane `(y₂, y₃)` by `π/2` near the crossbar of
  hook 2 (`|θ - θ₂| < π/32`, `|y₁| < 1/4`, `‖w‖ < 7/8`); the crossbar moves from the `y₂`-axis to the `y₃`-axis
  and no longer meets the plane `y₂ = -1/4` of hook 1: the clasp is undone, and nothing else moves;
* `unclaspShear` — the twist: a `circleShear` by `ρmax = 3π/32` on the fibre neighbourhood of the moved hook 2
  (away from the fibre point `c₁ = (-1/4, 0)` of hook 1), sliding hook 2 into `θ ∈ [θ₂ + ρmax, π/4 + ρmax]`; the
  moved loop then misses the open arc `(θ₁, θ₂ + ρmax)` of length `π/32`;
* `unclaspShrink k` — `k` iterations of the box shrink (`MoveTools`) in the box centred at the antipode `θ₀` of
  that arc (`R₁ = 127π/128`, `R₂ = 7/8`): every point of the moved loop has box norm `≤ 126/127 < 1`, so finitely
  many iterations bring it into the inner half-box.

Main results: `unclaspMove_mem_le_quarter` (the composite move carries the loop into `{boxNorm ≤ 1/4}`),
`unclaspMove_apply_of_notMem` (identity outside `solidTorus (7/8)`), `unclaspMove_mem_solidTorus` (every solid
torus preserved), and `exists_unclasp_tube`: for some `r₀ > 0` the closed `r₀`-tube around the loop lies in
`solidTorus 1` and is carried into the half-box — the hypothesis of `shrinksInside_of_boxCharts_of_move`
(`BoxChartShrinking`) for a stage whose components are such tubes. No general-position, isotopy-extension or
tubular-neighbourhood theorem is used; the only non-constructive step is the choice of `r₀` by compactness.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Function Real

/-! ### Piecewise-linear cutoffs -/

/-- `cut r s t`: `1` for `|t| ≤ r`, linear to `0` at `|t| = s`, `0` beyond (`r < s`). -/
def cut (r s t : ℝ) : ℝ := max 0 (min 1 ((s - |t|) / (s - r)))

theorem continuous_cut (r s : ℝ) : Continuous (cut r s) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_abs).div_const _))

theorem cut_nonneg (r s t : ℝ) : 0 ≤ cut r s t := le_max_left _ _

theorem cut_le_one (r s t : ℝ) : cut r s t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cut_of_abs_le {r s t : ℝ} (hrs : r < s) (h : |t| ≤ r) : cut r s t = 1 := by
  unfold cut
  have : 1 ≤ (s - |t|) / (s - r) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem cut_of_le_abs {r s t : ℝ} (hrs : r < s) (h : s ≤ |t|) : cut r s t = 0 := by
  unfold cut
  have : (s - |t|) / (s - r) ≤ 0 := div_nonpos_iff.2 (Or.inr ⟨by linarith, by linarith⟩)
  rw [max_eq_left ((min_le_right _ _).trans this)]

/-- `rcut r s t = 1 - cut r s t`: `0` for `|t| ≤ r`, `1` for `|t| ≥ s`. -/
def rcut (r s t : ℝ) : ℝ := 1 - cut r s t

theorem continuous_rcut (r s : ℝ) : Continuous (rcut r s) := continuous_const.sub (continuous_cut r s)

theorem rcut_nonneg (r s t : ℝ) : 0 ≤ rcut r s t := by unfold rcut; linarith [cut_le_one r s t]

theorem rcut_le_one (r s t : ℝ) : rcut r s t ≤ 1 := by unfold rcut; linarith [cut_nonneg r s t]

theorem rcut_of_abs_le {r s t : ℝ} (hrs : r < s) (h : |t| ≤ r) : rcut r s t = 0 := by
  rw [rcut, cut_of_abs_le hrs h, sub_self]

theorem rcut_of_le_abs {r s t : ℝ} (hrs : r < s) (h : s ≤ |t|) : rcut r s t = 1 := by
  rw [rcut, cut_of_le_abs hrs h, sub_zero]

/-! ### Cutoffs in the circle coordinate -/

/-- A continuous function of the lift `(θ - c).toReal` which vanishes for `|t| ≥ δ` (`δ < π`) is continuous on
the circle (near the antipode `c + π` it vanishes identically). -/
theorem continuous_comp_toReal_sub {f : ℝ → ℝ} (hf : Continuous f) (c : Real.Angle) {δ : ℝ} (hδ : δ < π)
    (h0 : ∀ t : ℝ, δ ≤ |t| → f t = 0) : Continuous fun θ : Real.Angle => f (θ - c).toReal := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  by_cases hθ : θ - c = π
  · have hopen : IsOpen {φ : Real.Angle | δ < ‖φ - c‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hmem : θ ∈ {φ : Real.Angle | δ < ‖φ - c‖} := by
      show δ < ‖θ - c‖
      rw [hθ, norm_angle_eq_abs_toReal, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
      exact hδ
    have hev : (fun φ : Real.Angle => f (φ - c).toReal) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hmem] with φ hφ
      exact h0 _ (by rw [← norm_angle_eq_abs_toReal]; exact le_of_lt hφ)
    exact continuousAt_const.congr hev.symm
  · exact ContinuousAt.comp (f := fun θ : Real.Angle => (θ - c).toReal) hf.continuousAt
      (ContinuousAt.comp (f := fun θ : Real.Angle => θ - c) (continuousAt_toReal hθ)
        (continuous_id.sub continuous_const).continuousAt)

/-- The lift of a coerced real in `(-π, π]`. -/
theorem toReal_coe_sub_coe {s t : ℝ} (h1 : -π < s - t) (h2 : s - t ≤ π) :
    ((s : Real.Angle) - (t : Real.Angle)).toReal = s - t := by
  rw [← Real.Angle.coe_sub, Real.Angle.toReal_coe_eq_self_iff]
  exact ⟨h1, h2⟩

/-- The norm of a coerced real with `|u| ≤ π` is `|u|`. -/
theorem norm_angle_coe {u : ℝ} (h : |u| ≤ π) : ‖(u : Real.Angle)‖ = |u| :=
  (AddCircle.norm_coe_eq_abs_iff (p := 2 * π) Real.two_pi_pos.ne').2
    (by rw [abs_of_pos Real.two_pi_pos]; linarith)

/-! ### Parameters -/

/-- Hook 1 starts at `-aPar`. -/
def aPar : ℝ := π / 4
/-- The crossbar of hook 1. -/
def θ₁r : ℝ := -(π / 8)
/-- The crossbar of hook 2 (`θ₁ - π/16`). -/
def θ₂r : ℝ := -(3 * π / 16)
/-- The connectors; the strands run from `bPar` to `2π - aPar`. -/
def bPar : ℝ := π / 4
/-- The circle shear of the moved hook 2. -/
def ρmax : ℝ := 3 * π / 32
/-- The centre of the box: antipode of the centre `-7π/64` of the arc `(θ₁, θ₂ + ρmax)` missed by the moved loop. -/
def θ₀r : ℝ := 57 * π / 64
/-- The fibre point `(y₂, y₃) = (-1/4, 0)` of the strands and of hook 1. -/
def c₁ : ℂ := ((-(1 / 4) : ℝ) : ℂ)

theorem norm_c₁ : ‖c₁‖ = 1 / 4 := by
  rw [c₁, Complex.norm_real, Real.norm_eq_abs]; norm_num

/-! ### The moves -/

/-- Cutoff in `y₁`: `1` for `|y₁| ≤ 1/8`, `0` for `|y₁| ≥ 1/4`. -/
def cutY (y₁ : ℝ) : ℝ := cut (1 / 8) (1 / 4) y₁

/-- Cutoff in `θ` around the crossbar of hook 2: `1` for `‖θ - θ₂‖ ≤ π/64`, `0` for `‖θ - θ₂‖ ≥ π/32`. -/
def cutΘ (θ : Real.Angle) : ℝ := cut (π / 64) (π / 32) (θ - (θ₂r : Real.Angle)).toReal

theorem continuous_cutΘ : Continuous cutΘ :=
  continuous_comp_toReal_sub (continuous_cut _ _) _ (by linarith [Real.pi_pos]) fun t ht =>
    cut_of_le_abs (by linarith [Real.pi_pos]) ht

/-- The twist angle data: `π/2` near `(θ₂, y₁ = 0)`. -/
def twistA (q : Real.Angle × ℝ) : ℝ := π / 2 * cutΘ q.1 * cutY q.2

theorem continuous_twistA : Continuous twistA :=
  (continuous_const.mul (continuous_cutΘ.comp continuous_fst)).mul ((continuous_cut _ _).comp continuous_snd)

/-- Radial taper of the twist and of the shear: `1` for `‖w‖ ≤ 3/4`, `0` for `‖w‖ ≥ 7/8`. -/
def twistB (r : ℝ) : ℝ := cut (3 / 4) (7 / 8) r

theorem continuous_twistB : Continuous twistB := continuous_cut _ _

/-- **The lift**: rotation of the fibre plane by `π/2` near the crossbar of hook 2. -/
def unclaspTwist : Ambient ≃ₜ Ambient := fibreTwist twistA continuous_twistA twistB continuous_twistB

/-- The shear amount: `ρmax` on the fibre neighbourhood of the moved hook 2, `0` near the fibre point `c₁` of
hook 1 and for `|y₁| ≥ 1/4` or `‖w‖ ≥ 7/8`. -/
def shearρ (y : ℝ × ℂ) : ℝ := ρmax * cutY y.1 * rcut (1 / 16) (3 / 16) ‖y.2 - c₁‖ * twistB ‖y.2‖

theorem continuous_shearρ : Continuous shearρ :=
  ((continuous_const.mul ((continuous_cut _ _).comp continuous_fst)).mul
    ((continuous_rcut _ _).comp (continuous_snd.sub continuous_const).norm)).mul
    (continuous_twistB.comp continuous_snd.norm)

/-- **The twist**: circle shear by `shearρ`. -/
def unclaspShear : Ambient ≃ₜ Ambient := circleShear shearρ continuous_shearρ

/-- The box: centre `θ₀`, angular radius `127π/128`, fibre radius `7/8`. -/
def θ₀ : Real.Angle := (θ₀r : Real.Angle)
def R₁ : ℝ := 127 * π / 128
def R₂ : ℝ := 7 / 8

theorem R₁_pos : 0 < R₁ := by unfold R₁; positivity
theorem R₁_lt_pi : R₁ < π := by unfold R₁; linarith [Real.pi_pos]
theorem R₂_pos : 0 < R₂ := by norm_num [R₂]

/-- `k` iterations of the box shrink with factor `1/2`. -/
def unclaspShrink (k : ℕ) : Ambient ≃ₜ Ambient :=
  boxShrinkIter θ₀ R₁_pos R₁_lt_pi R₂_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) k

/-- **The unclasping move**: lift, twist, `k` box shrinks. -/
def unclaspMove (k : ℕ) : Ambient ≃ₜ Ambient := (unclaspTwist.trans unclaspShear).trans (unclaspShrink k)

theorem unclaspMove_apply (k : ℕ) (p : Ambient) :
    unclaspMove k p = unclaspShrink k (unclaspShear (unclaspTwist p)) := rfl

/-! ### The standard clasped loop -/

/-- A point of the model from real coordinates `(θ, y₁, y₂, y₃)`. -/
def pt (t y₁ y₂ y₃ : ℝ) : Ambient := ((t : Real.Angle), y₁, (y₂ : ℂ) + (y₃ : ℂ) * Complex.I)

theorem pt_zero_snd (t y₁ y₂ : ℝ) : (pt t y₁ y₂ 0).2 = (y₁, (y₂ : ℂ)) := by
  simp [pt]

theorem norm_pt_zero_snd (t y₁ y₂ : ℝ) : ‖(pt t y₁ y₂ 0).2‖ = max |y₁| |y₂| := by
  rw [pt_zero_snd, Prod.norm_def, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Strand `P`: fibre `(1/2, -1/4)`, `θ ∈ [π/4, 7π/4]`. -/
def strandP : Set Ambient := (fun t => pt t (1 / 2) (-(1 / 4)) 0) '' Icc bPar (2 * π - aPar)
/-- Strand `Q`: fibre `(-1/2, -1/4)`. -/
def strandQ : Set Ambient := (fun t => pt t (-(1 / 2)) (-(1 / 4)) 0) '' Icc bPar (2 * π - aPar)
/-- Hook 1, upper leg: fibre `(1/2, -1/4)`, `θ ∈ [-π/4, θ₁]`. -/
def hook1LegP : Set Ambient := (fun t => pt t (1 / 2) (-(1 / 4)) 0) '' Icc (-aPar) θ₁r
/-- Hook 1, lower leg. -/
def hook1LegQ : Set Ambient := (fun t => pt t (-(1 / 2)) (-(1 / 4)) 0) '' Icc (-aPar) θ₁r
/-- Hook 1, crossbar at `θ₁` along `y₁`, in the plane `y₂ = -1/4`. -/
def hook1Bar : Set Ambient := (fun s => pt θ₁r s (-(1 / 4)) 0) '' Icc (-(1 / 2)) (1 / 2)
/-- Hook 2, upper leg: fibre `(0, 1/2)`, `θ ∈ [θ₂, π/4]`. -/
def hook2LegU : Set Ambient := (fun t => pt t 0 (1 / 2) 0) '' Icc θ₂r bPar
/-- Hook 2, lower leg: fibre `(0, -1/2)`. -/
def hook2LegD : Set Ambient := (fun t => pt t 0 (-(1 / 2)) 0) '' Icc θ₂r bPar
/-- Hook 2, crossbar at `θ₂` along `y₂`, in the plane `y₁ = 0`; it pierces the rectangle of hook 1 at `y₂ = -1/4`. -/
def hook2Bar : Set Ambient := (fun s => pt θ₂r 0 s 0) '' Icc (-(1 / 2)) (1 / 2)
/-- Connector from `P` to hook 2 at `θ = π/4`: up in `y₂` at `y₁ = 1/2`, then in `y₁` at `y₂ = 1/2`. -/
def connP1 : Set Ambient := (fun s => pt bPar (1 / 2) s 0) '' Icc (-(1 / 4)) (1 / 2)
def connP2 : Set Ambient := (fun s => pt bPar s (1 / 2) 0) '' Icc 0 (1 / 2)
/-- Connector from `Q` to hook 2 at `θ = π/4`. -/
def connQ1 : Set Ambient := (fun s => pt bPar (-(1 / 2)) s 0) '' Icc (-(1 / 2)) (-(1 / 4))
def connQ2 : Set Ambient := (fun s => pt bPar s (-(1 / 2)) 0) '' Icc (-(1 / 2)) 0

/-- **The standard clasped Whitehead loop.** -/
def whiteheadLoop : Set Ambient :=
  strandP ∪ strandQ ∪ hook1LegP ∪ hook1LegQ ∪ hook1Bar ∪ hook2LegU ∪ hook2LegD ∪ hook2Bar ∪
    connP1 ∪ connP2 ∪ connQ1 ∪ connQ2

theorem continuous_pt_fst (y₁ y₂ y₃ : ℝ) : Continuous fun t => pt t y₁ y₂ y₃ :=
  Real.Angle.continuous_coe.prodMk continuous_const

theorem continuous_pt_y₁ (t y₂ y₃ : ℝ) : Continuous fun s => pt t s y₂ y₃ :=
  continuous_const.prodMk (continuous_id.prodMk continuous_const)

theorem continuous_pt_y₂ (t y₁ y₃ : ℝ) : Continuous fun s => pt t y₁ s y₃ :=
  continuous_const.prodMk (continuous_const.prodMk (Complex.continuous_ofReal.add continuous_const))

theorem isCompact_whiteheadLoop : IsCompact whiteheadLoop := by
  unfold whiteheadLoop strandP strandQ hook1LegP hook1LegQ hook1Bar hook2LegU hook2LegD hook2Bar connP1 connP2
    connQ1 connQ2
  refine (((((((((((isCompact_Icc.image (continuous_pt_fst _ _ _)).union
    (isCompact_Icc.image (continuous_pt_fst _ _ _))).union
    (isCompact_Icc.image (continuous_pt_fst _ _ _))).union
    (isCompact_Icc.image (continuous_pt_fst _ _ _))).union
    (isCompact_Icc.image (continuous_pt_y₁ _ _ _))).union
    (isCompact_Icc.image (continuous_pt_fst _ _ _))).union
    (isCompact_Icc.image (continuous_pt_fst _ _ _))).union
    (isCompact_Icc.image (continuous_pt_y₂ _ _ _))).union
    (isCompact_Icc.image (continuous_pt_y₂ _ _ _))).union
    (isCompact_Icc.image (continuous_pt_y₁ _ _ _))).union
    (isCompact_Icc.image (continuous_pt_y₂ _ _ _))).union
    (isCompact_Icc.image (continuous_pt_y₁ _ _ _))

/-- The loop lies in the solid torus of radius `1/2`. -/
theorem whiteheadLoop_subset : whiteheadLoop ⊆ solidTorus (1 / 2) := by
  intro p hp
  simp only [whiteheadLoop, strandP, strandQ, hook1LegP, hook1LegQ, hook1Bar, hook2LegU, hook2LegD, hook2Bar,
    connP1, connP2, connQ1, connQ2, mem_union, mem_image] at hp
  show ‖p.2‖ ≤ 1 / 2
  rcases hp with ((((((((((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) |
    ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩ <;>
    obtain ⟨h1, h2⟩ := hs <;> rw [norm_pt_zero_snd] <;> refine max_le ?_ ?_ <;>
    (rw [abs_le]; constructor <;> linarith)

/-! ### Values of the cutoffs on the loop -/

theorem cutY_half : cutY (1 / 2) = 0 := cut_of_le_abs (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)

theorem cutY_neg_half : cutY (-(1 / 2)) = 0 :=
  cut_of_le_abs (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)

theorem cutY_zero : cutY 0 = 1 := cut_of_abs_le (by norm_num) (by rw [abs_zero]; norm_num)

theorem cutΘ_θ₂ : cutΘ (θ₂r : Real.Angle) = 1 := by
  unfold cutΘ
  rw [sub_self, Real.Angle.toReal_zero]
  exact cut_of_abs_le (by linarith [Real.pi_pos]) (by rw [abs_zero]; positivity)

theorem cutΘ_θ₁ : cutΘ (θ₁r : Real.Angle) = 0 := by
  unfold cutΘ
  rw [toReal_coe_sub_coe (by unfold θ₁r θ₂r; linarith [Real.pi_pos]) (by unfold θ₁r θ₂r; linarith [Real.pi_pos])]
  refine cut_of_le_abs (by linarith [Real.pi_pos]) ?_
  unfold θ₁r θ₂r
  rw [abs_of_nonneg (by linarith [Real.pi_pos])]
  linarith [Real.pi_pos]

theorem cutΘ_b : cutΘ (bPar : Real.Angle) = 0 := by
  unfold cutΘ
  rw [toReal_coe_sub_coe (by unfold bPar θ₂r; linarith [Real.pi_pos]) (by unfold bPar θ₂r; linarith [Real.pi_pos])]
  refine cut_of_le_abs (by linarith [Real.pi_pos]) ?_
  unfold bPar θ₂r
  rw [abs_of_nonneg (by linarith [Real.pi_pos])]
  linarith [Real.pi_pos]

theorem twistB_of_le {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 3 / 4) : twistB r = 1 :=
  cut_of_abs_le (by norm_num) (by rw [abs_of_nonneg hr]; exact h)

theorem twistB_of_ge {r : ℝ} (h : 7 / 8 ≤ r) : twistB r = 0 :=
  cut_of_le_abs (by norm_num) (by rw [abs_of_nonneg (by linarith)]; exact h)

/-- The twist angle at a point of the model. -/
theorem twistAngle_eq (p : Ambient) :
    twistAngle twistA twistB p = π / 2 * cutΘ p.1 * cutY p.2.1 * twistB ‖p.2.2‖ := rfl

theorem unclaspTwist_apply_of_cutY {p : Ambient} (h : cutY p.2.1 = 0) : unclaspTwist p = p :=
  fibreTwist_apply_of_eq_zero _ _ _ _ (by rw [twistAngle_eq, h]; ring)

theorem unclaspTwist_apply_of_cutΘ {p : Ambient} (h : cutΘ p.1 = 0) : unclaspTwist p = p :=
  fibreTwist_apply_of_eq_zero _ _ _ _ (by rw [twistAngle_eq, h]; ring)

theorem unclaspShear_apply (p : Ambient) : unclaspShear p = (p.1 + (shearρ p.2 : Real.Angle), p.2) := rfl

theorem unclaspShear_apply_of_eq_zero {p : Ambient} (h : shearρ p.2 = 0) : unclaspShear p = p :=
  circleShear_apply_of_eq_zero _ _ h

theorem unclaspShear_apply_of_cutY {p : Ambient} (h : cutY p.2.1 = 0) : unclaspShear p = p :=
  circleShear_apply_of_eq_zero _ _ (by show ρmax * cutY p.2.1 * _ * _ = 0; rw [h]; ring)

/-- Points of the loop with `|y₁| = 1/2` are fixed by lift and twist. -/
theorem move_fixed_of_cutY {p : Ambient} (h : cutY p.2.1 = 0) : unclaspShear (unclaspTwist p) = p := by
  rw [unclaspTwist_apply_of_cutY h, unclaspShear_apply_of_cutY h]

/-! ### The moved loop misses the arc `(θ₁, θ₂ + ρmax)` -/

/-- The target property of a moved point: its angle is `θ₀ + u` with `|u| ≤ 63π/64`, and its fibre norm is at
most `1/2`. -/
def Good (q : Ambient) : Prop :=
  (∃ u : ℝ, |u| ≤ 63 * π / 64 ∧ q.1 = ((u + θ₀r : ℝ) : Real.Angle)) ∧ ‖q.2‖ ≤ 1 / 2

theorem good_of_param {q : Ambient} (hn : ‖q.2‖ ≤ 1 / 2) {t : ℝ} (ht : q.1 = (t : Real.Angle))
    (h : |t - θ₀r| ≤ 63 * π / 64) : Good q :=
  ⟨⟨t - θ₀r, h, by rw [ht, sub_add_cancel]⟩, hn⟩

theorem good_of_param_two_pi {q : Ambient} (hn : ‖q.2‖ ≤ 1 / 2) {t : ℝ} (ht : q.1 = (t : Real.Angle))
    (h : |t + 2 * π - θ₀r| ≤ 63 * π / 64) : Good q :=
  ⟨⟨t + 2 * π - θ₀r, h, by
    rw [ht, sub_add_cancel, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]⟩, hn⟩

theorem boxNorm_le_of_good {q : Ambient} (hq : Good q) : boxNorm θ₀ R₁ R₂ q ≤ 126 / 127 := by
  obtain ⟨⟨u, hu, hq1⟩, hq2⟩ := hq
  have hπ := Real.pi_pos
  have hu' : |u| ≤ π := hu.trans (by linarith)
  unfold boxNorm
  refine max_le ?_ ?_
  · rw [hq1, θ₀, ← Real.Angle.coe_sub, add_sub_cancel_right, norm_angle_coe hu', div_le_iff₀ R₁_pos]
    unfold R₁
    linarith
  · rw [div_le_iff₀ R₂_pos]
    unfold R₂
    linarith

theorem strandP_good {p : Ambient} (hp : p ∈ strandP) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  rw [move_fixed_of_cutY (by rw [pt_zero_snd]; exact cutY_half)]
  refine good_of_param (by rw [norm_pt_zero_snd]; norm_num) rfl ?_
  unfold bPar aPar θ₀r at *
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem strandQ_good {p : Ambient} (hp : p ∈ strandQ) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  rw [move_fixed_of_cutY (by rw [pt_zero_snd]; exact cutY_neg_half)]
  refine good_of_param (by rw [norm_pt_zero_snd]; norm_num) rfl ?_
  unfold bPar aPar θ₀r at *
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem hook1LegP_good {p : Ambient} (hp : p ∈ hook1LegP) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  rw [move_fixed_of_cutY (by rw [pt_zero_snd]; exact cutY_half)]
  refine good_of_param_two_pi (by rw [norm_pt_zero_snd]; norm_num) rfl ?_
  unfold aPar θ₁r θ₀r at *
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem hook1LegQ_good {p : Ambient} (hp : p ∈ hook1LegQ) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  rw [move_fixed_of_cutY (by rw [pt_zero_snd]; exact cutY_neg_half)]
  refine good_of_param_two_pi (by rw [norm_pt_zero_snd]; norm_num) rfl ?_
  unfold aPar θ₁r θ₀r at *
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem connP1_good {p : Ambient} (hp : p ∈ connP1) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
  rw [move_fixed_of_cutY (by rw [pt_zero_snd]; exact cutY_half)]
  have hn : ‖(pt bPar (1 / 2) s 0).2‖ ≤ 1 / 2 := by
    rw [norm_pt_zero_snd]
    refine max_le (by rw [abs_le]; constructor <;> norm_num) ?_
    rw [abs_le]; constructor <;> linarith
  refine good_of_param hn rfl ?_
  unfold bPar θ₀r
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem connQ1_good {p : Ambient} (hp : p ∈ connQ1) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
  rw [move_fixed_of_cutY (by rw [pt_zero_snd]; exact cutY_neg_half)]
  have hn : ‖(pt bPar (-(1 / 2)) s 0).2‖ ≤ 1 / 2 := by
    rw [norm_pt_zero_snd]
    refine max_le (by rw [abs_le]; constructor <;> norm_num) ?_
    rw [abs_le]; constructor <;> linarith
  refine good_of_param hn rfl ?_
  unfold bPar θ₀r
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

/-- The crossbar of hook 1 is fixed: the twist is zero at `θ₁`, and the shear vanishes at the fibre point `c₁`. -/
theorem hook1Bar_good {p : Ambient} (hp : p ∈ hook1Bar) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
  have hfix : unclaspTwist (pt θ₁r s (-(1 / 4)) 0) = pt θ₁r s (-(1 / 4)) 0 :=
    unclaspTwist_apply_of_cutΘ cutΘ_θ₁
  have hshear : shearρ (pt θ₁r s (-(1 / 4)) 0).2 = 0 := by
    rw [pt_zero_snd]
    show ρmax * cutY s * rcut (1 / 16) (3 / 16) ‖((-(1 / 4) : ℝ) : ℂ) - c₁‖ * twistB ‖((-(1 / 4) : ℝ) : ℂ)‖ = 0
    rw [c₁, sub_self, norm_zero, rcut_of_abs_le (by norm_num) (by rw [abs_zero]; norm_num)]
    ring
  rw [hfix, unclaspShear_apply_of_eq_zero hshear]
  have hn : ‖(pt θ₁r s (-(1 / 4)) 0).2‖ ≤ 1 / 2 := by
    rw [norm_pt_zero_snd]
    refine max_le ?_ (by rw [abs_le]; constructor <;> norm_num)
    rw [abs_le]; constructor <;> linarith
  refine good_of_param_two_pi hn rfl ?_
  unfold θ₁r θ₀r
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

/-- A fibre point `w` with `‖w‖ = 1/2` is at distance at least `1/4` from `c₁`, so the shear is `ρmax` there. -/
theorem shearρ_of_norm_half {w : ℂ} (hw : ‖w‖ = 1 / 2) : shearρ (0, w) = ρmax := by
  show ρmax * cutY 0 * rcut (1 / 16) (3 / 16) ‖w - c₁‖ * twistB ‖w‖ = ρmax
  have h1 : 3 / 16 ≤ |‖w - c₁‖| := by
    rw [abs_of_nonneg (norm_nonneg _)]
    have := norm_sub_norm_le w c₁
    rw [hw, norm_c₁] at this
    linarith
  rw [cutY_zero, rcut_of_le_abs (by norm_num) h1, hw, twistB_of_le (by norm_num) (by norm_num)]
  ring

/-- Hook 2's legs: possibly rotated (norm preserved), then sheared by exactly `ρmax`. -/
theorem hook2Leg_good {t : ℝ} (ht1 : θ₂r ≤ t) (ht2 : t ≤ bPar) {ε : ℝ} (hε : |ε| = 1 / 2) :
    Good (unclaspShear (unclaspTwist (pt t 0 ε 0))) := by
  set p := pt t 0 ε 0 with hp
  have hfst : (unclaspTwist p).1 = (t : Real.Angle) := rfl
  have hy₁ : (unclaspTwist p).2.1 = 0 := rfl
  have hnorm : ‖(unclaspTwist p).2.2‖ = 1 / 2 := by
    show ‖Complex.exp ((twistAngle twistA twistB p : ℂ) * Complex.I) * p.2.2‖ = 1 / 2
    rw [norm_rotate]
    show ‖(ε : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ = 1 / 2
    simp [Complex.norm_real, hε]
  have hsnd : (unclaspTwist p).2 = (0, (unclaspTwist p).2.2) := by
    rw [← hy₁]
  have hρ : shearρ (unclaspTwist p).2 = ρmax := by
    rw [hsnd]; exact shearρ_of_norm_half hnorm
  rw [unclaspShear_apply, hρ, hfst, ← Real.Angle.coe_add]
  refine good_of_param ?_ rfl ?_
  · rw [hsnd, Prod.norm_def, hnorm]; norm_num
  · unfold θ₂r bPar ρmax θ₀r at *
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem hook2LegU_good {p : Ambient} (hp : p ∈ hook2LegU) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  exact hook2Leg_good ht1 ht2 (by norm_num)

theorem hook2LegD_good {p : Ambient} (hp : p ∈ hook2LegD) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  exact hook2Leg_good ht1 ht2 (by rw [abs_neg, abs_of_pos (by norm_num)])

/-- The crossbar of hook 2 is rotated by exactly `π/2` (onto the `y₃`-axis, at distance `≥ 1/4` from `c₁`) and
then sheared by `ρmax`: it lands at `θ₂ + ρmax`, the far end of the missed arc. -/
theorem hook2Bar_good {p : Ambient} (hp : p ∈ hook2Bar) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
  set p := pt θ₂r 0 s 0 with hp
  have hs : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith, hs2⟩
  have hw : p.2.2 = (s : ℂ) := by simp [hp, pt]
  have hangle : twistAngle twistA twistB p = π / 2 := by
    rw [twistAngle_eq]
    show π / 2 * cutΘ (θ₂r : Real.Angle) * cutY 0 * twistB ‖p.2.2‖ = π / 2
    rw [hw, Complex.norm_real, Real.norm_eq_abs, cutΘ_θ₂, cutY_zero,
      twistB_of_le (abs_nonneg s) (hs.trans (by norm_num))]
    ring
  have hfst : (unclaspTwist p).1 = (θ₂r : Real.Angle) := rfl
  have hy₁ : (unclaspTwist p).2.1 = 0 := rfl
  have hw' : (unclaspTwist p).2.2 = Complex.exp ((π / 2 : ℝ) * Complex.I) * (s : ℂ) := by
    show Complex.exp ((twistAngle twistA twistB p : ℂ) * Complex.I) * p.2.2 = _
    rw [hangle, hw]
  have hnorm : ‖(unclaspTwist p).2.2‖ = |s| := by
    rw [hw', norm_rotate, Complex.norm_real, Real.norm_eq_abs]
  -- the rotated crossbar lies on the `y₃`-axis: its real part is `0`, so its distance to `c₁` is at least `1/4`
  have hre : ((unclaspTwist p).2.2 - c₁).re = 1 / 4 := by
    rw [hw', c₁, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Real.cos_pi_div_two]
    ring
  have hdist : 3 / 16 ≤ |‖(unclaspTwist p).2.2 - c₁‖| := by
    rw [abs_of_nonneg (norm_nonneg _)]
    have := Complex.abs_re_le_norm ((unclaspTwist p).2.2 - c₁)
    rw [hre, abs_of_pos (by norm_num)] at this
    linarith
  have hsnd : (unclaspTwist p).2 = (0, (unclaspTwist p).2.2) := by rw [← hy₁]
  have hρ : shearρ (unclaspTwist p).2 = ρmax := by
    rw [hsnd]
    show ρmax * cutY 0 * rcut (1 / 16) (3 / 16) ‖(unclaspTwist p).2.2 - c₁‖ *
      twistB ‖(unclaspTwist p).2.2‖ = ρmax
    rw [cutY_zero, rcut_of_le_abs (by norm_num) hdist, hnorm, twistB_of_le (abs_nonneg s) (hs.trans (by norm_num))]
    ring
  rw [unclaspShear_apply, hρ, hfst, ← Real.Angle.coe_add]
  refine good_of_param ?_ rfl ?_
  · rw [hsnd, Prod.norm_def, hnorm]; exact max_le (by norm_num) hs
  · unfold θ₂r ρmax θ₀r
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]

/-- The inner parts of the connectors: no rotation (`θ = π/4` is far from `θ₂`), shear between `0` and `ρmax`. -/
theorem conn2_good {s ε : ℝ} (hs : |s| ≤ 1 / 2) (hε : |ε| = 1 / 2) (hεc : 3 / 16 ≤ ‖(ε : ℂ) - c₁‖) :
    Good (unclaspShear (unclaspTwist (pt bPar s ε 0))) := by
  set p := pt bPar s ε 0 with hp
  rw [unclaspTwist_apply_of_cutΘ cutΘ_b, unclaspShear_apply]
  have hw : p.2.2 = (ε : ℂ) := by simp [hp, pt]
  have hρ : shearρ p.2 = ρmax * cutY s := by
    show ρmax * cutY s * rcut (1 / 16) (3 / 16) ‖p.2.2 - c₁‖ * twistB ‖p.2.2‖ = ρmax * cutY s
    rw [hw, rcut_of_le_abs (by norm_num) (by rw [abs_of_nonneg (norm_nonneg _)]; exact hεc), Complex.norm_real,
      Real.norm_eq_abs, hε, twistB_of_le (by norm_num) (by norm_num)]
    ring
  rw [hρ]
  have hc0 := cut_nonneg (1 / 8) (1 / 4) s
  have hc1 := cut_le_one (1 / 8) (1 / 4) s
  have hρpos : 0 < ρmax := by unfold ρmax; positivity
  refine good_of_param (t := bPar + ρmax * cutY s) ?_ ?_ ?_
  · rw [hp, norm_pt_zero_snd, hε]; exact max_le hs le_rfl
  · show (bPar : Real.Angle) + ((ρmax * cutY s : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_add]
  · unfold bPar θ₀r
    have : 0 ≤ ρmax * cutY s := mul_nonneg hρpos.le hc0
    have : ρmax * cutY s ≤ ρmax := mul_le_of_le_one_right hρpos.le hc1
    unfold ρmax at *
    rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem connP2_good {p : Ambient} (hp : p ∈ connP2) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
  refine conn2_good (abs_le.2 ⟨by linarith, hs2⟩) (by norm_num) ?_
  rw [c₁, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem connQ2_good {p : Ambient} (hp : p ∈ connQ2) : Good (unclaspShear (unclaspTwist p)) := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
  refine conn2_good (abs_le.2 ⟨hs1, by linarith⟩) (by rw [abs_neg, abs_of_pos (by norm_num)]) ?_
  rw [c₁, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- **The moved loop misses the arc.** Every point of the lifted and twisted loop is good. -/
theorem whiteheadLoop_good {p : Ambient} (hp : p ∈ whiteheadLoop) : Good (unclaspShear (unclaspTwist p)) := by
  simp only [whiteheadLoop, mem_union] at hp
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  exacts [strandP_good h, strandQ_good h, hook1LegP_good h, hook1LegQ_good h, hook1Bar_good h,
    hook2LegU_good h, hook2LegD_good h, hook2Bar_good h, connP1_good h, connP2_good h, connQ1_good h,
    connQ2_good h]

/-! ### The main theorems -/

/-- The loop is carried into the half-box of norm `≤ 1/4` by the move with enough box shrinks. -/
theorem exists_unclaspMove_le_quarter :
    ∃ k : ℕ, ∀ p ∈ whiteheadLoop, boxNorm θ₀ R₁ R₂ (unclaspMove k p) ≤ 1 / 4 := by
  obtain ⟨k, hk⟩ := exists_boxShrinkIter_le_half θ₀ R₁_pos R₁_lt_pi R₂_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (126 / 127 : ℝ) < 1)
  refine ⟨k + 1, fun p hp => ?_⟩
  rw [unclaspMove_apply, unclaspShrink, boxShrinkIter_succ_apply, boxNorm_boxShrink]
  have h := hk _ (boxNorm_le_of_good (whiteheadLoop_good hp))
  rw [profile_of_le_half h]
  linarith

/-- The move is the identity outside `solidTorus (7/8)`. -/
theorem unclaspMove_apply_of_notMem (k : ℕ) {p : Ambient} (hp : p ∉ solidTorus (7 / 8)) : unclaspMove k p = p := by
  have hn : 7 / 8 < ‖p.2‖ := lt_of_not_ge hp
  have hcases : cutY p.2.1 = 0 ∨ twistB ‖p.2.2‖ = 0 := by
    rw [Prod.norm_def, Real.norm_eq_abs] at hn
    rcases max_cases |p.2.1| ‖p.2.2‖ with ⟨h, _⟩ | ⟨h, _⟩
    · left; rw [h] at hn; exact cut_of_le_abs (by norm_num) (by linarith)
    · right; rw [h] at hn; exact twistB_of_ge hn.le
  have htwist : unclaspTwist p = p := by
    refine fibreTwist_apply_of_eq_zero _ _ _ _ ?_
    rw [twistAngle_eq]
    rcases hcases with h | h <;> rw [h] <;> ring
  have hshear : unclaspShear p = p := by
    refine circleShear_apply_of_eq_zero _ _ ?_
    show ρmax * cutY p.2.1 * rcut (1 / 16) (3 / 16) ‖p.2.2 - c₁‖ * twistB ‖p.2.2‖ = 0
    rcases hcases with h | h <;> rw [h] <;> ring
  rw [unclaspMove_apply, htwist, hshear]
  exact boxShrinkIter_apply_of_notMem_box θ₀ R₁_pos R₁_lt_pi R₂_pos _ _ k fun h => by
    unfold R₂ at h; linarith [h.2]

/-- The move preserves every solid torus. -/
theorem unclaspMove_mem_solidTorus (k : ℕ) {r : ℝ} {p : Ambient} (hp : p ∈ solidTorus r) :
    unclaspMove k p ∈ solidTorus r := by
  rw [unclaspMove_apply]
  refine boxShrinkIter_mem_solidTorus θ₀ R₁_pos R₁_lt_pi R₂_pos _ _ k ?_
  rw [unclaspShear, circleShear_mem_solidTorus_iff, unclaspTwist, fibreTwist_mem_solidTorus_iff]
  exact hp

/-- The closed `r`-tube around the loop. -/
def whiteheadTube (r : ℝ) : Set Ambient := ⋃ x ∈ whiteheadLoop, closedBall x r

theorem whiteheadLoop_subset_tube {r : ℝ} (hr : 0 ≤ r) : whiteheadLoop ⊆ whiteheadTube r := fun x hx =>
  mem_iUnion₂.2 ⟨x, hx, mem_closedBall_self hr⟩

theorem whiteheadTube_subset_solidTorus {r : ℝ} (hr : r ≤ 1 / 2) : whiteheadTube r ⊆ solidTorus 1 := by
  intro p hp
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
  have hx2 : ‖x.2‖ ≤ 1 / 2 := whiteheadLoop_subset hx
  have hd : dist p.2 x.2 ≤ r := by
    have h := hpx
    rw [mem_closedBall, Prod.dist_eq] at h
    exact (le_max_right _ _).trans h
  show ‖p.2‖ ≤ 1
  calc ‖p.2‖ ≤ ‖x.2‖ + ‖p.2 - x.2‖ := norm_le_norm_add_norm_sub' _ _
    _ = ‖x.2‖ + dist p.2 x.2 := by rw [dist_eq_norm]
    _ ≤ 1 / 2 + r := add_le_add hx2 hd
    _ ≤ 1 := by linarith

/-- **Addendum B on the standard model.** For some `k` and `r₀ > 0`, the closed `r₀`-tube around the standard
clasped loop lies in `solidTorus 1`, and the unclasping move with `k` box shrinks — a homeomorphism of the model,
the identity outside `solidTorus (7/8)`, preserving every solid torus — carries the tube into the inner half-box
`{boxNorm θ₀ R₁ R₂ ≤ 1/2}` of the box `{‖θ - θ₀‖ < R₁, ‖y‖ < R₂} ⊆ solidTorus 1`. -/
theorem exists_unclasp_tube :
    ∃ (k : ℕ) (r₀ : ℝ), 0 < r₀ ∧ whiteheadTube r₀ ⊆ solidTorus 1 ∧
      ∀ p ∈ whiteheadTube r₀, boxNorm θ₀ R₁ R₂ (unclaspMove k p) ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_unclaspMove_le_quarter
  have hopen : IsOpen ((unclaspMove k) ⁻¹' {q : Ambient | boxNorm θ₀ R₁ R₂ q < 1 / 2}) :=
    (isOpen_lt (continuous_boxNorm θ₀ R₁ R₂) continuous_const).preimage (unclaspMove k).continuous
  have hsub : whiteheadLoop ⊆ (unclaspMove k) ⁻¹' {q : Ambient | boxNorm θ₀ R₁ R₂ q < 1 / 2} := fun p hp => by
    show boxNorm θ₀ R₁ R₂ (unclaspMove k p) < 1 / 2
    linarith [hk p hp]
  obtain ⟨δ, hδ, hδsub⟩ := isCompact_whiteheadLoop.exists_cthickening_subset_open hopen hsub
  refine ⟨k, min δ (1 / 2), lt_min hδ (by norm_num), whiteheadTube_subset_solidTorus (min_le_right _ _),
    fun p hp => ?_⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
  have hmem : p ∈ cthickening δ whiteheadLoop :=
    closedBall_subset_cthickening hx δ (closedBall_subset_closedBall (min_le_left _ _) hpx)
  exact (hδsub hmem).le

end Poincare4D.BingShrinking.Whitehead

end
