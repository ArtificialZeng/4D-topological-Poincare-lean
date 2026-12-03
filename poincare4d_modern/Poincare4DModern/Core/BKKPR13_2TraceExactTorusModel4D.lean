import Poincare4DModern.Core.BKKPR13_2ModelPuncturedTorusRealization4D
import Poincare4DModern.Decomposition.ParallelBingWhitehead

/-!
# Exact trace assembly for the parallel punctured base

The assembly uses a marked genus-one carving as input. The seam correction
takes place in the punctured-torus source and fixes the two basis maps.
Radial rescaling of the final handle then carries every vertical trace
to its parallel-copy coordinates.

## Normal framings of the polynomial cores

For the disjoint polynomial cores in `BKKPR13_2ModelPuncturedTorusBing4D`,
write `a = torusAntiE0`, let `J` be quarter rotation, and set
`s = ‖u‖²`. In the two Euclidean factors the A-core is
`((9/4 - s)u, (7/4 - 3s/4)a)`. The two independent normal fields
`(0, Ja)` and `((3/2)u, (9/4 - 3s)a)` are orthogonal to its
differential. The second field is nonzero at zero by its second
component and away from zero by its first component. At the boundary the
first prescribed derivative is `(0, Ja/8)`. For the second prescribed
derivative `(0, a/32)`, add twice the radial differential to the
second normal field and multiply by `-1/120`. This gives the prescribed
derivative on the boundary and the same normal class as the scaled field.

The B-core is the graph `((1/2 + s/4)a, u)`. The quotient normal frame
is given by the classes of `(Ja, 0)` and `(a, 0)`. At the boundary
the first prescribed derivative is `(3Ja/32, 0)`. The second is
`(0, -u/32)`, congruent to `(a/64, 0)` modulo the differential.
Thus both prescribed normal frames extend at the level of normal bundles,
giving relative Euler number zero. The marked complement still requires
a global homeomorphism and a comparison to the parametrized Bing traces.
-/


set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.Decomposition
open scoped Manifold ContDiff

private def quadRadius (r : ℝ) : ℝ := min (4 * r) (4 / 7 * r + 3 / 7)

private theorem quadRadius_strictMono : StrictMono quadRadius := by
  intro a b hab
  apply lt_min
  · exact (min_le_left _ _).trans_lt (by linarith)
  · exact (min_le_right _ _).trans_lt (by linarith)

private theorem quadRadius_zero : quadRadius 0 = 0 := by norm_num [quadRadius]

private theorem quadRadius_one : quadRadius 1 = 1 := by norm_num [quadRadius]

private def quadScale (r : ℝ) : ℝ :=
  min 4 (4 / 7 + (3 / 7 : ℝ) / max r (1 / 8))

private theorem quadScale_pos (r : ℝ) : 0 < quadScale r := by
  have h : (0 : ℝ) < max r (1 / 8) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold quadScale
  apply lt_min <;> positivity

private theorem quadScale_small {r : ℝ} (hr : r ≤ 1 / 8) : quadScale r = 4 := by
  unfold quadScale
  rw [max_eq_right hr]
  norm_num

private theorem quadScale_mul (r : ℝ) : quadScale r * r = quadRadius r := by
  by_cases h : r ≤ 1 / 8
  · rw [quadScale_small h, quadRadius, min_eq_left (by linarith)]
  · have hp : 0 < r := (by norm_num : (0 : ℝ) < 1 / 8).trans (lt_of_not_ge h)
    have hs : 4 / 7 + (3 / 7 : ℝ) / r ≤ 4 := by
      have hdiv : (3 / 7 : ℝ) / r ≤ 4 - 4 / 7 :=
        (div_le_iff₀ hp).mpr (by have := lt_of_not_ge h; linarith)
      linarith
    rw [quadScale, max_eq_left (le_of_not_ge h), min_eq_right hs, quadRadius,
      min_eq_right (by have := lt_of_not_ge h; linarith)]
    field_simp

private theorem continuous_quadScale : Continuous quadScale := by
  have h : ∀ r : ℝ, max r (1 / 8) ≠ 0 := fun r =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_max_right r _)).ne'
  exact continuous_const.min (continuous_const.add
    (continuous_const.div (continuous_id.max continuous_const) h))

private def quadRescaleFun (z : ClosedUnitBall 2) : ClosedUnitBall 2 :=
  ⟨quadScale ‖(z : Euc 2)‖ • (z : Euc 2), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (quadScale_pos _), quadScale_mul]
    exact ((quadRadius_strictMono.monotone) (mem_closedBall_zero_iff.mp z.2)).trans_eq quadRadius_one)⟩

private theorem norm_quadRescaleFun (z : ClosedUnitBall 2) :
    ‖(quadRescaleFun z : Euc 2)‖ = quadRadius ‖(z : Euc 2)‖ := by
  change ‖quadScale ‖(z : Euc 2)‖ • (z : Euc 2)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (quadScale_pos _), quadScale_mul]

/-- Radial homeomorphism with slope four up to radius `1/8`, then affine to radius one. -/
def radialQuadRescale : ClosedUnitBall 2 ≃ₜ ClosedUnitBall 2 := by
  have hc : Continuous quadRescaleFun :=
    (((continuous_quadScale.comp continuous_subtype_val.norm).smul continuous_subtype_val)).subtype_mk _
  apply hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective quadRescaleFun ⟨?_, ?_⟩)
  · intro x y he
    have hr : ‖(x : Euc 2)‖ = ‖(y : Euc 2)‖ :=
      quadRadius_strictMono.injective (by
        have he' := congrArg (fun z : ClosedUnitBall 2 => ‖(z : Euc 2)‖) he
        simpa only [norm_quadRescaleFun] using he')
    apply Subtype.ext
    apply smul_right_injective (Euc 2) (quadScale_pos ‖(x : Euc 2)‖).ne'
    have he' := congrArg (Subtype.val : ClosedUnitBall 2 → Euc 2) he
    change quadScale ‖(x : Euc 2)‖ • (x : Euc 2) = quadScale ‖(y : Euc 2)‖ • (y : Euc 2) at he'
    rwa [← hr] at he'
  · intro y
    have hρ : Continuous quadRadius := by unfold quadRadius; fun_prop
    have hy : ‖(y : Euc 2)‖ ∈ Icc (quadRadius 0) (quadRadius 1) := by
      rw [quadRadius_zero, quadRadius_one]
      exact ⟨norm_nonneg _, mem_closedBall_zero_iff.mp y.2⟩
    obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one hρ.continuousOn hy
    have hnorm : ‖(quadScale r)⁻¹ • (y : Euc 2)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (quadScale_pos r)), ← he,
        ← quadScale_mul r, ← mul_assoc, inv_mul_cancel₀ (quadScale_pos r).ne', one_mul]
    refine ⟨⟨_, mem_closedBall_zero_iff.mpr (hnorm.trans_le hr.2)⟩, Subtype.ext ?_⟩
    change quadScale ‖(quadScale r)⁻¹ • (y : Euc 2)‖ • ((quadScale r)⁻¹ • (y : Euc 2)) = _
    rw [hnorm, smul_smul, mul_inv_cancel₀ (quadScale_pos r).ne', one_smul]

theorem radialQuadRescale_norm (z : ClosedUnitBall 2) :
    ‖(radialQuadRescale z : Euc 2)‖ =
      min (4 * ‖(z : Euc 2)‖) (4 / 7 * ‖(z : Euc 2)‖ + 3 / 7) :=
  norm_quadRescaleFun z

theorem radialQuadRescale_apply_small (z : ClosedUnitBall 2) (hz : ‖(z : Euc 2)‖ ≤ 1 / 8) :
    (radialQuadRescale z : Euc 2) = (4 : ℝ) • (z : Euc 2) := by
  change quadScale ‖(z : Euc 2)‖ • (z : Euc 2) = _
  rw [quadScale_small hz]

private theorem radialQuadRescale_norm_eq_one (z : ClosedUnitBall 2) :
    ‖(radialQuadRescale z : Euc 2)‖ = 1 ↔ ‖(z : Euc 2)‖ = 1 := by
  change ‖(quadRescaleFun z : Euc 2)‖ = 1 ↔ _
  rw [norm_quadRescaleFun z]
  conv_lhs => rw [← quadRadius_one]
  exact quadRadius_strictMono.injective.eq_iff

private theorem radialQuadRescale_fix_sphere (z : ClosedUnitBall 2) (hz : ‖(z : Euc 2)‖ = 1) :
    radialQuadRescale z = z := by
  apply Subtype.ext
  change quadScale ‖(z : Euc 2)‖ • (z : Euc 2) = _
  rw [hz, show quadScale 1 = 1 by norm_num [quadScale], one_smul]

private theorem punctureBall_norm_le_eighth (g : ℕ) (hg : 1 ≤ g) (j : Fin g)
    (z : ClosedUnitBall 2) :
    ‖punctureCenter g j + punctureRadius g • (z : Euc 2)‖ ≤ 1 / 8 := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hj : (j.1 : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hc : ‖punctureCenter g j‖ ≤ 1 / 8 - 1 / (8 * (g : ℝ)) := by
    have he : punctureCenter g j = Decomposition.mkEuc2 (-(1 / 8) + (2 * (j.1 : ℝ) + 1) / (8 * (g : ℝ))) 0 := rfl
    rw [he]
    have hn : ∀ x : ℝ, ‖Decomposition.mkEuc2 x 0‖ = |x| := by
      intro x
      have hh := norm_sq_mkEuc2 x 0
      apply (pow_left_inj₀ (norm_nonneg _) (abs_nonneg x) (by decide : 2 ≠ 0)).mp
      simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, sq_abs] using hh
    rw [hn, abs_le]
    constructor <;> field_simp <;> linarith
  have hrad : (1 / (16 * (g : ℝ))) ≤ 1 / (8 * (g : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
  have hz := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2)
    (punctureRadius_pos hg).le
  unfold punctureRadius at hz ⊢
  linarith only [hc, hz, hrad]

/-- The closed puncture tubes become the parallel copies, including their parametrizations. -/
theorem radialQuadRescale_puncture (g : ℕ) (hg : 1 ≤ g) (j : Fin g) :
    (radialQuadRescale.prodCongr (.refl _)) ∘ (punctureSolidTorusEmb g hg j).toFun =
      (parallelCopy g (by omega) j).toFun := by
  funext u
  apply Prod.ext
  · apply Subtype.ext
    change (radialQuadRescale ((punctureSolidTorusEmb g hg j).toFun u).1 : Euc 2) = _
    have hs : ‖(((punctureSolidTorusEmb g hg j).toFun u).1 : Euc 2)‖ ≤ 1 / 8 :=
      punctureBall_norm_le_eighth g hg j u.1
    rw [radialQuadRescale_apply_small ((punctureSolidTorusEmb g hg j).toFun u).1 hs]
    change (4 : ℝ) • (punctureCenter g j + punctureRadius g • (u.1 : Euc 2)) =
      Decomposition.mkEuc2 ((2 * (j.1 : ℝ) + 1) / (2 * (g : ℝ)) - 1 / 2 +
        (1 / (4 * (g : ℝ))) * (u.1 : Euc 2) 0)
        ((1 / (4 * (g : ℝ))) * (u.1 : Euc 2) 1)
    have hg0 : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr (show 0 < g by omega)).ne'
    ext i
    fin_cases i <;> simp [punctureCenter, punctureRadius, Decomposition.mkEuc2, PiLp.smul_apply, PiLp.add_apply] <;>
      field_simp [hg0] <;> ring
  · rfl

/-- A positive circle reparametrization, expressed by a degree-one increasing lift. -/
def IsOrientationPreserving (α : BoundaryS1 ≃ₜ BoundaryS1) : Prop :=
  ∃ f : CircleLift, f.toCircleHomeo = α

private def seamDist (q : BoundaryS1 × BoundaryS1) : ℝ :=
  ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2

private theorem continuous_seamDist : Continuous seamDist := by
  unfold seamDist
  exact (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)

private theorem chordInv_near (θ : BoundaryS1) (h : ‖θ.1 - torusBaseE0‖ ^ 2 ≤ 1 / 4) :
    -1 < θ.1 0 ∧ chordInv θ.1 ^ 2 = ‖θ.1 - torusBaseE0‖ ^ 2 := by
  have hu : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  have hd : ‖θ.1 - torusBaseE0‖ ^ 2 = 2 * (1 - θ.1 0) := by
    rw [norm_sq_euc2]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    nlinarith only [hu]
  have hθ : -1 < θ.1 0 := by linarith only [hd, h]
  refine ⟨hθ, ?_⟩
  rw [chordInv, div_pow, Real.sq_sqrt (by linarith only [hθ] : 0 ≤ (1 + θ.1 0) / 2), hd]
  apply (div_eq_iff (by linarith only [hθ] : (1 + θ.1 0) / 2 ≠ 0)).2
  nlinarith only [hu]

private abbrev SeamRadii := Icc (1 / 4 : ℝ) (1 / 2)

private def seamPatch : Set torusPunctured2D := {q | seamDist q.1 ≤ 1 / 4}

private theorem norm_phaseCoord (θ : BoundaryS1) (i : Fin 2) : |θ.1 i| ≤ 1 := by
  simpa only [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp θ.2] using
    PiLp.norm_apply_le θ.1 i

private def collarChord (r : SeamRadii) (θ : BoundaryS1) (i : Fin 2) : BoundaryS1 :=
  ⟨chordS1 (r.1 * θ.1 i), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
    rw [abs_mul, abs_of_nonneg (by linarith only [r.2.1] : 0 ≤ r.1)]
    have := mul_le_mul_of_nonneg_left (norm_phaseCoord θ i) (by linarith only [r.2.1])
    linarith only [this, r.2.2]))⟩

private theorem collarChord_abs (r : SeamRadii) (θ : BoundaryS1) (i : Fin 2) :
    |r.1 * θ.1 i| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_nonneg (by linarith only [r.2.1] : 0 ≤ r.1)]
  exact (mul_le_of_le_one_right (by linarith only [r.2.1]) (norm_phaseCoord θ i)).trans r.2.2

private theorem seamDist_collarChord (r : SeamRadii) (θ : BoundaryS1) :
    seamDist (collarChord r θ 0, collarChord r θ 1) = r.1 ^ 2 := by
  unfold seamDist
  change ‖chordS1 (r.1 * θ.1 0) - torusBaseE0‖ ^ 2 +
    ‖chordS1 (r.1 * θ.1 1) - torusBaseE0‖ ^ 2 = _
  rw [norm_sq_chordS1_sub_e0 ((collarChord_abs r θ 0).trans (by norm_num)),
    norm_sq_chordS1_sub_e0 ((collarChord_abs r θ 1).trans (by norm_num))]
  have hθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    rw [← norm_sq_euc2, mem_sphere_zero_iff_norm.mp θ.2, one_pow]
  rw [mul_pow, mul_pow, ← mul_add, hθ, mul_one]

private def collarChartFun (p : SeamRadii × BoundaryS1) : seamPatch :=
  ⟨⟨(collarChord p.1 p.2 0, collarChord p.1 p.2 1), by
    change (1 / 16 : ℝ) ≤ seamDist _
    rw [seamDist_collarChord]
    nlinarith only [p.1.2.1, sq_nonneg (p.1.1 - 1 / 4)]⟩, by
    change seamDist _ ≤ 1 / 4
    rw [seamDist_collarChord]
    nlinarith only [p.1.2.1, p.1.2.2, mul_nonneg
      (show 0 ≤ (1 / 2 : ℝ) - p.1.1 by linarith only [p.1.2.2])
      (show 0 ≤ (1 / 2 : ℝ) + p.1.1 by linarith only [p.1.2.1])]⟩

private def collarChart : (SeamRadii × BoundaryS1) ≃ₜ seamPatch := by
  letI : CompactSpace SeamRadii := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hcont : Continuous collarChartFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hc : Continuous chordS1 := by
      unfold chordS1
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      fin_cases i <;> fun_prop
    have hi (i : Fin 2) : Continuous (fun p : SeamRadii × BoundaryS1 => collarChord p.1 p.2 i) :=
      (hc.comp ((continuous_subtype_val.comp continuous_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).subtype_mk _
    exact (hi 0).prodMk (hi 1)
  apply hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective collarChartFun ⟨?_, ?_⟩)
  · intro x y h
    have he : (collarChartFun x).1.1 = (collarChartFun y).1.1 :=
      congrArg (fun q : seamPatch => q.1.1) h
    have hr := congrArg seamDist he
    change seamDist (collarChord x.1 x.2 0, collarChord x.1 x.2 1) =
      seamDist (collarChord y.1 y.2 0, collarChord y.1 y.2 1) at hr
    rw [seamDist_collarChord, seamDist_collarChord] at hr
    have hr' : x.1.1 = y.1.1 :=
      (pow_left_inj₀ (by linarith only [x.1.2.1]) (by linarith only [y.1.2.1])
        (by decide : 2 ≠ 0)).mp hr
    refine Prod.ext (Subtype.ext hr') (Subtype.ext ?_)
    have aux (i : Fin 2) (hi : chordS1 (x.1.1 * x.2.1 i) = chordS1 (y.1.1 * y.2.1 i)) :
        x.2.1 i = y.2.1 i := by
      have hv := congrArg chordInv hi
      rw [chordInv_chordS1 ((collarChord_abs x.1 x.2 i).trans_lt (by norm_num)),
        chordInv_chordS1 ((collarChord_abs y.1 y.2 i).trans_lt (by norm_num)), ← hr'] at hv
      exact mul_left_cancel₀ (by linarith only [x.1.2.1]) hv
    ext i
    fin_cases i
    · exact aux 0 (congrArg (fun q : BoundaryS1 × BoundaryS1 => q.1.1) he)
    · exact aux 1 (congrArg (fun q : BoundaryS1 × BoundaryS1 => q.2.1) he)
  · intro q
    have hlow : (1 / 16 : ℝ) ≤ seamDist q.1.1 := q.1.2
    have hhigh : seamDist q.1.1 ≤ 1 / 4 := q.2
    let r := Real.sqrt (seamDist q.1.1)
    have hr : r ^ 2 = seamDist q.1.1 := Real.sq_sqrt (by linarith only [hlow])
    have hrlo : 1 / 4 ≤ r :=
      (Real.le_sqrt (by norm_num) (by linarith only [hlow])).2 (by linarith only [hlow])
    have hrhi : r ≤ 1 / 2 := Real.sqrt_le_left (by norm_num) |>.2 (by linarith only [hhigh])
    have hrne : r ≠ 0 := by linarith only [hrlo]
    obtain ⟨hθ, hθsq⟩ := chordInv_near q.1.1.1
      (by unfold seamDist at hhigh; nlinarith only [hhigh, sq_nonneg ‖q.1.1.2.1 - torusBaseE0‖])
    obtain ⟨hφ, hφsq⟩ := chordInv_near q.1.1.2
      (by unfold seamDist at hhigh; nlinarith only [hhigh, sq_nonneg ‖q.1.1.1.1 - torusBaseE0‖])
    let z := Decomposition.mkEuc2 (chordInv q.1.1.1.1 / r) (chordInv q.1.1.2.1 / r)
    have hz : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        dsimp only [z]
        rw [norm_sq_mkEuc2, div_pow, div_pow, hθsq, hφsq, ← add_div, hr]
        change seamDist q.1.1 / seamDist q.1.1 = 1
        exact div_self (by linarith only [hlow])
      nlinarith only [hsq, norm_nonneg z]
    refine ⟨(⟨r, hrlo, hrhi⟩, ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · change chordS1 (r * (chordInv q.1.1.1.1 / r)) = _
      rw [mul_div_cancel₀ _ hrne]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.1.1.2) hθ
    · change chordS1 (r * (chordInv q.1.1.2.1 / r)) = _
      rw [mul_div_cancel₀ _ hrne]
      exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.1.2.2) hφ

private theorem collarChart_dist (p : SeamRadii × BoundaryS1) :
    seamDist (collarChart p).1.1 = p.1.1 ^ 2 :=
  seamDist_collarChord p.1 p.2

private def collarTime (r : SeamRadii) : Icc (0 : ℝ) 1 :=
  ⟨2 - 4 * r.1, by constructor <;> linarith only [r.2.1, r.2.2]⟩

private theorem interp_circle_one (f : CircleLift) :
    (f.interp (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)).toCircleHomeo = f.toCircleHomeo := by
  ext θ
  obtain ⟨t, rfl⟩ := circleOfPhase_surjective θ
  simp [CircleLift.interp]

private theorem interp_circle_zero (f : CircleLift) :
    (f.interp (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)).toCircleHomeo = .refl _ := by
  ext θ
  obtain ⟨t, rfl⟩ := circleOfPhase_surjective θ
  simp [CircleLift.interp]

private def seamPatchMap (f : CircleLift) (q : seamPatch) : seamPatch :=
  let p := collarChart.symm q
  collarChart (p.1, (f.interp (collarTime p.1)).toCircleHomeo p.2)

private theorem seamPatchMap_dist (f : CircleLift) (q : seamPatch) :
    seamDist (seamPatchMap f q).1.1 = seamDist q.1.1 := by
  unfold seamPatchMap
  rw [collarChart_dist, ← collarChart_dist (collarChart.symm q), collarChart.apply_symm_apply]

private theorem seamPatchMap_wall (f : CircleLift) (q : seamPatch) (hq : seamDist q.1.1 = 1 / 4) :
    seamPatchMap f q = q := by
  let p := collarChart.symm q
  have hp : collarChart p = q := collarChart.apply_symm_apply q
  have hs : p.1.1 ^ 2 = 1 / 4 := by rw [← collarChart_dist, hp, hq]
  have ht : collarTime p.1 = ⟨0, le_rfl, zero_le_one⟩ := by
    apply Subtype.ext
    change 2 - 4 * p.1.1 = 0
    nlinarith only [hs, p.1.2.1]
  change collarChart (p.1, (f.interp (collarTime p.1)).toCircleHomeo p.2) = _
  rw [ht, interp_circle_zero, Homeomorph.refl_apply]
  exact hp

private def surfaceSeamFun (f : CircleLift) (q : torusPunctured2D) : torusPunctured2D := by
  classical
  exact if h : q ∈ seamPatch then (seamPatchMap f ⟨q, h⟩).1 else q

private theorem surfaceSeamFun_dist (f : CircleLift) (q : torusPunctured2D) :
    seamDist (surfaceSeamFun f q).1 = seamDist q.1 := by
  unfold surfaceSeamFun
  split
  · exact seamPatchMap_dist f _
  · rfl

private def surfaceSeamHomeo (f : CircleLift) : torusPunctured2D ≃ₜ torusPunctured2D := by
  classical
  let far : Set torusPunctured2D := {q | 1 / 4 ≤ seamDist q.1}
  have hdist : Continuous (fun q : torusPunctured2D => seamDist q.1) :=
    continuous_seamDist.comp continuous_subtype_val
  have hnear : IsClosed seamPatch := isClosed_le hdist continuous_const
  have hfar : IsClosed far := isClosed_le continuous_const hdist
  letI : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  letI : CompactSpace torusPunctured2D := isCompact_iff_compactSpace.mp
    (show IsClosed torusPunctured2D from isClosed_le continuous_const continuous_seamDist).isCompact
  have hfarFix (q : torusPunctured2D) (hq : q ∈ far) : surfaceSeamFun f q = q := by
    unfold surfaceSeamFun
    split
    · rename_i h
      exact congrArg Subtype.val (seamPatchMap_wall f ⟨q, h⟩ (le_antisymm h hq))
    · rfl
  have hcont : Continuous (surfaceSeamFun f) := by
    have hcov : seamPatch ∪ far = univ := by
      apply eq_univ_of_forall
      intro q
      exact le_total (seamDist q.1) (1 / 4)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuous_id.continuousOn.congr hfarFix) hnear hfar
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (seamPatchMap f) :=
      collarChart.continuous.comp
        ((continuous_fst.prodMk (f.continuous_interp_toCircleHomeo.comp
          ((by unfold collarTime; fun_prop : Continuous collarTime).comp continuous_fst |>.prodMk
            continuous_snd))).comp collarChart.symm.continuous)
    apply (continuous_subtype_val.comp hm).congr
    intro q
    change (seamPatchMap f q).1 = surfaceSeamFun f q.1
    simp only [surfaceSeamFun, dite_eq_left q.2]
  apply hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (surfaceSeamFun f) ⟨?_, ?_⟩)
  · intro x y h
    have hd := congrArg (fun q : torusPunctured2D => seamDist q.1) h
    simp only [surfaceSeamFun_dist] at hd
    by_cases hx : x ∈ seamPatch
    · have hy : y ∈ seamPatch := by change seamDist y.1 ≤ _; rw [← hd]; exact hx
      have hxy : seamPatchMap f ⟨x, hx⟩ = seamPatchMap f ⟨y, hy⟩ := by
        apply Subtype.ext
        simpa only [surfaceSeamFun, dite_eq_left hx, dite_eq_left hy] using h
      have hh := collarChart.injective hxy
      have hr := congrArg Prod.fst hh
      have hθ := congrArg Prod.snd hh
      change (f.interp (collarTime (collarChart.symm ⟨x, hx⟩).1)).toCircleHomeo
        (collarChart.symm ⟨x, hx⟩).2 =
        (f.interp (collarTime (collarChart.symm ⟨y, hy⟩).1)).toCircleHomeo
          (collarChart.symm ⟨y, hy⟩).2 at hθ
      rw [← hr] at hθ
      exact congrArg Subtype.val (collarChart.symm.injective
        (Prod.ext hr ((f.interp _).toCircleHomeo.injective hθ)))
    · have hy : y ∉ seamPatch := by
        intro hy
        apply hx
        change seamDist x.1 ≤ 1 / 4
        rw [hd]
        exact hy
      simpa only [surfaceSeamFun, dite_eq_right hx, dite_eq_right hy] using h
  · intro q
    by_cases hq : q ∈ seamPatch
    · let p := collarChart.symm ⟨q, hq⟩
      let x := collarChart (p.1, ((f.interp (collarTime p.1)).toCircleHomeo).symm p.2)
      refine ⟨x.1, ?_⟩
      change (if h : x.1 ∈ seamPatch then (seamPatchMap f ⟨x.1, h⟩).1 else x.1) = q
      rw [dite_eq_left x.2]
      change (seamPatchMap f x).1 = q
      unfold seamPatchMap
      dsimp only [x]
      rw [collarChart.symm_apply_apply, Homeomorph.apply_symm_apply]
      change (collarChart p).1 = q
      exact congrArg Subtype.val (collarChart.apply_symm_apply ⟨q, hq⟩)
    · exact ⟨q, dite_eq_right hq⟩

/-- Product seam point with the original normal coordinate. -/
def torusSeamPoint (σ : torusPuncturedBdry) (v : ClosedD2) : modelPuncturedTorus4D :=
  modelPuncturedTorusProductHomeo (⟨σ.1, σ.2.ge⟩, v)

private theorem surfaceSeamHomeo_fix_far (f : CircleLift) (q : torusPunctured2D)
    (hq : 1 / 4 < seamDist q.1) : surfaceSeamHomeo f q = q :=
  show surfaceSeamFun f q = q from
    dite_eq_right (show q ∉ seamPatch from not_le.mpr hq)

private theorem collarChart_inner (θ : BoundaryS1) :
    (collarChart (⟨1 / 4, le_rfl, by norm_num⟩, θ)).1 =
      (⟨(modelPuncturedTorusSeamHomeo θ).1, (modelPuncturedTorusSeamHomeo θ).2.ge⟩ :
        torusPunctured2D) := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst (modelPuncturedTorusSeamHomeo_apply θ).symm
  · exact congrArg Prod.snd (modelPuncturedTorusSeamHomeo_apply θ).symm

private theorem surfaceSeamHomeo_apply_seam (f : CircleLift) (θ : BoundaryS1) :
    surfaceSeamHomeo f ⟨(modelPuncturedTorusSeamHomeo θ).1, (modelPuncturedTorusSeamHomeo θ).2.ge⟩ =
      ⟨(modelPuncturedTorusSeamHomeo (f.toCircleHomeo θ)).1,
        (modelPuncturedTorusSeamHomeo (f.toCircleHomeo θ)).2.ge⟩ := by
  let r : SeamRadii := ⟨1 / 4, le_rfl, by norm_num⟩
  let q := collarChart (r, θ)
  rw [← collarChart_inner θ, ← collarChart_inner (f.toCircleHomeo θ)]
  change surfaceSeamFun f q.1 = (collarChart (r, f.toCircleHomeo θ)).1
  unfold surfaceSeamFun
  rw [dite_eq_left q.2]
  change (seamPatchMap f q).1 = _
  unfold seamPatchMap
  dsimp only [q]
  rw [collarChart.symm_apply_apply]
  have ht : collarTime r = ⟨1, zero_le_one, le_rfl⟩ := by
    apply Subtype.ext
    norm_num [collarTime, r]
  rw [ht, interp_circle_one]

private theorem torus_far_of_antipodal (θ : BoundaryS1) (t : ℝ) (ht : |t| ≤ 1 / 8)
    (q : BoundaryS1) (hq : q.1 = rotAngle2D t torusAntiE0) :
    1 / 4 < seamDist (θ, q) ∧ 1 / 4 < seamDist (q, θ) := by
  have hcos : (1 / 2 : ℝ) ≤ Real.cos t := by
    have hsq : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    linarith only [Real.one_sub_sq_div_two_le_cos (x := t), hsq]
  have hq₀ : q.1 0 = -Real.cos t := by rw [hq]; simp [rotAngle2D, torusAntiE0]
  have hdist : 1 ≤ ‖q.1 - torusBaseE0‖ ^ 2 := by
    rw [norm_sq_euc2]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, hq₀]
    nlinarith only [hcos, sq_nonneg (Real.cos t - 1 / 2), sq_nonneg (q.1 1)]
  unfold seamDist
  dsimp only
  constructor <;> nlinarith only [hdist, sq_nonneg ‖θ.1 - torusBaseE0‖]

/-- Inverse seam reparametrization supported near the puncture in the source model.
The reference seam is the signed chord parametrization. -/
theorem exists_modelPuncturedTorus_seamCollarHomeo (α : BoundaryS1 ≃ₜ BoundaryS1)
    (hα : IsOrientationPreserving α) :
    ∃ Φ : modelPuncturedTorus4D ≃ₜ modelPuncturedTorus4D,
      (∀ p, (Φ ⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩).1 = torusBasisAMap p) ∧
      (∀ p, (Φ ⟨torusBasisBMap p, torusBasisBMap_mem_model p⟩).1 = torusBasisBMap p) ∧
      (∀ z, z.1 ∈ modelPuncturedTorus4DInt ↔ (Φ z).1 ∈ modelPuncturedTorus4DInt) ∧
      ∀ θ v, Φ (torusSeamPoint (modelPuncturedTorusSeamHomeo (α θ)) v) =
        torusSeamPoint (modelPuncturedTorusSeamHomeo θ) v := by
  obtain ⟨f, rfl⟩ := hα
  let E := (modelPuncturedTorusProductHomeo.symm.trans
    ((surfaceSeamHomeo f).prodCongr (Homeomorph.refl ClosedD2))).trans
      modelPuncturedTorusProductHomeo
  have happ (q : torusPunctured2D) (v : ClosedD2) :
      E (modelPuncturedTorusProductHomeo (q, v)) =
        modelPuncturedTorusProductHomeo (surfaceSeamHomeo f q, v) := by
    simp [E]
  have hfix (z : modelPuncturedTorus4D)
      (hz : 1 / 4 < seamDist (modelPuncturedTorusProductHomeo.symm z).1.1) : E.symm z = z := by
    apply E.injective
    rw [E.apply_symm_apply]
    obtain ⟨⟨q, v⟩, rfl⟩ := modelPuncturedTorusProductHomeo.surjective z
    rw [modelPuncturedTorusProductHomeo.symm_apply_apply] at hz
    rw [happ, surfaceSeamHomeo_fix_far f q hz]
  have hInt (z : modelPuncturedTorus4D) :
      z.1 ∈ modelPuncturedTorus4DInt ↔ (E z).1 ∈ modelPuncturedTorus4DInt := by
    obtain ⟨⟨q, v⟩, rfl⟩ := modelPuncturedTorusProductHomeo.surjective z
    rw [happ, modelPuncturedTorusProductHomeo_mem_int, modelPuncturedTorusProductHomeo_mem_int]
    change ((1 / 16 : ℝ) < seamDist q.1 ∧ _) ↔
      ((1 / 16 : ℝ) < seamDist (surfaceSeamFun f q).1 ∧ _)
    rw [surfaceSeamFun_dist]
  have hBasis (p : attachingRegion) (isA : Bool) :
      ∃ z : (torusPunctured2D × ClosedD2),
        (modelPuncturedTorusProductHomeo z).1 = (if isA then torusBasisAMap p else torusBasisBMap p) ∧
        1 / 4 < seamDist z.1.1 := by
    let t (i : Fin 2) := (1 / 8 : ℝ) * (p.1.2 : Euc 2) i
    have ht : |t 0| ≤ 1 / 8 := by
      dsimp only [t]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      have hc : |(p.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
    let q : BoundaryS1 := ⟨rotAngle2D (t 0) torusAntiE0, by
      rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    obtain ⟨hA, hB⟩ := torus_far_of_antipodal θ (t 0) ht q rfl
    cases isA
    · let v : ClosedD2 := ⟨rotAngle2D (t 1) torusAntiE0, by
        rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩
      exact ⟨(⟨(q, θ), (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4).trans hB.le⟩, v), rfl, hB⟩
    · let v : ClosedD2 := ⟨rotAngle2D (t 1) torusBaseE0, by
        rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩
      exact ⟨(⟨(θ, q), (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4).trans hA.le⟩, v), rfl, hA⟩
  refine ⟨E.symm, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨z, hz, hfar⟩ := hBasis p true
    have he : (⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩ : modelPuncturedTorus4D) =
        modelPuncturedTorusProductHomeo z := Subtype.ext hz.symm
    exact congrArg Subtype.val (hfix _ (by rw [he, modelPuncturedTorusProductHomeo.symm_apply_apply]; exact hfar))
  · intro p
    obtain ⟨z, hz, hfar⟩ := hBasis p false
    have he : (⟨torusBasisBMap p, torusBasisBMap_mem_model p⟩ : modelPuncturedTorus4D) =
        modelPuncturedTorusProductHomeo z := Subtype.ext hz.symm
    exact congrArg Subtype.val (hfix _ (by rw [he, modelPuncturedTorusProductHomeo.symm_apply_apply]; exact hfar))
  · intro z
    simpa only [E.apply_symm_apply] using (hInt (E.symm z)).symm
  · intro θ v
    apply E.injective
    rw [E.apply_symm_apply]
    unfold torusSeamPoint
    rw [happ, surfaceSeamHomeo_apply_seam]

/-- A marked punctured-torus model with prescribed parametrizations of both Bing traces. -/
structure TraceExactModelPuncturedTorusSliceDiscModel extends ModelPuncturedTorusSliceDiscModel where
  trace_bing : carved.ballEmb_verticalTrace_emb false = bingL ∧
    carved.ballEmb_verticalTrace_emb true = bingR

private def bingSide (side : Bool) : SolidTorusEmb := if side then bingR else bingL

private theorem bingSide_range_subset_int (side : Bool) :
    range (bingSide side).toFun ⊆ intSolidTorus := by
  cases side
  · exact bingL_range_subset_int
  · exact bingR_range_subset_int

/-- Basis indexed by parallel tube and Bing side, with `false` denoting the A-basis. -/
def parallelSurfaceStageBasis
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus × Bool) : FramedDiskBoundary M K :=
  Bool.rec (S.toThickened.basisA j.1) (S.toThickened.basisB j.1) j.2

private theorem solidTorusEmb_toFun_injective :
    Function.Injective SolidTorusEmb.toFun := by
  rintro ⟨f, hfc, hfi, hfo⟩ ⟨g, hgc, hgi, hgo⟩ h
  cases h
  rfl

private def traceExactSurfaceStageUnscaled
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (T : TraceExactModelPuncturedTorusSliceDiscModel)
    (S : SmoothModelSurfaceStage4D b)
    (Φ : Fin S.toThickened.genus → (modelPuncturedTorus4D ≃ₜ modelPuncturedTorus4D))
    (hA : ∀ j p, (Φ j ⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩).1 = torusBasisAMap p)
    (hB : ∀ j p, (Φ j ⟨torusBasisBMap p, torusBasisBMap_mem_model p⟩).1 = torusBasisBMap p)
    (hInt : ∀ j (z : modelPuncturedTorus4D),
      z.1 ∈ modelPuncturedTorus4DInt ↔ (Φ j z).1 ∈ modelPuncturedTorus4DInt)
    (hSeam : ∀ j θ v, Φ j (torusSeamPoint (S.seamParam j θ) v) =
      torusSeamPoint (T.seamParam₀ θ) v) :
    { H : SliceDiscStageHomeo b S.toThickened.thickening S.toThickened.intSet
      (Fin S.toThickened.genus × Bool) (parallelSurfaceStageBasis S) //
      ∀ j, H.carved.ballEmb_verticalTrace_emb j =
        (punctureSolidTorusEmb _ S.genus_pos j.1).comp (bingSide j.2) (bingSide_range_subset_int j.2) } := by
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  -- Step 1: `SliceDiscStageHomeo` for the `g`-punctured base disc `S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)`.
  let B_set : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)
  let B_int : Set M := S.baseMap '' (handleToEuc4 '' (handleInterior ∩
    {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Decomposition.Euc 2) - punctureCenter g j‖}))
  have hBase_cpt_dom : IsCompact (puncturedDiscBase g hg) := isCompact_puncturedDiscBase g hg
  have : CompactSpace (puncturedDiscBase g hg) := isCompact_iff_compactSpace.mp hBase_cpt_dom
  have hBase_cont : Continuous (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) :=
    ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom).comp_continuous
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) (fun p => ⟨p.1, p.2, rfl⟩)
  have hBase_inj : Function.Injective (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) := by
    intro p₁ p₂ h
    exact Subtype.ext (isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨p₁.1, p₁.2, rfl⟩ ⟨p₂.1, p₂.2, rfl⟩ h))
  have hBase_emb : Topology.IsEmbedding (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) :=
    (hBase_cont.isClosedEmbedding hBase_inj).isEmbedding
  have hBase_range : Set.range (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) = B_set := by
    ext y; simp [B_set]
  have hBase_cpt : IsCompact B_set := hBase_range ▸ isCompact_range hBase_cont
  let eBase : B_set ≃ₜ (puncturedDiscBaseCarved g hg).carvedBody :=
    (Homeomorph.setCongr hBase_range.symm).trans
      (hBase_emb.toHomeomorph.symm.trans (Homeomorph.setCongr (puncturedDiscBaseCarved_carvedBody_eq g hg).symm))
  have heBase_apply : ∀ (p : StandardHandleH) (hp : p ∈ puncturedDiscBase g hg),
      (eBase ⟨S.baseMap (handleToEuc4 p), ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩⟩).1 = p := by
    intro p hp
    have h1 : hBase_emb.toHomeomorph ⟨p, hp⟩ =
        ⟨S.baseMap (handleToEuc4 p), ⟨⟨p, hp⟩, rfl⟩⟩ := rfl
    change (hBase_emb.toHomeomorph.symm ⟨S.baseMap (handleToEuc4 p), ⟨⟨p, hp⟩, rfl⟩⟩).1 = p
    rw [← h1, Homeomorph.symm_apply_apply]
  let seamBdy : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => S.baseMap (handleToEuc4 (punctureSeamMap g hg j p))
      isEmbedding := by
        let f : attachingRegion → puncturedDiscBase g hg := fun p =>
          ⟨punctureSeamMap g hg j p, punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one])⟩
        have hf_emb : Topology.IsEmbedding f := by
          rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
          exact ((puncturedDiscBaseCarved g hg).ballEmb_isEmbedding j).comp Topology.IsEmbedding.subtypeVal
        exact hBase_emb.comp hf_emb
      disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        rw [S.thickening_eq]
        exact Or.inl ⟨handleToEuc4 (punctureSeamMap g hg j p), ⟨punctureSeamMap g hg j p,
          punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]), rfl⟩, rfl⟩) }
  let H_base : SliceDiscStageHomeo b B_set B_int (Fin g) seamBdy :=
    { carved := puncturedDiscBaseCarved g hg
      bdy_subset := by
        rintro _ ⟨p, rfl⟩
        rw [← S.agrees_b p]
        exact ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2)‖
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩
      openInt_subset := by
        rintro _ ⟨_, ⟨p, ⟨_, hgt⟩, rfl⟩, rfl⟩
        exact ⟨handleToEuc4 p, ⟨p, fun j => (hgt j).le, rfl⟩, rfl⟩
      topBasis_subset := fun j => by
        rintro _ ⟨p, rfl⟩
        exact ⟨handleToEuc4 (punctureSeamMap g hg j p), ⟨punctureSeamMap g hg j p,
          punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]), rfl⟩, rfl⟩
      homeo := eBase
      homeo_attaching := fun p => by
        have hp_mem : p.1 ∈ puncturedDiscBase g hg := outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2)‖
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        have hSub : ∀ h, (⟨b.map p, h⟩ : B_set) =
            ⟨S.baseMap (handleToEuc4 p.1), ⟨handleToEuc4 p.1, ⟨p.1, hp_mem, rfl⟩, rfl⟩⟩ :=
          fun _ => Subtype.ext (S.agrees_b p).symm
        change (eBase ⟨b.map p, _⟩).1 = p.1
        rw [hSub _, heBase_apply p.1 hp_mem]
      homeo_openInt := fun x => by
        rcases x.2 with ⟨_, ⟨p, hp, rfl⟩, hEqx⟩
        have hSub : x = ⟨S.baseMap (handleToEuc4 p), ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩⟩ :=
          Subtype.ext hEqx.symm
        rw [hSub, heBase_apply p hp, puncturedDiscBaseCarved_carvedInt_eq g hg]
        constructor
        · rintro ⟨_, ⟨p', hp', rfl⟩, hEq⟩
          have hp_eq := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨p', fun j => (hp'.2 j).le, rfl⟩ ⟨p, hp, rfl⟩ hEq)
          exact hp_eq ▸ hp'
        · intro hpInt
          exact ⟨handleToEuc4 p, ⟨p, hpInt, rfl⟩, rfl⟩
      homeo_topBasis := fun j p => by
        have hp_mem : punctureSeamMap g hg j p ∈ puncturedDiscBase g hg :=
          punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one])
        exact heBase_apply (punctureSeamMap g hg j p) hp_mem }
  have htor_cpt_dom : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace torusPunctured2D := isCompact_iff_compactSpace.mp
      (show IsClosed torusPunctured2D from isClosed_le continuous_const continuous_seamDist).isCompact
    exact isCompact_iff_compactSpace.mpr
      (modelPuncturedTorusProductHomeo.surjective.compactSpace modelPuncturedTorusProductHomeo.continuous)
  haveI : CompactSpace modelPuncturedTorus4D := isCompact_iff_compactSpace.mp htor_cpt_dom
  let C_set : Fin g → Set M := fun j => S.torusMap j '' modelPuncturedTorus4D
  let C_int : Fin g → Set M := fun j => S.torusMap j '' modelPuncturedTorus4DInt
  have hC_cpt : ∀ j, IsCompact (C_set j) := fun j =>
    htor_cpt_dom.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  let childBasis : Fin g → Bool → FramedDiskBoundary M K := fun j b' =>
    Bool.rec (S.toThickened.basisA j) (S.toThickened.basisB j) b'
  let H_torus : ∀ j : Fin g, SliceDiscStageHomeo (seamBdy j) (C_set j) (C_int j) Bool (childBasis j) := fun j => by
    have htor_cont : Continuous (modelPuncturedTorus4D.domRestrict (S.torusMap j)) :=
      ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j)).domRestrict
    have htor_emb : Topology.IsEmbedding (modelPuncturedTorus4D.domRestrict (S.torusMap j)) :=
      (htor_cont.isClosedEmbedding (Set.injOn_iff_injective.mp (S.injOn_torus j))).isEmbedding
    have htor_range : Set.range (modelPuncturedTorus4D.domRestrict (S.torusMap j)) = C_set j := by
      ext y; simp [C_set]
    let eTor : C_set j ≃ₜ T.carved.carvedBody :=
      (Homeomorph.setCongr htor_range.symm).trans
        (htor_emb.toHomeomorph.symm.trans ((Φ j).trans T.homeo))
    have heTor_apply : ∀ (z : Euc4) (hz : z ∈ modelPuncturedTorus4D),
        (eTor ⟨S.torusMap j z, ⟨z, hz, rfl⟩⟩).1 = (T.homeo (Φ j ⟨z, hz⟩)).1 := by
      intro z hz
      have h1 : htor_emb.toHomeomorph ⟨z, hz⟩ = ⟨S.torusMap j z, ⟨⟨z, hz⟩, rfl⟩⟩ := rfl
      change (T.homeo (Φ j (htor_emb.toHomeomorph.symm ⟨S.torusMap j z, ⟨⟨z, hz⟩, rfl⟩⟩))).1 = _
      rw [← h1, Homeomorph.symm_apply_apply]
    exact
      { carved := T.carved
        bdy_subset := by
          rintro _ ⟨p, rfl⟩
          change S.baseMap (handleToEuc4 (punctureSeamMap g hg j p)) ∈ C_set j
          rw [S.seam_glue j p]
          exact ⟨_, ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2),
            ⟨(S.seamParam j ⟨p.1.1.1, p.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
        openInt_subset := by
          rintro _ ⟨z, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩, rfl⟩
        topBasis_subset := fun b' => by
          cases b'
          · rintro _ ⟨p, rfl⟩
            change (S.toThickened.basisA j).map p ∈ C_set j
            rw [S.basisA_eq j p]; exact ⟨torusBasisAMap p, torusBasisAMap_mem_model p, rfl⟩
          · rintro _ ⟨p, rfl⟩
            change (S.toThickened.basisB j).map p ∈ C_set j
            rw [S.basisB_eq j p]; exact ⟨torusBasisBMap p, torusBasisBMap_mem_model p, rfl⟩
        homeo := eTor
        homeo_attaching := fun p => by
          let θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
          let z := torusSeamPoint (S.seamParam j θ) p.1.2
          have hSub : ∀ h, (⟨(seamBdy j).map p, h⟩ : C_set j) =
              ⟨S.torusMap j z.1, ⟨z.1, z.2, rfl⟩⟩ :=
            fun _ => Subtype.ext (S.seam_glue j p)
          change (eTor ⟨(seamBdy j).map p, _⟩).1 = p.1
          rw [hSub _, heTor_apply z.1 z.2, show (⟨z.1, z.2⟩ : modelPuncturedTorus4D) = z by rfl,
            hSeam j θ p.1.2]
          exact T.homeo_seam p
        homeo_openInt := fun x => by
          rcases x.2 with ⟨z, hz, hzx⟩
          have hSub : x = ⟨S.torusMap j z, ⟨z, hz, rfl⟩⟩ := Subtype.ext hzx.symm
          rw [hSub, heTor_apply z hz, ← (T.homeo_int _), ← hInt j ⟨z, hz⟩]
          constructor
          · rintro ⟨z', hz'Int, hEq⟩
            have hz'mem : z' ∈ modelPuncturedTorus4D := by
              rcases hz'Int with ⟨q, ⟨hq, -⟩, rfl⟩
              exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩
            exact (S.injOn_torus j hz'mem hz hEq) ▸ hz'Int
          · intro hzInt
            exact ⟨z, hzInt, rfl⟩
        homeo_topBasis := fun b' p => by
          cases b'
          · have hSub : ∀ h, (⟨(childBasis j false).map p, h⟩ : C_set j) =
                ⟨S.torusMap j (torusBasisAMap p), ⟨torusBasisAMap p, torusBasisAMap_mem_model p, rfl⟩⟩ :=
              fun _ => Subtype.ext (S.basisA_eq j p)
            change (eTor ⟨(childBasis j false).map p, _⟩).1 = _
            have hFixed : Φ j ⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩ =
                (⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩ : modelPuncturedTorus4D) :=
              Subtype.ext (hA j p)
            rw [hSub _, heTor_apply (torusBasisAMap p) (torusBasisAMap_mem_model p),
              hFixed, T.homeo_basisA p]
          · have hSub : ∀ h, (⟨(childBasis j true).map p, h⟩ : C_set j) =
                ⟨S.torusMap j (torusBasisBMap p), ⟨torusBasisBMap p, torusBasisBMap_mem_model p, rfl⟩⟩ :=
              fun _ => Subtype.ext (S.basisB_eq j p)
            change (eTor ⟨(childBasis j true).map p, _⟩).1 = _
            have hFixed : Φ j ⟨torusBasisBMap p, torusBasisBMap_mem_model p⟩ =
                (⟨torusBasisBMap p, torusBasisBMap_mem_model p⟩ : modelPuncturedTorus4D) :=
              Subtype.ext (hB j p)
            rw [hSub _, heTor_apply (torusBasisBMap p) (torusBasisBMap_mem_model p),
              hFixed, T.homeo_basisB p] }
  -- Step 3: Verify `C_set j ∩ B_set = Set.range (seamBdy j).map` from `S.base_inter_torus j` and apply `extendSliceDiscHomeo_along_caps`!
  have hC_inter_B : ∀ j : Fin g, C_set j ∩ B_set = Set.range (seamBdy j).map := fun j => by
    rw [Set.inter_comm, S.base_inter_torus j]
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let θp : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((p.1 : Decomposition.Euc 2) - punctureCenter g j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos hg), hp, inv_mul_cancel₀ (punctureRadius_pos hg).ne']⟩
      let q_att : attachingRegion :=
        ⟨(⟨θp.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θp.2).le⟩, p.2), θp.2⟩
      refine ⟨q_att, congrArg (fun x => S.baseMap (handleToEuc4 x)) ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter g j + punctureRadius g • θp.1 = (p.1 : Decomposition.Euc 2)
        dsimp only [θp]
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      · rfl
    · rintro ⟨q_att, rfl⟩
      refine ⟨handleToEuc4 (punctureSeamMap g hg j q_att), ⟨punctureSeamMap g hg j q_att, ?_, rfl⟩, rfl⟩
      change ‖(punctureCenter g j + punctureRadius g • (q_att.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
        punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
        mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
  let H_ext := (extendSliceDiscHomeo_along_caps hBase_cpt H_base hC_cpt H_torus hC_inter_B S.torus_pw_disjoint).1
  have hInt_eq : S.toThickened.intSet =
      B_int ∪ (⋃ j : Fin g, C_int j) ∪
        ⋃ j : Fin g, (seamBdy j).map '' {p : attachingRegion | (p.1.2 : Decomposition.Euc 2) ∈ OpenD2} := by
    rw [S.intSet_eq]
    congr 1
    ext y
    simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨j, _, ⟨p, ⟨hpSeam, hpOpen⟩, rfl⟩, rfl⟩
      let θp : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((p.1 : Decomposition.Euc 2) - punctureCenter g j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos hg), hpSeam, inv_mul_cancel₀ (punctureRadius_pos hg).ne']⟩
      let q_att : attachingRegion :=
        ⟨(⟨θp.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θp.2).le⟩, p.2), θp.2⟩
      refine ⟨j, q_att, hpOpen, congrArg (fun x => S.baseMap (handleToEuc4 x)) ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter g j + punctureRadius g • θp.1 = (p.1 : Decomposition.Euc 2)
        dsimp only [θp]
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      · rfl
    · rintro ⟨j, q_att, hqOpen, rfl⟩
      refine ⟨j, handleToEuc4 (punctureSeamMap g hg j q_att),
        ⟨punctureSeamMap g hg j q_att, ⟨?_, hqOpen⟩, rfl⟩, rfl⟩
      change ‖(punctureCenter g j + punctureRadius g • (q_att.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
        punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
        mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
  let eIdx : (Fin g × Bool) ≃ (Σ _ : Fin g, Bool) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => (x.1, x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨H_ext.reindex S.thickening_eq hInt_eq eIdx (fun _ => rfl), ?_⟩
  rintro ⟨j, side⟩
  apply solidTorusEmb_toFun_injective
  change (punctureSolidTorusEmb g hg j).toFun ∘ (T.carved.ballEmb_verticalTrace_emb side).toFun =
    (punctureSolidTorusEmb g hg j).toFun ∘ (bingSide side).toFun
  cases side
  · simp only [T.trace_bing.1, bingSide, ite_eq_right (by decide : ¬ false = true)]
  · simp only [T.trace_bing.2, bingSide, ite_true]

private def quadHandle : StandardHandleH ≃ₜ StandardHandleH :=
  radialQuadRescale.prodCongr (.refl _)

private theorem quadHandle_attaching (p : StandardHandleH) :
    quadHandle p ∈ attachingBoundaryH ↔ p ∈ attachingBoundaryH :=
  radialQuadRescale_norm_eq_one p.1

private theorem quadHandle_boundary (p : StandardHandleH) :
    quadHandle p ∈ HandleBoundary ↔ p ∈ HandleBoundary := by
  rw [handleBoundary_eq_union]
  exact or_congr (quadHandle_attaching p) Iff.rfl

private theorem quadHandle_int (p : StandardHandleH) :
    quadHandle p ∈ handleInterior ↔ p ∈ handleInterior := by
  simp only [handleInterior_eq_compl_handleBoundary, mem_compl_iff, quadHandle_boundary]

private def quadCarved {ι : Type*} [Fintype ι] (C : SliceDiscCarvedHandle4D ι) :
    SliceDiscCarvedHandle4D ι where
  ballEmb i := quadHandle ∘ C.ballEmb i
  ballEmb_isEmbedding i := quadHandle.isEmbedding.comp (C.ballEmb_isEmbedding i)
  ballEmb_pairwiseDisjoint i j hne := by
    dsimp only
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective quadHandle.injective (C.ballEmb_pairwiseDisjoint hne)
  ballEmb_disjoint_attaching i := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ h
    exact Set.disjoint_left.mp (C.ballEmb_disjoint_attaching i) ⟨p, rfl⟩
      ((quadHandle_attaching _).mp h)
  ballEmb_openCarve_isOpen i := by
    rw [Set.image_comp]
    exact quadHandle.isOpenMap _ (C.isOpen_openCarve i)
  ballEmb_inter_handleBoundary i := by
    ext q
    simp only [mem_inter_iff, mem_range, Function.comp_apply, mem_image]
    constructor
    · rintro ⟨⟨p, rfl⟩, h⟩
      exact ⟨p, (C.ballEmb_mem_handleBoundary_iff i p).mp ((quadHandle_boundary _).mp h), rfl⟩
    · rintro ⟨p, h, rfl⟩
      exact ⟨⟨p, rfl⟩, (quadHandle_boundary _).mpr ((C.ballEmb_mem_handleBoundary_iff i p).mpr h)⟩
  ballEmb_verticalTrace_emb i :=
    (C.ballEmb_verticalTrace_emb i).homeoComp (radialQuadRescale.prodCongr (.refl _))
  ballEmb_verticalTrace_eq i u := by
    change quadHandle (C.ballEmb i (solidTorusToHandle u)) = _
    rw [C.ballEmb_verticalTrace_eq]
    rfl

private theorem quadCarved_mem_body {ι : Type*} [Fintype ι]
    (C : SliceDiscCarvedHandle4D ι) (p : StandardHandleH) :
    quadHandle p ∈ (quadCarved C).carvedBody ↔ p ∈ C.carvedBody := by
  simp only [SliceDiscCarvedHandle4D.carvedBody, SliceDiscCarvedHandle4D.openCarve, quadCarved,
    mem_compl_iff, mem_iUnion, mem_image, Function.comp_apply, quadHandle.injective.eq_iff]

private theorem quadCarved_mem_int {ι : Type*} [Fintype ι]
    (C : SliceDiscCarvedHandle4D ι) (p : StandardHandleH) :
    quadHandle p ∈ (quadCarved C).carvedInt ↔ p ∈ C.carvedInt := by
  simp only [SliceDiscCarvedHandle4D.carvedInt, quadCarved, mem_inter_iff, mem_compl_iff,
    mem_iUnion, mem_range, Function.comp_apply, quadHandle.injective.eq_iff, quadHandle_int]

private def rescaleSliceDiscStage
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {body openInt : Set M} {ι : Type*} [Fintype ι] {basis : ι → FramedDiskBoundary M K}
    (H : SliceDiscStageHomeo b body openInt ι basis) :
    SliceDiscStageHomeo b body openInt ι basis where
  carved := quadCarved H.carved
  bdy_subset := H.bdy_subset
  openInt_subset := H.openInt_subset
  topBasis_subset := H.topBasis_subset
  homeo := H.homeo.trans (quadHandle.subtype (fun p => (quadCarved_mem_body H.carved p).symm))
  homeo_attaching p := by
    change quadHandle (H.homeo ⟨b.map p, _⟩).1 = p.1
    rw [H.homeo_attaching]
    exact Prod.ext (radialQuadRescale_fix_sphere p.1.1 (mem_sphere_zero_iff_norm.mp p.2)) rfl
  homeo_openInt z := (H.homeo_openInt z).trans (quadCarved_mem_int H.carved _).symm
  homeo_topBasis i p := congrArg quadHandle (H.homeo_topBasis i p)

/-- Source seam correction followed by rescaling of the punctured base.
The output records equality of the complete trace embeddings. -/
def traceExact_surfaceStageSliceDiscHomeo_of_parallel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (T : TraceExactModelPuncturedTorusSliceDiscModel) (S : SmoothModelSurfaceStage4D b)
    (hpos : ∀ j, IsOrientationPreserving
      (((modelPuncturedTorusSeamHomeo.trans T.seamParam₀.symm).trans (S.seamParam j)).trans
        modelPuncturedTorusSeamHomeo.symm)) :
    { H : SliceDiscStageHomeo b S.toThickened.thickening S.toThickened.intSet
      (Fin S.toThickened.genus × Bool) (parallelSurfaceStageBasis S) //
      ∀ j, H.carved.ballEmb_verticalTrace_emb j =
        (parallelCopy _ (by have := S.genus_pos; omega) j.1).comp
          (if j.2 then bingR else bingL) (bingSide_range_subset_int j.2) } := by
  classical
  let α (j : Fin S.toThickened.genus) :=
    (((modelPuncturedTorusSeamHomeo.trans T.seamParam₀.symm).trans (S.seamParam j)).trans
      modelPuncturedTorusSeamHomeo.symm)
  have hΦ (j : Fin S.toThickened.genus) :=
    exists_modelPuncturedTorus_seamCollarHomeo (α j) (hpos j)
  let Φ j := (hΦ j).choose
  have hSeam j (θ : BoundaryS1) (v : ClosedD2) :
      Φ j (torusSeamPoint (S.seamParam j θ) v) = torusSeamPoint (T.seamParam₀ θ) v := by
    simpa [α, Φ] using (hΦ j).choose_spec.2.2.2
      (modelPuncturedTorusSeamHomeo.symm (T.seamParam₀ θ)) v
  let H := traceExactSurfaceStageUnscaled T S Φ (fun j => (hΦ j).choose_spec.1)
    (fun j => (hΦ j).choose_spec.2.1) (fun j => (hΦ j).choose_spec.2.2.1) hSeam
  refine ⟨rescaleSliceDiscStage H.1, ?_⟩
  intro j
  change (H.1.carved.ballEmb_verticalTrace_emb j).homeoComp
    (radialQuadRescale.prodCongr (.refl _)) = _
  rw [H.2 j]
  apply solidTorusEmb_toFun_injective
  change ((radialQuadRescale.prodCongr (.refl _)) ∘
    (punctureSolidTorusEmb _ S.genus_pos j.1).toFun) ∘ (bingSide j.2).toFun = _
  rw [radialQuadRescale_puncture]
  rfl

#print axioms radialQuadRescale
#print axioms radialQuadRescale_norm
#print axioms radialQuadRescale_apply_small
#print axioms radialQuadRescale_puncture
#print axioms exists_modelPuncturedTorus_seamCollarHomeo
#print axioms traceExact_surfaceStageSliceDiscHomeo_of_parallel

end Poincare4DModern.Core
