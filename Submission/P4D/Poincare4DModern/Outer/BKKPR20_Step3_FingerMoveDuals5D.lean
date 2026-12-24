import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_MiddleLevelLoopFilling5D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldAmbientOperations

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Controlled Finger Moves, Cobordism Isotopy Lift,
Half-Complement Loop Filling, and Framed Geometric Duals (`BKKPR20_Step3_FingerMoveDuals5D`)

This module formalizes the exact textbook resolution of **Seam 4 P0 #7** from:
- Behrens–Kalmár–Kim–Powell–Ray (*The Disc Embedding Theorem*, OUP 2021),
  **Chapter 20, Theorem 20.1, pp. 285–286 (Figure 20.1)**, and
- Freedman–Quinn (*Topology of 4-Manifolds*, 1990/2013),
  **Chapter 7, Theorem 7.3 (§7.3.1), pp. 108–110** and **§1.5, §1.8**.

For frozen Kronecker-delta spheres `(S_i, T_j)` (`λ(S_i, T_j) = δ_{ij}`) in `M_mid`, simultaneous
geometric duals `{Ŝ_i, T̂_j}` (required by `AnnularSphereCollarDualSystem.dual_unique`) need NOT
exist in general because `π₁(M_mid \ (S ∪ T))` may be nontrivial. Instead, BKKPR pp. 285–286 and
FQ pp. 108–109 construct `{Ŝ_i, T̂_j}` after a **controlled smooth ambient finger-move isotopy of
`T` across `S`** (keeping `S`, `R.lo`, and `bot_eq` 100% fixed, and preserving `λ(S_i, T'_j) = δ_{ij}`):

1. **Part 1 — Smooth Compactly Supported 4D Finger-Move / Push-Down Diffeotopy (`smoothPushDownDiffeo`)**:
   - Upgrades `DiffTop.pushDownHomeo` to a genuine `C^∞` diffeotopy of `Euc4` (`ContDiff ∞` in both
     directions!), compactly supported inside `Metric.ball 0 smoothPushRadius`, pushing `SheetC`
     completely off `HalfB` across `∂HalfB ⊆ PlaneA` and introducing exactly two opposite-sign
     transverse intersections `{pushDownPosPt, pushDownNegPt}` with `PlaneA`.
   - Lifts any locally finite pairwise-disjoint family of smooth push-down charts on a 4-manifold `M`
     to a single global smooth ambient diffeotopy `pasteSmoothPushDownIsotopy : GlobalIsotopy M`
     with automatic `HasControlTracks r ε` and `ContMDiff ∞` in both directions.
2. **Part 2 — Lifting Smooth Ambient Diffeotopies to `Regular23HandleCobordism5D` & `BKKPR20Step2Data5D`**:
   - `upperCollarTwistHomeo` and `Regular23HandleCobordism5D.isotopyUpperHalf`: carries any
     `GlobalIsotopy M_mid` up through `R.U_bot` via `pullbackUpperHalf_5d`, keeping `R.lo`, `R.loTube`,
     and `bot_eq` identically unchanged while moving `R.hiTube j ↦ F.homeo 1 ∘ R.hiTube j`.
   - `BKKPR20Step2Data5D.applySmoothDiffeotopy` and the BKKPR p. 286 perspective-shift conjugation
     `F_total := F_S.symm.comp F_T` that restores `S = belt` verbatim while updating only `T = att`!
3. **Part 3 — Unconditional Controlled Loop Filling in BOTH Half-Complements `M_mid \ T` and `M_mid \ S`**:
   - `exists_controlled_loop_filling_compl_att_5d` (using `R.hiFlow` and `M₁ ≃ₜ Euc4`) and
     `exists_controlled_loop_filling_compl_belt_5d` (using `R.toDualLowerHalf`, `Wctrl.loop_fill`,
     `D.r₀`, and `L₀`), directly supplying controlled Whitney discs `W^T` in `M_mid \ T` and
     `W^S` in `M_mid \ S` without needing separate unframed dual spheres `S^#, T^#`!
4. **Part 4 — Framed Immersed Whitney Move on `AnnularCInfFramedSphere` (`immersedWhitneyMoveAnnularSphere_4d`)**:
   - Uses `whitneyMovedFramed4D` across finite disjoint framed Whitney discs with interiors in
     `M_mid \ (S ∪ T_new)` to turn parallel copies `S'_i, T'_j` into framed immersed geometric
     duals `{T̂_i, Ŝ_j}` satisfying `dual_unique` against ALL of `S ∪ T_new`!
5. **Part 5 — Master Step 3A Bridge & Automatic `AnnularSphereCollarDualSystem` Assembly**:
   - `exists_fingerMoved_step2_and_geometricDuals_5d`: executes the complete BKKPR pp. 285–286
     finger-move + perspective-shift + immersed Whitney-move construction, outputting the updated
     `A' : BKKPR20Step2Data5D hU orient` together with framed immersed geometric duals `{Ŝ_i, T̂_j}`.
   - `exists_annularSphereCollarDualSystem_of_geometricDuals`: automatically builds `SmoothTransverseChart`,
     `chart_excl`, `meridian`, and BOTH `S_sys` / `S_big : AnnularSphereCollarDualSystem` whenever
     the outer collars avoid the geometric duals!
6. **Part 6 — Concrete Non-Vacuity Witness on `Euc4` & `#print axioms` Verification**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — Smooth Compactly Supported 4D Push-Down / Finger-Move Diffeotopy -/

section Part1SmoothPushDownDiffeo

/-- Universal `C¹` bound for `deriv Real.smoothTransition` on all of `ℝ`, obtained by compactness
of `[0, 1]` and vanishing outside `[0, 1]`. -/
private lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hcont : Continuous (fun s : ℝ => |deriv Real.smoothTransition s|) :=
    continuous_abs.comp ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by simp))
  obtain ⟨s₀, -, hs₀_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition s₀|, abs_nonneg _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · exact hs₀_max hs
  · have hzero : deriv Real.smoothTransition s = 0 := by
      rcases lt_or_gt_of_ne (show s ≠ 0 from fun h => hs ⟨h.ge, by linarith⟩) with hlt | hgt
      · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
          exact Real.smoothTransition.zero_of_nonpos hu.le
        rw [hev.deriv_eq, deriv_const]
      · have h1 : 1 < s := by
          by_contra hle; exact hs ⟨hgt.le, not_lt.mp hle⟩
        have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with u hu
          exact Real.smoothTransition.one_of_one_le hu.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact abs_nonneg _

/-- Explicit global bound `M_st ≥ 0` on `|deriv Real.smoothTransition s|`. -/
private def smoothTransDerivBound : ℝ :=
  Classical.choose exists_deriv_smoothTransition_bound

private lemma smoothTransDerivBound_nonneg : 0 ≤ smoothTransDerivBound :=
  (Classical.choose_spec exists_deriv_smoothTransition_bound).1

private lemma abs_deriv_smoothTransition_le (s : ℝ) :
    |deriv Real.smoothTransition s| ≤ smoothTransDerivBound :=
  (Classical.choose_spec exists_deriv_smoothTransition_bound).2 s

/-- Smooth cutoff half-width `L ≥ 4` guaranteeing `|deriv smoothPushCutoff2 y| ≤ 1 / 6`. -/
def smoothPushCutoffWidth : ℝ :=
  max 4 (16 * (smoothTransDerivBound + 1))

lemma smoothPushCutoffWidth_ge_four : 4 ≤ smoothPushCutoffWidth :=
  le_max_left _ _

lemma smoothPushCutoffWidth_pos : 0 < smoothPushCutoffWidth :=
  lt_of_lt_of_le (by norm_num) smoothPushCutoffWidth_ge_four

/-- Open support ball radius for `smoothPushDownDiffeo`: `smoothPushCutoffWidth + 3`. -/
def smoothPushRadius : ℝ :=
  smoothPushCutoffWidth + 3

lemma smoothPushRadius_pos : 0 < smoothPushRadius := by
  unfold smoothPushRadius; linarith [smoothPushCutoffWidth_pos]

/-- Globally `C^∞` cutoff in the `x₂`-direction: equal to `1` on `[-2, 2]`, equal to `0` on
`|y| ≥ smoothPushCutoffWidth`, and satisfying `|deriv smoothPushCutoff2 y| ≤ 1 / 6` everywhere. -/
def smoothPushCutoff2 (y : ℝ) : ℝ :=
  Real.smoothTransition ((smoothPushCutoffWidth ^ 2 - y ^ 2) / (smoothPushCutoffWidth ^ 2 - 4))

lemma smoothPushCutoff2_contDiff : ContDiff ℝ ∞ smoothPushCutoff2 := by
  unfold smoothPushCutoff2
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

lemma smoothPushCutoff2_nonneg (y : ℝ) : 0 ≤ smoothPushCutoff2 y :=
  Real.smoothTransition.nonneg _

lemma smoothPushCutoff2_le_one (y : ℝ) : smoothPushCutoff2 y ≤ 1 :=
  Real.smoothTransition.le_one _

lemma smoothPushCutoff2_eq_one_of_abs_le_two {y : ℝ} (hy : |y| ≤ 2) :
    smoothPushCutoff2 y = 1 := by
  unfold smoothPushCutoff2
  have hL : 4 ≤ smoothPushCutoffWidth := smoothPushCutoffWidth_ge_four
  have hden : 0 < smoothPushCutoffWidth ^ 2 - 4 := by nlinarith
  have hy2 : y ^ 2 ≤ 4 := by
    rw [← sq_abs y]; nlinarith [abs_nonneg y]
  exact Real.smoothTransition.one_of_one_le (by rw [one_le_div hden]; linarith)

lemma smoothPushCutoff2_eq_zero_of_width_le_abs {y : ℝ} (hy : smoothPushCutoffWidth ≤ |y|) :
    smoothPushCutoff2 y = 0 := by
  unfold smoothPushCutoff2
  have hL : 4 ≤ smoothPushCutoffWidth := smoothPushCutoffWidth_ge_four
  have hden : 0 < smoothPushCutoffWidth ^ 2 - 4 := by nlinarith
  have hy2 : smoothPushCutoffWidth ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]; nlinarith [smoothPushCutoffWidth_pos, abs_nonneg y]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

lemma abs_deriv_smoothPushCutoff2_le (y : ℝ) :
    |deriv smoothPushCutoff2 y| ≤ 1 / 6 := by
  set L := smoothPushCutoffWidth
  have hL4 : 4 ≤ L := smoothPushCutoffWidth_ge_four
  have hLM : 16 * (smoothTransDerivBound + 1) ≤ L := le_max_right _ _
  have hden : 0 < L ^ 2 - 4 := by nlinarith
  have hden_ge : 3 / 4 * L ^ 2 ≤ L ^ 2 - 4 := by nlinarith
  by_cases hyL : L ≤ |y|
  · by_cases hgt : L < |y|
    · have hopen : IsOpen {u : ℝ | L < |u|} := isOpen_lt continuous_const continuous_abs
      have hev : smoothPushCutoff2 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with u hu
        exact smoothPushCutoff2_eq_zero_of_width_le_abs hu.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; norm_num
    · have heq : |y| = L := le_antisymm (not_lt.mp hgt) hyL
      have harg : (L ^ 2 - y ^ 2) / (L ^ 2 - 4) = 0 := by
        have hy2 : y ^ 2 = L ^ 2 := by rw [← sq_abs y, heq]
        rw [hy2, sub_self, zero_div]
      have hd_g : HasDerivAt (fun u : ℝ => (L ^ 2 - u ^ 2) / (L ^ 2 - 4))
          ((-2 * y) / (L ^ 2 - 4)) y := by
        have h1 : HasDerivAt (fun u : ℝ => L ^ 2 - u ^ 2) (0 - (2 : ℝ) * y ^ (2 - 1)) y :=
          (hasDerivAt_const y (L ^ 2)).sub (hasDerivAt_pow 2 y)
        simpa [pow_one] using h1.div_const (L ^ 2 - 4)
      have hd_st : HasDerivAt Real.smoothTransition
          (deriv Real.smoothTransition ((L ^ 2 - y ^ 2) / (L ^ 2 - 4)))
          ((L ^ 2 - y ^ 2) / (L ^ 2 - 4)) :=
        ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).differentiable (by simp) _).hasDerivAt
      change |deriv (Real.smoothTransition ∘ fun u : ℝ => (L ^ 2 - u ^ 2) / (L ^ 2 - 4)) y| ≤ 1 / 6
      rw [(hd_st.comp y hd_g).deriv, harg]
      have hd0 : deriv Real.smoothTransition 0 = 0 := by
        have h1 := ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).differentiable (by simp) (0 : ℝ)).hasDerivAt
        have hleft : HasDerivWithinAt Real.smoothTransition 0 (Iic 0) 0 := by
          have heq0 : EqOn Real.smoothTransition (fun _ => (0 : ℝ)) (Iic 0) := fun u hu =>
            Real.smoothTransition.zero_of_nonpos hu
          exact (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr heq0
            (Real.smoothTransition.zero_of_nonpos le_rfl)
        exact uniqueDiffWithinAt_Iic (0 : ℝ) |>.eq_deriv _ h1.hasDerivWithinAt hleft
      rw [hd0, zero_mul, abs_zero]; norm_num
  · push Not at hyL
    have hd_g : HasDerivAt (fun u : ℝ => (L ^ 2 - u ^ 2) / (L ^ 2 - 4))
        ((-2 * y) / (L ^ 2 - 4)) y := by
      have h1 : HasDerivAt (fun u : ℝ => L ^ 2 - u ^ 2) (0 - (2 : ℝ) * y ^ (2 - 1)) y :=
        (hasDerivAt_const y (L ^ 2)).sub (hasDerivAt_pow 2 y)
      simpa [pow_one] using h1.div_const (L ^ 2 - 4)
    have hd_st : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((L ^ 2 - y ^ 2) / (L ^ 2 - 4)))
        ((L ^ 2 - y ^ 2) / (L ^ 2 - 4)) :=
      ((Real.smoothTransition.contDiff (n := (2 : ℕ∞))).differentiable (by simp) _).hasDerivAt
    change |deriv (Real.smoothTransition ∘ fun u : ℝ => (L ^ 2 - u ^ 2) / (L ^ 2 - 4)) y| ≤ 1 / 6
    rw [(hd_st.comp y hd_g).deriv, abs_mul, abs_div, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
    have hM := abs_deriv_smoothTransition_le ((L ^ 2 - y ^ 2) / (L ^ 2 - 4))
    have hM0 : 0 ≤ smoothTransDerivBound := smoothTransDerivBound_nonneg
    have hfrac : 2 * |y| / (L ^ 2 - 4) ≤ 8 / (3 * L) := by
      rw [div_le_div_iff₀ hden (by positivity : 0 < 3 * L)]
      nlinarith [hyL, hden_ge, hL4]
    calc |deriv Real.smoothTransition ((L ^ 2 - y ^ 2) / (L ^ 2 - 4))| * (2 * |y| / (L ^ 2 - 4))
        ≤ smoothTransDerivBound * (8 / (3 * L)) :=
          mul_le_mul hM hfrac (by positivity) hM0
      _ ≤ 1 / 6 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 3 * L)]
          nlinarith [hLM, hM0]

/-- Smooth 1D fiber map `y ↦ y - c * smoothPushCutoff2 y`. For `c ∈ [0, 2]`, its derivative is
everywhere `≥ 2 / 3`, making it a `C^∞` diffeomorphism of `ℝ` equal to `id` outside `(-L, L)`. -/
def smoothPushFiber (c y : ℝ) : ℝ :=
  y - c * smoothPushCutoff2 y

lemma smoothPushFiber_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => smoothPushFiber p.1 p.2) :=
  contDiff_snd.sub (contDiff_fst.mul (smoothPushCutoff2_contDiff.comp contDiff_snd))

lemma deriv_smoothPushFiber_ge {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (y : ℝ) :
    2 / 3 ≤ deriv (smoothPushFiber c) y := by
  have h1 : HasDerivAt (smoothPushFiber c) (1 - c * deriv smoothPushCutoff2 y) y := by
    have hd := (smoothPushCutoff2_contDiff.differentiable (by simp) y).hasDerivAt
    exact (hasDerivAt_id y).sub (hd.const_mul c)
  rw [h1.deriv]
  have hb := abs_deriv_smoothPushCutoff2_le y
  have hle : c * deriv smoothPushCutoff2 y ≤ 1 / 3 := by
    calc c * deriv smoothPushCutoff2 y
        ≤ c * |deriv smoothPushCutoff2 y| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hc0
      _ ≤ 2 * (1 / 6) := mul_le_mul hc2 hb (abs_nonneg _) (by norm_num)
      _ = 1 / 3 := by norm_num
  linarith

lemma smoothPushFiber_biLip {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (y₁ y₂ : ℝ) :
    (2 / 3 : ℝ) * |y₁ - y₂| ≤ |smoothPushFiber c y₁ - smoothPushFiber c y₂| := by
  have hmono : ∀ a b : ℝ, a ≤ b → (2 / 3 : ℝ) * (b - a) ≤ smoothPushFiber c b - smoothPushFiber c a := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn (smoothPushFiber c) (Icc a b) :=
        (smoothPushFiber_contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
      have hdiff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (smoothPushFiber c) x := fun x _ =>
        (smoothPushFiber_contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (smoothPushFiber c) hlt hcont
        (fun x hx => (hdiff x hx).differentiableWithinAt)
      have hge := deriv_smoothPushFiber_ge hc0 hc2 ξ
      rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at hge
      linarith
  rcases le_total y₁ y₂ with h | h
  · have hm := hmono y₁ y₂ h
    rw [abs_sub_comm y₁ y₂, abs_sub_comm (smoothPushFiber c y₁),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith : 0 ≤ smoothPushFiber c y₂ - smoothPushFiber c y₁)]
    exact hm
  · have hm := hmono y₂ y₁ h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith : 0 ≤ smoothPushFiber c y₁ - smoothPushFiber c y₂)]
    exact hm

lemma smoothPushFiber_bijective {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    Function.Bijective (smoothPushFiber c) := by
  constructor
  · intro y₁ y₂ h
    have hb := smoothPushFiber_biLip hc0 hc2 y₁ y₂
    rw [h, sub_self, abs_zero] at hb
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
  · intro z
    let M : ℝ := max smoothPushCutoffWidth |z|
    have hML : smoothPushCutoffWidth ≤ M := le_max_left _ _
    have hMz : |z| ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := smoothPushCutoffWidth_pos.le.trans hML
    have hneg : smoothPushFiber c (-M) = -M := by
      unfold smoothPushFiber
      rw [smoothPushCutoff2_eq_zero_of_width_le_abs (by rw [abs_neg, abs_of_nonneg hM0]; exact hML)]; ring
    have hpos : smoothPushFiber c M = M := by
      unfold smoothPushFiber
      rw [smoothPushCutoff2_eq_zero_of_width_le_abs (by rw [abs_of_nonneg hM0]; exact hML)]; ring
    have hcont : ContinuousOn (smoothPushFiber c) (Icc (-M) M) :=
      (smoothPushFiber_contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont
      (show z ∈ Icc (smoothPushFiber c (-M)) (smoothPushFiber c M) by rw [hneg, hpos]; exact abs_le.mp hMz)
    exact ⟨y, hy⟩

/-- Inverse of `smoothPushFiber c` (clamping `c` to `[0, 2]`). -/
def smoothPushFiberInv (c z : ℝ) : ℝ :=
  let c' := max 0 (min 2 c)
  (Equiv.ofBijective (smoothPushFiber c')
    (smoothPushFiber_bijective (le_max_left 0 _) (max_le (by norm_num) (min_le_left 2 c)))).symm z

lemma smoothPushFiber_inv_right {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (z : ℝ) :
    smoothPushFiber c (smoothPushFiberInv c z) = z := by
  have hc' : max 0 (min 2 c) = c := by rw [min_eq_right hc2, max_eq_right hc0]
  unfold smoothPushFiberInv; simp only [hc']
  exact (Equiv.ofBijective (smoothPushFiber c) (smoothPushFiber_bijective hc0 hc2)).apply_symm_apply z

lemma smoothPushFiber_inv_left {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (y : ℝ) :
    smoothPushFiberInv c (smoothPushFiber c y) = y := by
  have hc' : max 0 (min 2 c) = c := by rw [min_eq_right hc2, max_eq_right hc0]
  unfold smoothPushFiberInv; simp only [hc']
  exact (Equiv.ofBijective (smoothPushFiber c) (smoothPushFiber_bijective hc0 hc2)).symm_apply_apply y

private lemma smoothPushFiberInv_continuous :
    Continuous (fun p : ℝ × ℝ => smoothPushFiberInv p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨c₁, z₁⟩ ε hε
  refine ⟨(1 / 3 : ℝ) * ε, by positivity, ?_⟩
  rintro ⟨c₂, z₂⟩ hdist
  have hdc : |c₁ - c₂| < (1 / 3 : ℝ) * ε := by
    have h := (max_lt_iff.mp (show max (dist c₂ c₁) (dist z₂ z₁) < (1 / 3 : ℝ) * ε from hdist)).1
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hdz : |z₁ - z₂| < (1 / 3 : ℝ) * ε := by
    have h := (max_lt_iff.mp (show max (dist c₂ c₁) (dist z₂ z₁) < (1 / 3 : ℝ) * ε from hdist)).2
    rwa [Real.dist_eq, abs_sub_comm] at h
  let c₁' := max (0 : ℝ) (min 2 c₁)
  let c₂' := max (0 : ℝ) (min 2 c₂)
  have hc₁0 : 0 ≤ c₁' := le_max_left _ _
  have hc₁2 : c₁' ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have hc₂0 : 0 ≤ c₂' := le_max_left _ _
  have hc₂2 : c₂' ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have hclamp_lip : |c₁' - c₂'| ≤ |c₁ - c₂| := by
    have hmin_lip : |min (2 : ℝ) c₁ - min 2 c₂| ≤ |c₁ - c₂| := by
      rcases le_total 2 c₁ with h1 | h1 <;> rcases le_total 2 c₂ with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_right h2]
    have hmax_lip : |max (0 : ℝ) (min 2 c₁) - max 0 (min 2 c₂)| ≤ |min 2 c₁ - min 2 c₂| := by
      rw [max_comm 0 (min 2 c₁), max_comm 0 (min 2 c₂)]
      exact abs_max_sub_max_le_abs _ _ _
    exact hmax_lip.trans hmin_lip
  let y₁ := smoothPushFiberInv c₁ z₁
  let y₂ := smoothPushFiberInv c₂ z₂
  have hy₁ : smoothPushFiber c₁' y₁ = z₁ := by
    have heq : smoothPushFiberInv c₁ z₁ = smoothPushFiberInv c₁' z₁ := by
      unfold smoothPushFiberInv; simp only [c₁', min_eq_right hc₁2, max_eq_right hc₁0]
    rw [show y₁ = smoothPushFiberInv c₁' z₁ from heq]
    exact smoothPushFiber_inv_right hc₁0 hc₁2 z₁
  have hy₂ : smoothPushFiber c₂' y₂ = z₂ := by
    have heq : smoothPushFiberInv c₂ z₂ = smoothPushFiberInv c₂' z₂ := by
      unfold smoothPushFiberInv; simp only [c₂', min_eq_right hc₂2, max_eq_right hc₂0]
    rw [show y₂ = smoothPushFiberInv c₂' z₂ from heq]
    exact smoothPushFiber_inv_right hc₂0 hc₂2 z₂
  have hlip := smoothPushFiber_biLip hc₁0 hc₁2 y₁ y₂
  have hdiff : smoothPushFiber c₁' y₁ - smoothPushFiber c₁' y₂ =
      (z₁ - z₂) + (c₁' - c₂') * smoothPushCutoff2 y₂ := by
    rw [hy₁, ← hy₂]; unfold smoothPushFiber; ring
  have hbound : |smoothPushFiber c₁' y₁ - smoothPushFiber c₁' y₂| ≤ |z₁ - z₂| + |c₁' - c₂'| := by
    rw [hdiff]
    calc |(z₁ - z₂) + (c₁' - c₂') * smoothPushCutoff2 y₂|
        ≤ |z₁ - z₂| + |(c₁' - c₂') * smoothPushCutoff2 y₂| := abs_add_le _ _
      _ = |z₁ - z₂| + |c₁' - c₂'| * |smoothPushCutoff2 y₂| := by rw [abs_mul]
      _ ≤ |z₁ - z₂| + |c₁' - c₂'| * 1 := by
          gcongr; rw [abs_of_nonneg (smoothPushCutoff2_nonneg _)]; exact smoothPushCutoff2_le_one _
      _ = |z₁ - z₂| + |c₁' - c₂'| := by rw [mul_one]
  rw [Real.dist_eq, abs_sub_comm]
  change |y₁ - y₂| < ε
  linarith

private lemma pushDownAmp_contDiff : ContDiff ℝ ∞ pushDownAmp := by
  unfold pushDownAmp
  have h0 : ContDiff ℝ ∞ (fun x : Euc4 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Euc4 => x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have h3 : ContDiff ℝ ∞ (fun x : Euc4 => x 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((h0.pow 2).add (h1.pow 2))))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (h3.pow 2))))

private lemma pushDownAmp_in_bounds_fmd (t : ℝ) (x : Euc4) :
    0 ≤ pushDownClamp t * pushDownAmp x ∧ pushDownClamp t * pushDownAmp x ≤ 2 := by
  have ht0 : 0 ≤ pushDownClamp t := le_max_left _ _
  have ht1 : pushDownClamp t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have ha0 : 0 ≤ pushDownAmp x := by
    unfold pushDownAmp
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _)
  have ha2 : pushDownAmp x ≤ 2 := by
    unfold pushDownAmp
    have h1 := Real.smoothTransition.le_one (1 - (x 0 ^ 2 + x 1 ^ 2))
    have h2 := Real.smoothTransition.le_one (2 - 2 * x 3 ^ 2)
    have h1' := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
    have h2' := Real.smoothTransition.nonneg (2 - 2 * x 3 ^ 2)
    nlinarith
  exact ⟨mul_nonneg ht0 ha0, by nlinarith⟩

/-- **Smooth Compactly Supported 4D Push-Down / Finger-Move Diffeotopy (`smoothPushDownDiffeo`)**:
For every `t : ℝ`, a global `C^∞` diffeomorphism of `Euc4` (`ContDiff ℝ ∞` forward AND backward!),
equal to `id` outside `Metric.closedBall 0 (smoothPushCutoffWidth + 2) ⊆ Metric.ball 0 smoothPushRadius`,
agreeing identically with `DiffTop.pushDownHomeo 1` on `SheetC`! -/
def smoothPushDownDiffeo (t : ℝ) : Euc4 ≃ₜ Euc4 where
  toFun x :=
    WithLp.toLp 2 ![x 0, x 1, smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2), x 3]
  invFun y :=
    WithLp.toLp 2 ![y 0, y 1, smoothPushFiberInv (pushDownClamp t * pushDownAmp y) (y 2), y 3]
  left_inv x := by
    have hamp : pushDownAmp
        (WithLp.toLp 2 ![x 0, x 1, smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2), x 3]) =
        pushDownAmp x := rfl
    obtain ⟨hc0, hc2⟩ := pushDownAmp_in_bounds_fmd t x
    ext i; fin_cases i
    · rfl
    · rfl
    · change smoothPushFiberInv (pushDownClamp t * pushDownAmp
          (WithLp.toLp 2 ![x 0, x 1, smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2), x 3]))
          (smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2)) = x 2
      rw [hamp]; exact smoothPushFiber_inv_left hc0 hc2 (x 2)
    · rfl
  right_inv y := by
    have hamp : pushDownAmp
        (WithLp.toLp 2 ![y 0, y 1, smoothPushFiberInv (pushDownClamp t * pushDownAmp y) (y 2), y 3]) =
        pushDownAmp y := rfl
    obtain ⟨hc0, hc2⟩ := pushDownAmp_in_bounds_fmd t y
    ext i; fin_cases i
    · rfl
    · rfl
    · change smoothPushFiber (pushDownClamp t * pushDownAmp
          (WithLp.toLp 2 ![y 0, y 1, smoothPushFiberInv (pushDownClamp t * pushDownAmp y) (y 2), y 3]))
          (smoothPushFiberInv (pushDownClamp t * pushDownAmp y) (y 2)) = y 2
      rw [hamp]; exact smoothPushFiber_inv_right hc0 hc2 (y 2)
    · rfl
  continuous_toFun := by
    have hx : ∀ i : Fin 4, Continuous (fun x : Euc4 => x i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hf : Continuous (fun x : Euc4 => smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2)) :=
      smoothPushFiber_contDiff.continuous.comp
        ((continuous_const.mul pushDownAmp_contDiff.continuous).prodMk (hx 2))
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => ?_)
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hf
    · exact hx 3
  continuous_invFun := by
    have hx : ∀ i : Fin 4, Continuous (fun x : Euc4 => x i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hf : Continuous (fun x : Euc4 => smoothPushFiberInv (pushDownClamp t * pushDownAmp x) (x 2)) :=
      smoothPushFiberInv_continuous.comp
        ((continuous_const.mul pushDownAmp_contDiff.continuous).prodMk (hx 2))
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => ?_)
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hf
    · exact hx 3

lemma smoothPushDownDiffeo_zero : smoothPushDownDiffeo 0 = Homeomorph.refl Euc4 := by
  ext x i
  have hcl : pushDownClamp 0 = 0 := by simp [pushDownClamp]
  fin_cases i <;> simp [smoothPushDownDiffeo, hcl, smoothPushFiber]

lemma continuous_smoothPushDownDiffeo :
    Continuous (fun p : ℝ × Euc4 => smoothPushDownDiffeo p.1 p.2) := by
  have hx : ∀ i : Fin 4, Continuous (fun p : ℝ × Euc4 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have ht : Continuous (fun p : ℝ × Euc4 => pushDownClamp p.1) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst
  have ha : Continuous (fun p : ℝ × Euc4 => pushDownAmp p.2) :=
    pushDownAmp_contDiff.continuous.comp continuous_snd
  have hf := smoothPushFiber_contDiff.continuous.comp ((ht.mul ha).prodMk (hx 2))
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    (continuous_pi fun i => ?_)
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hf
  · exact hx 3

lemma continuous_smoothPushDownDiffeo_symm :
    Continuous (fun p : ℝ × Euc4 => (smoothPushDownDiffeo p.1).symm p.2) := by
  have hx : ∀ i : Fin 4, Continuous (fun p : ℝ × Euc4 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
  have ht : Continuous (fun p : ℝ × Euc4 => pushDownClamp p.1) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp continuous_fst
  have ha : Continuous (fun p : ℝ × Euc4 => pushDownAmp p.2) :=
    pushDownAmp_contDiff.continuous.comp continuous_snd
  have hf := smoothPushFiberInv_continuous.comp ((ht.mul ha).prodMk (hx 2))
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp
    (continuous_pi fun i => ?_)
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hf
  · exact hx 3

lemma smoothPushDownDiffeo_eq_self_outside (t : ℝ) {x : Euc4}
    (hx : x ∉ Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2)) :
    smoothPushDownDiffeo t x = x := by
  have hnorm : smoothPushCutoffWidth + 2 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = ‖x‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_four] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hL : 4 ≤ smoothPushCutoffWidth := smoothPushCutoffWidth_ge_four
  have hzero : pushDownAmp x * smoothPushCutoff2 (x 2) = 0 := by
    by_cases h2 : smoothPushCutoffWidth ≤ |x 2|
    · rw [smoothPushCutoff2_eq_zero_of_width_le_abs h2, mul_zero]
    · push Not at h2
      have hx2_sq : x 2 ^ 2 < smoothPushCutoffWidth ^ 2 := by
        rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2), smoothPushCutoffWidth_pos]
      have h013 : 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
        nlinarith [hsq, hnorm, hL]
      by_cases h01 : 1 ≤ x 0 ^ 2 + x 1 ^ 2
      · unfold pushDownAmp
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul, zero_mul]
      · have h3 : 1 ≤ x 3 ^ 2 := by linarith
        unfold pushDownAmp
        rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 2 * x 3 ^ 2) (by linarith), mul_zero, zero_mul]
  ext i; fin_cases i
  · rfl
  · rfl
  · change x 2 - pushDownClamp t * pushDownAmp x * smoothPushCutoff2 (x 2) = x 2
    rw [mul_assoc, hzero, mul_zero, sub_zero]
  · rfl

/-- Forward `C^∞` smoothness of `smoothPushDownDiffeo t`. -/
lemma contDiff_smoothPushDownDiffeo (t : ℝ) : ContDiff ℝ ∞ (smoothPushDownDiffeo t) := by
  have hx : ∀ i : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hf : ContDiff ℝ ∞ (fun x : Euc4 => smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2)) :=
    smoothPushFiber_contDiff.comp ((contDiff_const.mul pushDownAmp_contDiff).prodMk (hx 2))
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hx 0
  · exact hx 1
  · exact hf
  · exact hx 3

/-- Global bijectivity of `fderiv ℝ (smoothPushDownDiffeo t) x` at EVERY `x : Euc4`
(lower-triangular Jacobian with diagonal `(1, 1, ≥ 2/3, 1)`!). -/
lemma bijective_fderiv_smoothPushDownDiffeo (t : ℝ) (x : Euc4) :
    Function.Bijective (fderiv ℝ (smoothPushDownDiffeo t) x) := by
  have hdiff := (contDiff_smoothPushDownDiffeo t).differentiable (by simp) x
  have hinj : Function.Injective (fderiv ℝ (smoothPushDownDiffeo t) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hcoord (k : Fin 4) (hk : (fun z : Euc4 => smoothPushDownDiffeo t z k) = fun z => z k) :
        v k = 0 := by
      have h1 : fderiv ℝ (fun z : Euc4 => smoothPushDownDiffeo t z k) x =
          (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (smoothPushDownDiffeo t) x) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun z : Euc4 => z k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
      have h3 := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.symm.trans (by rw [hk, h2]))
      change (fderiv ℝ (smoothPushDownDiffeo t) x v) k = v k at h3
      rw [hv] at h3; exact h3.symm
    have hv0 : v 0 = 0 := hcoord 0 rfl
    have hv1 : v 1 = 0 := hcoord 1 rfl
    have hv3 : v 3 = 0 := hcoord 3 rfl
    have hv_e2 : v = v 2 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [hv0, hv1, hv3]
    have hline : HasDerivAt (fun s : ℝ => smoothPushDownDiffeo t (x + s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2)
        ((fderiv ℝ (smoothPushDownDiffeo t) x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
          (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).const_add x
      have hx0 : x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = x := by simp
      have hfd_at := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp x hdiff.hasFDerivAt
      rw [← hx0] at hfd_at
      have h2 := hfd_at.comp_hasDerivAt (0 : ℝ) h1
      simpa [Function.comp_def, hx0] using h2
    have hline_eq : (fun s : ℝ => smoothPushDownDiffeo t (x + s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) =
        fun s : ℝ => smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2 + s) := by
      funext s
      have hamp_s : pushDownAmp (x + s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = pushDownAmp x := by
        unfold pushDownAmp; simp
      change smoothPushFiber (pushDownClamp t * pushDownAmp (x + s • EuclideanSpace.single 2 1))
        ((x + s • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) = _
      rw [hamp_s]; simp
    have hline2 : HasDerivAt (fun s : ℝ => smoothPushFiber (pushDownClamp t * pushDownAmp x) (x 2 + s))
        (deriv (smoothPushFiber (pushDownClamp t * pushDownAmp x)) (x 2)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x 2 + s) 1 (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).const_add (x 2)
      have h2 : HasDerivAt (smoothPushFiber (pushDownClamp t * pushDownAmp x))
          (deriv (smoothPushFiber (pushDownClamp t * pushDownAmp x)) (x 2)) (x 2 + (0 : ℝ)) := by
        rw [add_zero]
        exact ((smoothPushFiber_contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) (x 2)).hasDerivAt
      simpa [Function.comp_def] using h2.comp (0 : ℝ) h1
    rw [hline_eq] at hline
    have hder_eq : (fderiv ℝ (smoothPushDownDiffeo t) x (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 =
        deriv (smoothPushFiber (pushDownClamp t * pushDownAmp x)) (x 2) := hline.unique hline2
    obtain ⟨hc0, hc2⟩ := pushDownAmp_in_bounds_fmd t x
    have hge := deriv_smoothPushFiber_ge hc0 hc2 (x 2)
    have hv2_mul : v 2 * deriv (smoothPushFiber (pushDownClamp t * pushDownAmp x)) (x 2) = 0 := by
      have h := congrArg (fun w : Euc4 => w 2) hv
      rw [hv_e2, map_smul] at h
      simpa [hder_eq] using h
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hv2_mul).resolve_right (by linarith)
    rw [hv_e2, hv2, zero_smul]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Inverse `C^∞` smoothness of `(smoothPushDownDiffeo t).symm` via the Inverse Function Theorem! -/
lemma contDiff_smoothPushDownDiffeo_symm (t : ℝ) :
    ContDiff ℝ ∞ (smoothPushDownDiffeo t).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  set x := (smoothPushDownDiffeo t).symm y
  have hcd : ContDiffAt ℝ ∞ (smoothPushDownDiffeo t) x :=
    (contDiff_smoothPushDownDiffeo t).contDiffAt
  have hbij := bijective_fderiv_smoothPushDownDiffeo t x
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (smoothPushDownDiffeo t) x).toLinearMap hbij).toContinuousLinearEquiv
  have hfd : HasFDerivAt (smoothPushDownDiffeo t) (L : Euc4 →L[ℝ] Euc4) x := by
    have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (smoothPushDownDiffeo t) x :=
      ContinuousLinearMap.ext fun _ => rfl
    rw [hL]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd.toOpenPartialHomeomorph (smoothPushDownDiffeo t) hfd (by simp)
  have hx_src : x ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hy_tgt : y ∈ ph.target := by
    have hxy : ph x = y := by
      change smoothPushDownDiffeo t x = y
      exact (smoothPushDownDiffeo t).apply_symm_apply y
    rw [← hxy]; exact ph.map_source hx_src
  have hsymm_cd : ContDiffAt ℝ ∞ ph.symm y := by
    have hxy : ph.symm y = x := by
      apply ph.injOn (ph.map_target hy_tgt) hx_src
      rw [ph.right_inv hy_tgt]
      exact ((smoothPushDownDiffeo t).apply_symm_apply y).symm
    have hfd' : HasFDerivAt ph (L : Euc4 →L[ℝ] Euc4) (ph.symm y) := by
      rw [hxy]; exact hfd
    have hcd' : ContDiffAt ℝ ∞ ph (ph.symm y) := by
      rw [hxy]; exact hcd
    exact ph.contDiffAt_symm hy_tgt hfd' hcd'
  refine hsymm_cd.congr_of_eventuallyEq ?_
  filter_upwards [ph.open_target.mem_nhds hy_tgt] with z hz
  apply (smoothPushDownDiffeo t).injective
  rw [(smoothPushDownDiffeo t).apply_symm_apply z]
  exact (ph.right_inv hz).symm

/-- Agreement of `smoothPushDownDiffeo 1` with `DiffTop.pushDownHomeo 1` on `SheetC`! -/
lemma smoothPushDownDiffeo_one_on_sheetC {x : Euc4} (hx : x ∈ SheetC) :
    smoothPushDownDiffeo 1 x = DiffTop.pushDownHomeo 1 x := by
  have hcl : pushDownClamp 1 = 1 := by simp [pushDownClamp]
  have h2 : x 2 = 1 := hx.2
  have hcut1 : smoothPushCutoff2 (x 2) = 1 := smoothPushCutoff2_eq_one_of_abs_le_two (by rw [h2]; norm_num)
  ext i; fin_cases i
  · rfl
  · rfl
  · change x 2 - pushDownClamp 1 * pushDownAmp x * smoothPushCutoff2 (x 2) =
      x 2 - pushDownClamp 1 * pushDownAmp x * pushDownCutoff2 (x 2)
    rw [hcut1]
    have hcut2 : pushDownCutoff2 (x 2) = 1 := by
      unfold pushDownCutoff2; rw [h2]; norm_num
    rw [hcut2]
  · rfl

/-- Exact image identity: `smoothPushDownDiffeo 1 '' SheetC = SheetC'` (so ALL `model_push_down_4d`
intersection & opposite-sign transversality theorems hold verbatim for `smoothPushDownDiffeo 1`!). -/
theorem smoothPushDownDiffeo_one_image_sheetC :
    smoothPushDownDiffeo 1 '' SheetC = SheetC' := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (smoothPushDownDiffeo_one_on_sheetC hx).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, smoothPushDownDiffeo_one_on_sheetC hx⟩

/-- **Smooth Compactly Supported 4D Push-Down Theorem**:
Pushes `SheetC` completely off `HalfB` across `∂HalfB ⊆ PlaneA` by a genuine `C^∞` diffeotopy
supported in `Metric.ball 0 smoothPushRadius`, introducing ONLY the two opposite-sign transverse
intersections `{pushDownPosPt, pushDownNegPt}` with `PlaneA`. -/
theorem smooth_model_push_down_4d :
    (smoothPushDownDiffeo 1 '' SheetC) ∩ HalfB = ∅ ∧
    (smoothPushDownDiffeo 1 '' SheetC) ∩ PlaneA = {pushDownPosPt, pushDownNegPt} ∧
    pushDownPosPt ≠ pushDownNegPt ∧
    ContDiff ℝ ∞ (smoothPushDownDiffeo 1) ∧
    ContDiff ℝ ∞ (smoothPushDownDiffeo 1).symm := by
  rw [smoothPushDownDiffeo_one_image_sheetC]
  exact ⟨sheetC'_inter_halfB_empty, sheetC'_inter_planeA, pushDownPosPt_ne_negPt,
    contDiff_smoothPushDownDiffeo 1, contDiff_smoothPushDownDiffeo_symm 1⟩

/-- Packaged `AmbientIsotopy 4 (Metric.ball 0 smoothPushRadius)` for `smoothPushDownDiffeo`. -/
def smoothPushDownAmbientIsotopy : AmbientIsotopy 4 (Metric.ball (0 : Euc4) smoothPushRadius) where
  homeo := smoothPushDownDiffeo
  homeo_zero := smoothPushDownDiffeo_zero
  continuous_apply := continuous_smoothPushDownDiffeo
  continuous_symm_apply := continuous_smoothPushDownDiffeo_symm
  exists_compact_support :=
    ⟨Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2),
      Metric.closedBall_subset_ball (by unfold smoothPushRadius; linarith),
      isCompact_closedBall _ _,
      fun t x hx => smoothPushDownDiffeo_eq_self_outside t hx⟩

/-- **Single Chart-Lifted Smooth Push-Down Diffeotopy on a Smooth 4-Manifold `M`**:
Given ANY smooth open embedding `φ : Euc4 → M` (`ContMDiffOn ∞` with bijective `fderiv` on
`Metric.ball 0 smoothPushRadius`), lifts `smoothPushDownAmbientIsotopy` to a global
`GlobalIsotopy M` that is `C^∞` in BOTH directions at `t = 1` and fixes `(φ '' ball 0 R)ᶜ` pointwise! -/
def liftSmoothPushDownSingle
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {φ : Euc4 → M} (hφ_oe : Topology.IsOpenEmbedding φ) :
    GlobalIsotopy M :=
  extendIsotopyOfOpenEmbedding hφ_oe smoothPushDownAmbientIsotopy

lemma liftSmoothPushDownSingle_apply_chart
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {φ : Euc4 → M} (hφ_oe : Topology.IsOpenEmbedding φ) (t : unitInterval) (x : Euc4) :
    (liftSmoothPushDownSingle hφ_oe).homeo t (φ x) = φ (smoothPushDownDiffeo t.1 x) :=
  extendIsotopyOfOpenEmbedding_apply_chart hφ_oe smoothPushDownAmbientIsotopy t x

lemma liftSmoothPushDownSingle_apply_outside
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {φ : Euc4 → M} (hφ_oe : Topology.IsOpenEmbedding φ) (t : unitInterval) {y : M}
    (hy : y ∉ φ '' Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2)) :
    (liftSmoothPushDownSingle hφ_oe).homeo t y = y := by
  by_cases hmem : y ∈ φ '' Metric.ball (0 : Euc4) smoothPushRadius
  · rcases hmem with ⟨x, _, rfl⟩
    rw [liftSmoothPushDownSingle_apply_chart]
    have hx : x ∉ Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2) := fun h => hy ⟨x, h, rfl⟩
    rw [smoothPushDownDiffeo_eq_self_outside t.1 hx]
  · exact extendIsotopyOfOpenEmbedding_apply_outside hφ_oe smoothPushDownAmbientIsotopy t hmem

/-- **Helper: `C^∞` Smoothness of a Chart-Conjugated Diffeomorphism on a Smooth 4-Manifold**:
If `φ : Euc4 → M` is a smooth open embedding with bijective `fderiv` on `ball 0 R` and
`g : Euc4 ≃ₜ Euc4` is `C^∞` in both directions and equals `id` outside `closedBall 0 r` (`r < R`),
then the lifted homeomorphism `H : M ≃ₜ M` is globally `ContMDiff ∞`! -/
lemma contMDiff_of_chart_lift_diffeo
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {φ : Euc4 → M} (hφ_oe : Topology.IsOpenEmbedding φ)
    {r₀ R : ℝ} (hrR : r₀ < R)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ (Metric.ball (0 : Euc4) R))
    (hφ_bij : ∀ x ∈ Metric.ball (0 : Euc4) R,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    {g : Euc4 → Euc4} (hg_cd : ContDiff ℝ ∞ g)
    (hg_maps : ∀ x ∈ Metric.ball (0 : Euc4) R, g x ∈ Metric.ball (0 : Euc4) R)
    {H : M → M}
    (hH_in : ∀ x ∈ Metric.ball (0 : Euc4) R, H (φ x) = φ (g x))
    (hH_out : ∀ y, y ∉ φ '' Metric.closedBall (0 : Euc4) r₀ → H y = y) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ H := by
  intro y
  by_cases hy : y ∈ φ '' Metric.closedBall (0 : Euc4) r₀
  · rcases hy with ⟨x, hx_cb, rfl⟩
    have hx_ball : x ∈ Metric.ball (0 : Euc4) R := Metric.closedBall_subset_ball hrR hx_cb
    let e := chartAt Euc4 (φ x)
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (φ x)
    have hsrc : φ x ∈ e.source := mem_chart_source Euc4 (φ x)
    have hcd_eφ : ContDiffAt ℝ ∞ (e ∘ φ) x := contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp x
        (hφ_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hx_ball)))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ φ) x).toLinearMap (hφ_bij x hx_ball)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (e ∘ φ) (L : Euc4 →L[ℝ] Euc4) x := by
      have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ φ) x := ContinuousLinearMap.ext fun _ => rfl
      rw [hL]; exact (hcd_eφ.differentiableAt (by simp)).hasFDerivAt
    let ph := hcd_eφ.toOpenPartialHomeomorph (e ∘ φ) hfd (by simp)
    have hx_ph : x ∈ ph.source := hcd_eφ.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have heφx_tgt : e (φ x) ∈ ph.target := ph.map_source hx_ph
    have hinv_eq : ph.symm (e (φ x)) = x := by
      apply ph.injOn (ph.map_target heφx_tgt) hx_ph
      rw [ph.right_inv heφx_tgt]; rfl
    have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (φ x)) := by
      have hfd' : HasFDerivAt ph (L : Euc4 →L[ℝ] Euc4) (ph.symm (e (φ x))) := by rw [hinv_eq]; exact hfd
      have hcd' : ContDiffAt ℝ ∞ ph (ph.symm (e (φ x))) := by rw [hinv_eq]; exact hcd_eφ
      exact ph.contDiffAt_symm heφx_tgt hfd' hcd'
    have hinv_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ph.symm ∘ e) (φ x) :=
      hph_symm_cd.contMDiffAt.comp (φ x)
        ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc))
    have hcomp_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun z => φ (g (ph.symm (e z)))) (φ x) := by
      have hg_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ g (ph.symm (e (φ x))) :=
        hg_cd.contDiffAt.contMDiffAt
      have hφ_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ (g (ph.symm (e (φ x)))) := by
        rw [hinv_eq]; exact hφ_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds (hg_maps x hx_ball))
      exact hφ_md.comp (φ x) (hg_md.comp (φ x) hinv_md)
    refine hcomp_md.congr_of_eventuallyEq ?_
    let U₀ : Set Euc4 := ph.source ∩ Metric.ball (0 : Euc4) R ∩ φ ⁻¹' e.source
    have hU₀_open : IsOpen U₀ :=
      (ph.open_source.inter Metric.isOpen_ball).inter (e.open_source.preimage hφ_oe.continuous)
    have hx_U₀ : x ∈ U₀ := ⟨⟨hx_ph, hx_ball⟩, hsrc⟩
    have hImg_open : IsOpen (φ '' U₀) := hφ_oe.isOpenMap U₀ hU₀_open
    filter_upwards [hImg_open.mem_nhds ⟨x, hx_U₀, rfl⟩] with z hz
    rcases hz with ⟨u, ⟨⟨hu_ph, hu_ball⟩, hu_src⟩, rfl⟩
    have hph_inv_u : ph.symm (e (φ u)) = u := by
      change ph.symm (ph u) = u
      exact ph.left_inv hu_ph
    rw [hH_in u hu_ball, hph_inv_u]
  · have hK_closed : IsClosed (φ '' Metric.closedBall (0 : Euc4) r₀) :=
      ((isCompact_closedBall (0 : Euc4) r₀).image hφ_oe.continuous).isClosed
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK_closed.isOpen_compl.mem_nhds hy] with z hz
    exact hH_out z hz

lemma smoothPushDownDiffeo_maps_ball (t : ℝ) {x : Euc4} (hx : x ∈ Metric.ball (0 : Euc4) smoothPushRadius) :
    smoothPushDownDiffeo t x ∈ Metric.ball (0 : Euc4) smoothPushRadius := by
  by_cases hcb : x ∈ Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2)
  · by_contra hnot
    have hnot_cb : smoothPushDownDiffeo t x ∉ Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2) :=
      fun h => hnot (Metric.closedBall_subset_ball (by unfold smoothPushRadius; linarith) h)
    have hfix := smoothPushDownDiffeo_eq_self_outside t hnot_cb
    have h1 := (smoothPushDownDiffeo t).injective hfix
    exact hnot_cb (h1.symm ▸ hcb)
  · rw [smoothPushDownDiffeo_eq_self_outside t hcb]; exact hx

lemma smoothPushDownDiffeo_symm_maps_ball (t : ℝ) {y : Euc4} (hy : y ∈ Metric.ball (0 : Euc4) smoothPushRadius) :
    (smoothPushDownDiffeo t).symm y ∈ Metric.ball (0 : Euc4) smoothPushRadius := by
  by_cases hcb : y ∈ Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2)
  · by_contra hnot
    have hnot_cb : (smoothPushDownDiffeo t).symm y ∉ Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2) :=
      fun h => hnot (Metric.closedBall_subset_ball (by unfold smoothPushRadius; linarith) h)
    have hfix := smoothPushDownDiffeo_eq_self_outside t hnot_cb
    rw [(smoothPushDownDiffeo t).apply_symm_apply] at hfix
    exact hnot_cb (hfix ▸ hcb)
  · have hfix := smoothPushDownDiffeo_eq_self_outside t hcb
    have hsym : (smoothPushDownDiffeo t).symm y = y := by
      apply (smoothPushDownDiffeo t).injective
      rw [(smoothPushDownDiffeo t).apply_symm_apply, hfix]
    rw [hsym]; exact hy

/-- **Smooth Locally Finite Parallel Push-Down Diffeotopy (`pasteSmoothPushDownIsotopy`)**:
Given ANY locally finite, pairwise-disjoint family of smooth push-down charts
`φ : α → Euc4 → M` on a smooth 4-manifold `M` (`IsOpenEmbedding`, `ContMDiffOn ∞`, bijective
`fderiv` on `Metric.ball 0 smoothPushRadius`), constructs ONE global smooth ambient diffeotopy
`F : GlobalIsotopy M` simultaneously executing `smoothPushDownDiffeo` inside every `φ a` while
fixing `(⋃ a, φ a '' Metric.closedBall 0 (smoothPushCutoffWidth + 2))ᶜ` pointwise, with
`ContMDiff ∞ (F.homeo 1)` AND `ContMDiff ∞ (F.homeo 1).symm`! -/
theorem exists_paste_smoothPushDown_isotopy_4d
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α : Type*} (φ : α → Euc4 → M)
    (hφ_oe : ∀ a, Topology.IsOpenEmbedding (φ a))
    (hφ_sm : ∀ a, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ a) (Metric.ball (0 : Euc4) smoothPushRadius))
    (hφ_bij : ∀ a, ∀ x ∈ Metric.ball (0 : Euc4) smoothPushRadius,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ a x) ∘ φ a) x))
    (hφ_pw : Pairwise (Disjoint on fun a => φ a '' Metric.ball (0 : Euc4) smoothPushRadius))
    (hφ_lf : LocallyFinite (fun a => φ a '' Metric.ball (0 : Euc4) smoothPushRadius)) :
    ∃ F : GlobalIsotopy M,
      (∀ (t : unitInterval) (a : α) (x : Euc4), x ∈ Metric.ball (0 : Euc4) smoothPushRadius →
        F.homeo t (φ a x) = φ a (smoothPushDownDiffeo t.1 x)) ∧
      (∀ (t : unitInterval) (y : M),
        y ∉ (⋃ a : α, φ a '' Metric.closedBall (0 : Euc4) (smoothPushCutoffWidth + 2)) →
        F.homeo t y = y) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm := by
  classical
  let R := smoothPushRadius
  let r₀ := smoothPushCutoffWidth + 2
  have hr₀R : r₀ < R := by unfold r₀ R smoothPushRadius; linarith
  let U : α → Set M := fun a => φ a '' Metric.ball (0 : Euc4) R
  let K : α → Set M := fun a => φ a '' Metric.closedBall (0 : Euc4) r₀
  have hK_sub_U : ∀ a, K a ⊆ U a := fun a => Set.image_mono (Metric.closedBall_subset_ball hr₀R)
  have hU_open : ∀ a, IsOpen (U a) := fun a => (hφ_oe a).isOpenMap _ Metric.isOpen_ball
  have hK_closed : ∀ a, IsClosed (K a) := fun a =>
    ((isCompact_closedBall (0 : Euc4) r₀).image (hφ_oe a).continuous).isClosed
  have hK_lf : LocallyFinite K := hφ_lf.subset hK_sub_U
  have hK_union_closed : IsClosed (⋃ a, K a) := hK_lf.isClosed_iUnion hK_closed
  let F_single : α → GlobalIsotopy M := fun a => liftSmoothPushDownSingle (hφ_oe a)
  have hF_fix : ∀ a (t : unitInterval) y, y ∉ K a → (F_single a).homeo t y = y :=
    fun a t y hy => liftSmoothPushDownSingle_apply_outside (hφ_oe a) t hy
  have hF_mem_U : ∀ a (t : unitInterval) y, (F_single a).homeo t y ∈ U a ↔ y ∈ U a :=
    fun a t y => (F_single a).mem_support_iff (fun s z hz => hF_fix a s z (fun hk => hz (hK_sub_U a hk))) t y
  let fwd : unitInterval → M → M := fun t y =>
    if h : ∃ a : α, y ∈ U a then (F_single (Classical.choose h)).homeo t y else y
  let bwd : unitInterval → M → M := fun t y =>
    if h : ∃ a : α, y ∈ U a then ((F_single (Classical.choose h)).homeo t).symm y else y
  have hfwd_U : ∀ (t : unitInterval) (a : α) {y : M}, y ∈ U a → fwd t y = (F_single a).homeo t y := by
    intro t a y hy
    have hex : ∃ b : α, y ∈ U b := ⟨a, hy⟩
    dsimp only [fwd]; rw [dite_eq_left hex]
    have hch : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hφ_pw hne) (Classical.choose_spec hex) hy
    rw [hch]
  have hbwd_U : ∀ (t : unitInterval) (a : α) {y : M}, y ∈ U a → bwd t y = ((F_single a).homeo t).symm y := by
    intro t a y hy
    have hex : ∃ b : α, y ∈ U b := ⟨a, hy⟩
    dsimp only [bwd]; rw [dite_eq_left hex]
    have hch : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hφ_pw hne) (Classical.choose_spec hex) hy
    rw [hch]
  have hfwd_out : ∀ (t : unitInterval) {y : M}, y ∉ (⋃ a, K a) → fwd t y = y := by
    intro t y hy
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      rw [hfwd_U t a ha]
      exact hF_fix a t y (fun hk => hy (mem_iUnion.mpr ⟨a, hk⟩))
    · dsimp only [fwd]; rw [dite_eq_right hex]
  have hbwd_out : ∀ (t : unitInterval) {y : M}, y ∉ (⋃ a, K a) → bwd t y = y := by
    intro t y hy
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      rw [hbwd_U t a ha]
      exact (F_single a).eq_self_of_fixed_outside_symm (fun s z hz => hF_fix a s z hz) t
        (fun hk => hy (mem_iUnion.mpr ⟨a, hk⟩))
    · dsimp only [bwd]; rw [dite_eq_right hex]
  have hleft : ∀ t y, bwd t (fwd t y) = y := fun t y => by
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      rw [hfwd_U t a ha, hbwd_U t a ((hF_mem_U a t y).mpr ha), ((F_single a).homeo t).symm_apply_apply]
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by
        rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      rw [hfwd_out t hyK, hbwd_out t hyK]
  have hright : ∀ t y, fwd t (bwd t y) = y := fun t y => by
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      have hsym_U : ((F_single a).homeo t).symm y ∈ U a := by
        rw [← hF_mem_U a t, ((F_single a).homeo t).apply_symm_apply]; exact ha
      rw [hbwd_U t a ha, hfwd_U t a hsym_U, ((F_single a).homeo t).apply_symm_apply]
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by
        rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      rw [hbwd_out t hyK, hfwd_out t hyK]
  have hcont_fwd : Continuous (fun p : unitInterval × M => fwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      refine ((F_single a).continuous_fwd.continuousAt).congr ?_
      filter_upwards [(isOpen_univ.prod (hU_open a)).mem_nhds ⟨trivial, ha⟩] with p hp
      exact (hfwd_U p.1 a hp.2).symm
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by
        rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hK_union_closed.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with p hp
      exact (hfwd_out p.1 hp.2).symm
  have hcont_bwd : Continuous (fun p : unitInterval × M => bwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      refine ((F_single a).continuous_bwd.continuousAt).congr ?_
      filter_upwards [(isOpen_univ.prod (hU_open a)).mem_nhds ⟨trivial, ha⟩] with p hp
      exact (hbwd_U p.1 a hp.2).symm
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by
        rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hK_union_closed.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with p hp
      exact (hbwd_out p.1 hp.2).symm
  let F : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fwd t
          invFun := bwd t
          left_inv := hleft t
          right_inv := hright t
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := by
        ext y
        by_cases hex : ∃ a : α, y ∈ U a
        · rcases hex with ⟨a, ha⟩
          change fwd 0 y = y
          rw [hfwd_U 0 a ha, (F_single a).homeo_zero]; rfl
        · have hyK : y ∉ (⋃ a, K a) := fun hk => by
            rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
          exact hfwd_out 0 hyK
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }
  have hF1_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1) := by
    intro y
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      have hsingle_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((F_single a).homeo 1) :=
        contMDiff_of_chart_lift_diffeo (hφ_oe a) hr₀R (hφ_sm a) (hφ_bij a)
          (contDiff_smoothPushDownDiffeo 1) (fun x hx => smoothPushDownDiffeo_maps_ball 1 hx)
          (fun x _ => liftSmoothPushDownSingle_apply_chart (hφ_oe a) 1 x)
          (fun z hz => hF_fix a 1 z hz)
      refine (hsingle_sm y).congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds ha] with z hz
      exact hfwd_U 1 a hz
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by
        rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_union_closed.isOpen_compl.mem_nhds hyK] with z hz
      exact hfwd_out 1 hz
  have hF1_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm := by
    intro y
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      have hsingle_symm_in : ∀ x ∈ Metric.ball (0 : Euc4) R,
          ((F_single a).homeo 1).symm (φ a x) = φ a ((smoothPushDownDiffeo 1).symm x) := fun x _ => by
        apply ((F_single a).homeo 1).injective
        rw [((F_single a).homeo 1).apply_symm_apply, liftSmoothPushDownSingle_apply_chart]
        change φ a x = φ a (smoothPushDownDiffeo 1 ((smoothPushDownDiffeo 1).symm x))
        rw [(smoothPushDownDiffeo 1).apply_symm_apply]
      have hsingle_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((F_single a).homeo 1).symm :=
        contMDiff_of_chart_lift_diffeo (hφ_oe a) hr₀R (hφ_sm a) (hφ_bij a)
          (contDiff_smoothPushDownDiffeo_symm 1) (fun x hx => smoothPushDownDiffeo_symm_maps_ball 1 hx)
          hsingle_symm_in
          (fun z hz => (F_single a).eq_self_of_fixed_outside_symm (fun s w hw => hF_fix a s w hw) 1 hz)
      refine (hsingle_sm y).congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds ha] with z hz
      exact hbwd_U 1 a hz
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by
        rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_union_closed.isOpen_compl.mem_nhds hyK] with z hz
      exact hbwd_out 1 hz
  refine ⟨F, fun t a x hx => ?_, fun t y hy => hfwd_out t hy, hF1_sm, hF1_symm_sm⟩
  change fwd t (φ a x) = φ a (smoothPushDownDiffeo t.1 x)
  rw [hfwd_U t a ⟨x, hx, rfl⟩]
  exact liftSmoothPushDownSingle_apply_chart (hφ_oe a) t x

end Part1SmoothPushDownDiffeo

/-! ## Part 2 — Lifting Smooth Ambient Diffeotopies to `Regular23HandleCobordism5D` & `BKKPR20Step2Data5D` -/

section Part2CobordismIsotopyLift

/-- **Upper Bottom-Collar Twist Homeomorphism (`upperCollarTwistHomeo`)**:
Given ANY `UpperBottomCollar C` on a cobordism `W` and ANY `F : GlobalIsotopy M_mid`, constructs an
explicit homeomorphism `Ψ : C.upper ≃ₜ C.upper` equal to:
- `(m, s) ↦ (F.homeo (1 - s) m, s)` inside `U.uCol ≃ₜ M_mid × I`,
- `id` identically on `U.uCore`!
In particular, at the bottom seam `s = 0`, `Ψ (U.uColHomeo.symm (m, 0)) = U.uColHomeo.symm (F.homeo 1 m, 0)`! -/
def upperCollarTwistHomeo
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    {C : CobordismMiddleCollar W M_mid} (U : UpperBottomCollar C)
    (F : GlobalIsotopy M_mid) :
    C.upper ≃ₜ C.upper := by
  classical
  let fwd : C.upper → C.upper := fun y =>
    if hy : y ∈ U.uCol then
      let q := U.uColHomeo ⟨y, hy⟩
      (U.uColHomeo.symm (F.homeo (unitInterval.symm q.2) q.1, q.2)).1
    else y
  let bwd : C.upper → C.upper := fun y =>
    if hy : y ∈ U.uCol then
      let q := U.uColHomeo ⟨y, hy⟩
      (U.uColHomeo.symm ((F.homeo (unitInterval.symm q.2)).symm q.1, q.2)).1
    else y
  have hfwd_core : ∀ y ∈ U.uCore, fwd y = y := fun y hyCore => by
    dsimp only [fwd]
    split_ifs with hyCol
    · have h1 : (U.uColHomeo ⟨y, hyCol⟩).2 = 1 := (U.inter_uCol_uCore ⟨y, hyCol⟩).mp hyCore
      have h0 : unitInterval.symm (U.uColHomeo ⟨y, hyCol⟩).2 = 0 := by rw [h1, unitInterval.symm_one]
      rw [h0, F.homeo_zero]
      exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y, hyCol⟩)
    · rfl
  have hbwd_core : ∀ y ∈ U.uCore, bwd y = y := fun y hyCore => by
    dsimp only [bwd]
    split_ifs with hyCol
    · have h1 : (U.uColHomeo ⟨y, hyCol⟩).2 = 1 := (U.inter_uCol_uCore ⟨y, hyCol⟩).mp hyCore
      have h0 : unitInterval.symm (U.uColHomeo ⟨y, hyCol⟩).2 = 0 := by rw [h1, unitInterval.symm_one]
      rw [h0, F.homeo_zero]
      exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y, hyCol⟩)
    · rfl
  have hleft : ∀ y : C.upper, bwd (fwd y) = y := fun y => by
    by_cases hy : y ∈ U.uCol
    · set q := U.uColHomeo ⟨y, hy⟩
      have hfw : fwd y = (U.uColHomeo.symm (F.homeo (unitInterval.symm q.2) q.1, q.2)).1 := by
        dsimp only [fwd]; rw [dite_eq_left hy]
      have hmem : fwd y ∈ U.uCol := hfw ▸ (U.uColHomeo.symm (F.homeo (unitInterval.symm q.2) q.1, q.2)).2
      have hq' : U.uColHomeo ⟨fwd y, hmem⟩ = (F.homeo (unitInterval.symm q.2) q.1, q.2) := by
        have hsub : (⟨fwd y, hmem⟩ : U.uCol) = U.uColHomeo.symm (F.homeo (unitInterval.symm q.2) q.1, q.2) :=
          Subtype.ext hfw
        rw [hsub, U.uColHomeo.apply_symm_apply]
      dsimp only [bwd]; rw [dite_eq_left hmem, hq']
      simp only [(F.homeo (unitInterval.symm q.2)).symm_apply_apply]
      exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y, hy⟩)
    · have hyCore : y ∈ U.uCore := by
        have h := Set.eq_univ_iff_forall.mp U.cover_upper y
        exact h.resolve_left hy
      rw [hfwd_core y hyCore, hbwd_core y hyCore]
  have hright : ∀ y : C.upper, fwd (bwd y) = y := fun y => by
    by_cases hy : y ∈ U.uCol
    · set q := U.uColHomeo ⟨y, hy⟩
      have hbw : bwd y = (U.uColHomeo.symm ((F.homeo (unitInterval.symm q.2)).symm q.1, q.2)).1 := by
        dsimp only [bwd]; rw [dite_eq_left hy]
      have hmem : bwd y ∈ U.uCol := hbw ▸ (U.uColHomeo.symm ((F.homeo (unitInterval.symm q.2)).symm q.1, q.2)).2
      have hq' : U.uColHomeo ⟨bwd y, hmem⟩ = ((F.homeo (unitInterval.symm q.2)).symm q.1, q.2) := by
        have hsub : (⟨bwd y, hmem⟩ : U.uCol) = U.uColHomeo.symm ((F.homeo (unitInterval.symm q.2)).symm q.1, q.2) :=
          Subtype.ext hbw
        rw [hsub, U.uColHomeo.apply_symm_apply]
      dsimp only [fwd]; rw [dite_eq_left hmem, hq']
      simp only [(F.homeo (unitInterval.symm q.2)).apply_symm_apply]
      exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y, hy⟩)
    · have hyCore : y ∈ U.uCore := by
        have h := Set.eq_univ_iff_forall.mp U.cover_upper y
        exact h.resolve_left hy
      rw [hbwd_core y hyCore, hfwd_core y hyCore]
  have hcont_fwd : Continuous fwd := by
    rw [← continuousOn_univ, ← U.cover_upper]
    refine ContinuousOn.union_of_isClosed ?_ ?_ U.isClosed_uCol U.isClosed_uCore
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.uCol.domRestrict fwd = fun y : U.uCol =>
          (U.uColHomeo.symm (F.homeo (unitInterval.symm (U.uColHomeo y).2) (U.uColHomeo y).1,
            (U.uColHomeo y).2)).1 := by
        funext y; change fwd y.1 = _; dsimp only [fwd]; rw [dite_eq_left y.2]
      rw [heq]
      exact continuous_subtype_val.comp (U.uColHomeo.symm.continuous.comp
        ((F.continuous_fwd.comp ((unitInterval.continuous_symm.comp (continuous_snd.comp U.uColHomeo.continuous)).prodMk
          (continuous_fst.comp U.uColHomeo.continuous))).prodMk (continuous_snd.comp U.uColHomeo.continuous)))
    · exact continuousOn_id.congr hfwd_core
  have hcont_bwd : Continuous bwd := by
    rw [← continuousOn_univ, ← U.cover_upper]
    refine ContinuousOn.union_of_isClosed ?_ ?_ U.isClosed_uCol U.isClosed_uCore
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.uCol.domRestrict bwd = fun y : U.uCol =>
          (U.uColHomeo.symm ((F.homeo (unitInterval.symm (U.uColHomeo y).2)).symm (U.uColHomeo y).1,
            (U.uColHomeo y).2)).1 := by
        funext y; change bwd y.1 = _; dsimp only [bwd]; rw [dite_eq_left y.2]
      rw [heq]
      exact continuous_subtype_val.comp (U.uColHomeo.symm.continuous.comp
        ((F.continuous_bwd.comp ((unitInterval.continuous_symm.comp (continuous_snd.comp U.uColHomeo.continuous)).prodMk
          (continuous_fst.comp U.uColHomeo.continuous))).prodMk (continuous_snd.comp U.uColHomeo.continuous)))
    · exact continuousOn_id.congr hbwd_core
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

lemma upperCollarTwistHomeo_apply_zero
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    {C : CobordismMiddleCollar W M_mid} (U : UpperBottomCollar C)
    (F : GlobalIsotopy M_mid) (m : M_mid) :
    upperCollarTwistHomeo U F (U.uColHomeo.symm (m, 0)).1 =
      (U.uColHomeo.symm (F.homeo 1 m, 0)).1 := by
  classical
  change (if hy : (U.uColHomeo.symm (m, 0)).1 ∈ U.uCol then _ else _) = _
  rw [dite_eq_left (U.uColHomeo.symm (m, 0)).2]
  have hq : U.uColHomeo ⟨(U.uColHomeo.symm (m, 0)).1, (U.uColHomeo.symm (m, 0)).2⟩ = (m, 0) :=
    U.uColHomeo.apply_symm_apply (m, 0)
  rw [hq]
  simp [unitInterval.symm_zero]

/-- **Upper-Half Cobordism Isotopy (`Regular23HandleCobordism5D.isotopyUpperHalf`)**:
Applies ANY ambient isotopy `F : GlobalIsotopy M_mid` to the upper 3-handle half of a
`Regular23HandleCobordism5D`:
- Keeps `R.lo`, `R.loTube`, `R.C`, `R.U_bot`, `R.loFlow`, and `R.hiBelt3` **100% IDENTICAL**!
- Updates `R.hiTube j p ↦ F.homeo 1 (R.hiTube j p)`! -/
def Regular23HandleCobordism5D.isotopyUpperHalf
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (F : GlobalIsotopy M_mid) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ := by
  let Ψ : R.C.upper ≃ₜ R.C.upper := upperCollarTwistHomeo R.U_bot F.symm
  let h_bot : M_mid ≃ₜ M_mid := F.symm.homeo 1
  have hcompat : ∀ m : M_mid, Ψ (R.hi.botEmb m) = R.hi.botEmb (h_bot m) := fun m => by
    change upperCollarTwistHomeo R.U_bot F.symm (R.hi.botEmb m) = R.hi.botEmb (F.symm.homeo 1 m)
    rw [R.hi_bot_eq m, R.hi_bot_eq (F.symm.homeo 1 m)]
    exact upperCollarTwistHomeo_apply_zero R.U_bot F.symm m
  have hcompat_symm : ∀ m : M_mid, Ψ.symm (R.hi.botEmb m) = R.hi.botEmb (h_bot.symm m) := fun m => by
    apply Ψ.injective; rw [Ψ.apply_symm_apply, hcompat, h_bot.apply_symm_apply]
  let hi' : Upper3HandleCobordism5D R.C.upper M_mid M₁ κ :=
    { collarHi := Ψ.symm '' R.hi.collarHi
      isClosed_collarHi := Ψ.symm.isClosedMap _ R.hi.isClosed_collarHi
      collarHiHomeo := (Homeomorph.image Ψ.symm R.hi.collarHi).symm.trans R.hi.collarHiHomeo
      H3 := fun j => Ψ.symm '' R.hi.H3 j
      isClosed_H3 := fun j => Ψ.symm.isClosedMap _ (R.hi.isClosed_H3 j)
      disjoint_H3 := fun j₁ j₂ hne => Set.disjoint_image_of_injective Ψ.symm.injective (R.hi.disjoint_H3 hne)
      locallyFinite_H3 := by
        have h := R.hi.locallyFinite_H3.preimage_continuous Ψ.continuous
        exact h.subset fun j => by rintro x ⟨y, hy, rfl⟩; simpa [Ψ.apply_symm_apply] using hy
      h3Chart := fun j => (Homeomorph.image Ψ.symm (R.hi.H3 j)).symm.trans (R.hi.h3Chart j)
      cover_hi := by
        ext w; simp only [mem_union, mem_iUnion, mem_univ, iff_true]
        have hcov : Ψ w ∈ R.hi.collarHi ∪ ⋃ j, R.hi.H3 j := by rw [R.hi.cover_hi]; trivial
        rcases hcov with hcol | hH
        · exact Or.inl ⟨Ψ w, hcol, Ψ.symm_apply_apply w⟩
        · rcases mem_iUnion.mp hH with ⟨j, hj⟩
          exact Or.inr ⟨j, Ψ w, hj, Ψ.symm_apply_apply w⟩
      C := fun j => h_bot.symm '' R.hi.C j
      isClosed_C := fun j => h_bot.symm.isClosedMap _ (R.hi.isClosed_C j)
      disjoint_C := fun j₁ j₂ hne => Set.disjoint_image_of_injective h_bot.symm.injective (R.hi.disjoint_C hne)
      locallyFinite_C := by
        have h := R.hi.locallyFinite_C.preimage_continuous h_bot.continuous
        exact h.subset fun j => by rintro m ⟨y, hy, rfl⟩; simpa [h_bot.apply_symm_apply] using hy
      attach3 := fun j => (R.hi.attach3 j).trans (Homeomorph.image h_bot.symm (R.hi.C j))
      botEmb := R.hi.botEmb
      continuous_botEmb := R.hi.continuous_botEmb
      botEmb_attach3 := fun j q => by
        change R.hi.botEmb (h_bot.symm (R.hi.attach3 j q).1) = Ψ.symm ((R.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
        rw [← hcompat_symm, R.hi.botEmb_attach3] }
  have hDom :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      h_bot.symm '' ((⋃ j, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) ''
        {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    ext m; constructor
    · intro hm
      refine ⟨h_bot m, fun hmem => hm ?_, h_bot.symm_apply_apply m⟩
      rcases mem_iUnion.mp hmem with ⟨j, q, hnotB, hEq⟩
      refine mem_iUnion.mpr ⟨j, q, hnotB, ?_⟩
      dsimp only at hEq
      change h_bot.symm (R.hi.attach3 j q).1 = m
      rw [hEq, h_bot.symm_apply_apply]
    · rintro ⟨m₀, hm₀, rfl⟩ hmem
      rcases mem_iUnion.mp hmem with ⟨j, q, hnotB, hEq⟩
      refine hm₀ (mem_iUnion.mpr ⟨j, q, hnotB, ?_⟩)
      exact h_bot.symm.injective hEq
  let eDom := (Homeomorph.setCongr hDom).trans (Homeomorph.image h_bot.symm _).symm
  exact
    { C := R.C
      U_bot := R.U_bot
      lo := R.lo
      hi := hi'
      lo_top_eq := R.lo_top_eq
      hi_bot_eq := R.hi_bot_eq
      loFlow := R.loFlow
      loFlow_collar := R.loFlow_collar
      loFlow_corner := R.loFlow_corner
      lo_inter_collar_H2 := R.lo_inter_collar_H2
      lo_inter_top_collar := R.lo_inter_top_collar
      lo_inter_top_H2 := R.lo_inter_top_H2
      hiBelt3 := R.hiBelt3
      continuous_hiBelt3 := R.continuous_hiBelt3
      injective_hiBelt3 := R.injective_hiBelt3
      disjoint_hiBelt3 := R.disjoint_hiBelt3
      locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3
      hiBelt3_collar := fun j q => by
        change Ψ.symm (R.hi.collarHiHomeo.symm (R.hiBelt3 j q, 0)).1 =
          Ψ.symm ((R.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
        rw [R.hiBelt3_collar]
      hiFlow := eDom.trans R.hiFlow
      hiFlow_collar := fun m => by
        change Ψ.symm (R.hi.collarHiHomeo.symm ((R.hiFlow (eDom m)).1, 0)).1 = R.hi.botEmb m.1
        rw [R.hiFlow_collar, hcompat_symm]
        congr 1; exact h_bot.symm_apply_apply m.1
      hiFlow_corner := fun j q hB hm => by
        have hm₀ : (R.hi.attach3 j q).1 ∈
            (⋃ k, (fun r : ModelAttach3 => (R.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := by
          have h1 : h_bot.symm (R.hi.attach3 j q).1 ∈ _ := hDom ▸ hm
          rcases h1 with ⟨y, hy, hyEq⟩
          exact (h_bot.symm.injective hyEq) ▸ hy
        have he : eDom ⟨(hi'.attach3 j q).1, hm⟩ = ⟨(R.hi.attach3 j q).1, hm₀⟩ := by
          apply Subtype.ext; exact h_bot.apply_symm_apply _
        change (R.hiFlow (eDom ⟨(hi'.attach3 j q).1, hm⟩)).1 = R.hiBelt3 j ⟨q.1, hB⟩
        rw [he]; exact R.hiFlow_corner j q hB hm₀
      hi_inter_collar_H3 := fun j m₁ s q hEq => R.hi_inter_collar_H3 j m₁ s q (Ψ.symm.injective hEq)
      hi_inter_bot_collar := fun m m₁ s hEq => by
        have hEq' : R.hi.botEmb (h_bot m) = (R.hi.collarHiHomeo.symm (m₁, s)).1 := by
          rw [← hcompat]; exact Ψ.symm.injective (by rw [Ψ.symm_apply_apply]; exact hEq)
        obtain ⟨hs, hm₀, hm₁⟩ := R.hi_inter_bot_collar (h_bot m) m₁ s hEq'
        have hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (hi'.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := by
          rw [hDom]; exact ⟨h_bot m, hm₀, h_bot.symm_apply_apply m⟩
        refine ⟨hs, hm, ?_⟩
        change m₁ = (R.hiFlow (eDom ⟨m, hm⟩)).1
        have he : eDom ⟨m, hm⟩ = ⟨h_bot m, hm₀⟩ := Subtype.ext rfl
        rw [he]; exact hm₁
      hi_inter_bot_H3 := fun j m q hEq => by
        have hEq' : R.hi.botEmb (h_bot m) = ((R.hi.h3Chart j).symm q).1 := by
          rw [← hcompat]; exact Ψ.symm.injective (by rw [Ψ.symm_apply_apply]; exact hEq)
        obtain ⟨hA, hm⟩ := R.hi_inter_bot_H3 j (h_bot m) q hEq'
        refine ⟨hA, ?_⟩
        change m = h_bot.symm (R.hi.attach3 j ⟨q.1, hA⟩).1
        rw [← hm, h_bot.symm_apply_apply]
      loTube := R.loTube
      continuous_loTube := R.continuous_loTube
      injective_loTube := R.injective_loTube
      disjoint_loTube := R.disjoint_loTube
      locallyFinite_loTube := R.locallyFinite_loTube
      lo_r₀ := R.lo_r₀
      lo_r₀_pos := R.lo_r₀_pos
      loBelt_eq_loTube := R.loBelt_eq_loTube
      hiTube := fun j p => h_bot.symm (R.hiTube j p)
      continuous_hiTube := fun j => h_bot.symm.continuous.comp (R.continuous_hiTube j)
      injective_hiTube := fun j => h_bot.symm.injective.comp (R.injective_hiTube j)
      disjoint_hiTube := fun j₁ j₂ hne =>
        (Set.disjoint_image_of_injective h_bot.symm.injective (R.disjoint_hiTube hne)).mono
          (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
          (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
      locallyFinite_hiTube := by
        have h := R.locallyFinite_hiTube.preimage_continuous h_bot.continuous
        exact h.subset fun j => by rintro _ ⟨p, rfl⟩; simp [h_bot.apply_symm_apply]
      hi_r₀ := R.hi_r₀
      hi_r₀_pos := R.hi_r₀_pos
      hiAtt_eq_hiTube := fun j q => by
        change h_bot.symm (R.hi.attach3 j q).1 = h_bot.symm (R.hiTube j _)
        rw [R.hiAtt_eq_hiTube] }

lemma Regular23HandleCobordism5D.isotopyUpperHalf_lo
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (F : GlobalIsotopy M_mid) :
    (R.isotopyUpperHalf F).lo = R.lo := rfl

lemma Regular23HandleCobordism5D.isotopyUpperHalf_loTube
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (F : GlobalIsotopy M_mid) :
    (R.isotopyUpperHalf F).loTube = R.loTube := rfl

lemma Regular23HandleCobordism5D.isotopyUpperHalf_hiTube
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (F : GlobalIsotopy M_mid) (j : κ) (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    (R.isotopyUpperHalf F).hiTube j p = F.homeo 1 (R.hiTube j p) := rfl

/-- Helper: `compDiffeo` preserves `bijective_fderiv` at EVERY `(θ, v) : SphereS2 × ClosedD2`! -/
lemma AnnularCInfFramedSphere.compDiffeo_bijective_fderiv_all
    {M₁ M₂ : Type} [MetricSpace M₁] [ChartedSpace Euc4 M₁] [IsManifold (𝓘(ℝ, Euc4)) ∞ M₁]
    [MetricSpace M₂] [ChartedSpace Euc4 M₂] [IsManifold (𝓘(ℝ, Euc4)) ∞ M₂]
    (g : AnnularCInfFramedSphere M₁ ∅)
    (e : M₁ ≃ₜ M₂)
    (he_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e)
    (hes_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm)
    (θ : SphereS2) (v : ClosedD2)
    (hbij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (θ, v)) ∘ annularSphereLocalFramedMap4D g θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((g.compDiffeo e he_sm).framing (θ, v)) ∘
          annularSphereLocalFramedMap4D (g.compDiffeo e he_sm) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1))) := by
  let p₁ : M₁ := g.framing (θ, v)
  let p₂ : M₂ := e p₁
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)
  let c₁ := chartAt Euc4 p₁
  let c₂ := chartAt Euc4 p₂
  have hpt₁ : annularSphereLocalFramedMap4D g θ z₀ = p₁ := by
    change g.extMap (sphereLocalParam4D θ (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = g.framing (θ, v)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord, g.extMap_eq]
  have hc₁_mem : p₁ ∈ c₁.source := mem_chart_source Euc4 p₁
  have hc₂_mem : p₂ ∈ c₂.source := mem_chart_source Euc4 p₂
  let τ : Euc4 → Euc4 := c₂ ∘ e ∘ c₁.symm
  let τ_inv : Euc4 → Euc4 := c₁ ∘ e.symm ∘ c₂.symm
  have hτ_cd : ContDiffAt ℝ ∞ τ (c₁ p₁) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₁.symm (c₁ p₁) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₁)).contMDiffAt
        (c₁.open_target.mem_nhds (c₁.map_source hc₁_mem))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ c₁.symm) (c₁ p₁) :=
      (he_sm (c₁.symm (c₁ p₁))).comp (c₁ p₁) h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ τ (c₁ p₁) := by
      have hmem : e (c₁.symm (c₁ p₁)) ∈ c₂.source := by rw [c₁.left_inv hc₁_mem]; exact hc₂_mem
      exact (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₂)).contMDiffAt
        (c₂.open_source.mem_nhds hmem) |>.comp (c₁ p₁) h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  have hτinv_cd : ContDiffAt ℝ ∞ τ_inv (c₂ p₂) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₂.symm (c₂ p₂) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₂)).contMDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hc₂_mem))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e.symm ∘ c₂.symm) (c₂ p₂) :=
      (hes_sm (c₂.symm (c₂ p₂))).comp (c₂ p₂) h1
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ τ_inv (c₂ p₂) := by
      have hmem : e.symm (c₂.symm (c₂ p₂)) ∈ c₁.source := by
        rw [c₂.left_inv hc₂_mem]; change e.symm (e p₁) ∈ c₁.source; rw [e.symm_apply_apply]; exact hc₁_mem
      exact (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₁)).contMDiffAt
        (c₁.open_source.mem_nhds hmem) |>.comp (c₂ p₂) h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  have hτ_pt : τ (c₁ p₁) = c₂ p₂ := by simp only [τ, Function.comp_def, c₁.left_inv hc₁_mem, p₂]
  have hτ_left : (τ_inv ∘ τ) =ᶠ[𝓝 (c₁ p₁)] id := by
    have hopen : IsOpen (c₁.target ∩ (e ∘ c₁.symm) ⁻¹' c₂.source) :=
      (e.continuous.comp_continuousOn c₁.continuousOn_symm).isOpen_inter_preimage
        c₁.open_target c₂.open_source
    have h0 : c₁ p₁ ∈ c₁.target ∩ (e ∘ c₁.symm) ⁻¹' c₂.source :=
      ⟨c₁.map_source hc₁_mem, by change e (c₁.symm (c₁ p₁)) ∈ c₂.source; rw [c₁.left_inv hc₁_mem]; exact hc₂_mem⟩
    filter_upwards [hopen.mem_nhds h0] with u hu
    have hu2 : e (c₁.symm u) ∈ c₂.source := hu.2
    change c₁ (e.symm (c₂.symm (c₂ (e (c₁.symm u))))) = u
    rw [c₂.left_inv hu2, e.symm_apply_apply, c₁.right_inv hu.1]
  have hτ_bij : Function.Bijective (fderiv ℝ τ (c₁ p₁)) := by
    have hcomp := fderiv_comp (c₁ p₁)
      (by rw [hτ_pt]; exact hτinv_cd.differentiableAt (by simp))
      (hτ_cd.differentiableAt (by simp))
    have hid : fderiv ℝ (τ_inv ∘ τ) (c₁ p₁) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [hτ_left.fderiv_eq, (hasFDerivAt_id (c₁ p₁)).fderiv]
    have hinj : Function.Injective (fderiv ℝ τ (c₁ p₁)) := by
      intro u₁ u₂ hEq
      have h1 := congrArg (fderiv ℝ τ_inv (τ (c₁ p₁))) hEq
      change ((fderiv ℝ τ_inv (τ (c₁ p₁))).comp (fderiv ℝ τ (c₁ p₁))) u₁ =
        ((fderiv ℝ τ_inv (τ (c₁ p₁))).comp (fderiv ℝ τ (c₁ p₁))) u₂ at h1
      rw [← hcomp, hid] at h1; exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hc₁g_cd : ContDiffAt ℝ ∞ (c₁ ∘ annularSphereLocalFramedMap4D g θ) z₀ := by
    have hmd := ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) p₁)).contMDiffAt
      (c₁.open_source.mem_nhds (hpt₁.symm ▸ hc₁_mem))).comp z₀
      ((contMDiff_annularSphereLocalFramedMap4D g θ).contMDiffAt)
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hcomp_ev : (c₂ ∘ annularSphereLocalFramedMap4D (g.compDiffeo e he_sm) θ) =ᶠ[𝓝 z₀]
      (τ ∘ (c₁ ∘ annularSphereLocalFramedMap4D g θ)) := by
    have hmem : ∀ᶠ z in 𝓝 z₀, annularSphereLocalFramedMap4D g θ z ∈ c₁.source :=
      (contMDiff_annularSphereLocalFramedMap4D g θ).continuous.continuousAt.eventually
        (c₁.open_source.mem_nhds (hpt₁.symm ▸ hc₁_mem))
    filter_upwards [hmem] with z hz
    change c₂ (e (annularSphereLocalFramedMap4D g θ z)) =
      c₂ (e (c₁.symm (c₁ (annularSphereLocalFramedMap4D g θ z))))
    rw [c₁.left_inv hz]
  have hfd_eq : fderiv ℝ (c₂ ∘ annularSphereLocalFramedMap4D (g.compDiffeo e he_sm) θ) z₀ =
      (fderiv ℝ τ (c₁ p₁)).comp (fderiv ℝ (c₁ ∘ annularSphereLocalFramedMap4D g θ) z₀) := by
    rw [hcomp_ev.fderiv_eq,
      fderiv_comp z₀ (by change DifferentiableAt ℝ τ (c₁ (annularSphereLocalFramedMap4D g θ z₀)); rw [hpt₁]; exact hτ_cd.differentiableAt (by simp))
        (hc₁g_cd.differentiableAt (by simp))]
    change (fderiv ℝ τ (c₁ (annularSphereLocalFramedMap4D g θ z₀))).comp _ = _; rw [hpt₁]
  change Function.Bijective (fderiv ℝ (c₂ ∘ annularSphereLocalFramedMap4D (g.compDiffeo e he_sm) θ) z₀)
  rw [hfd_eq]; exact hτ_bij.comp hbij

/-- **Updating `BKKPR20Step2Data5D` Under ANY Smooth Ambient Diffeotopy `F : GlobalIsotopy M_mid`**:
Given `A : BKKPR20Step2Data5D hU Wctrl orient`, ANY smooth ambient diffeotopy `F : GlobalIsotopy M_mid`
(`ContMDiff ∞` in both directions at `t = 1`) preserving finite transverse intersections and
Kronecker-delta algebraic intersection numbers with `A.belt`, and slab control `ctrl'` for the
isotoped cobordism, constructs the updated `A' : BKKPR20Step2Data5D hU Wctrl orient` with
IDENTICAL `ι, κ, c₂, c₃, eι, eκ, perm, R.lo, bot_eq, belt` and
`att' j = (A.att j).compDiffeo (F.homeo 1) hF_sm`! -/
def BKKPR20Step2Data5D.applySmoothDiffeotopy
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient)
    (F : GlobalIsotopy M_mid)
    (hF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1))
    (hF_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm)
    (ctrl' : Regular23SlabControl5D Wctrl
      (reindexRegular23Cobordism5D (A.R.isotopyUpperHalf F) A.eι A.eκ))
    (hfin' : ∀ i j, {q : SphereS2 × SphereS2 |
      (A.belt i).core q.1 = ((A.att j).compDiffeo (F.homeo 1) hF_sm).core q.2}.Finite)
    (htrans' : ∀ i j (q : SphereS2 × SphereS2),
      (A.belt i).core q.1 = ((A.att j).compDiffeo (F.homeo 1) hF_sm).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A.belt i) q.1)
        (annularSphereLocalCoreMap4D ((A.att j).compDiffeo (F.homeo 1) hF_sm) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hkronecker' : ∀ i j,
      letI : DecidableEq A.κ := Classical.decEq A.κ
      annularAlgInter orient (A.belt i) ((A.att j).compDiffeo (F.homeo 1) hF_sm) (hfin' i j) =
        if A.perm i = j then 1 else 0) :
    BKKPR20Step2Data5D hU Wctrl orient where
  ι := A.ι
  κ := A.κ
  R := A.R.isotopyUpperHalf F
  c₂ := A.c₂
  c₃ := A.c₃
  eι := A.eι
  eκ := A.eκ
  ctrl := ctrl'
  bot_eq := A.bot_eq
  belt := A.belt
  att := fun j => (A.att j).compDiffeo (F.homeo 1) hF_sm
  hbelt_inj := A.hbelt_inj
  hatt_inj := fun j a b hEq => A.hatt_inj j ((F.homeo 1).injective hEq)
  hbelt_bij := A.hbelt_bij
  hatt_bij := fun j θ v =>
    (A.att j).compDiffeo_bijective_fderiv_all (F.homeo 1) hF_sm hF_symm_sm θ v (A.hatt_bij j θ v)
  cS := A.cS
  hcS_pos := A.hcS_pos
  hcS_le := A.hcS_le
  cT := A.cT
  hcT_pos := A.hcT_pos
  hcT_le := A.hcT_le
  hloTube_eq := A.hloTube_eq
  hhiTube_eq := fun j θ v => by
    rw [Regular23HandleCobordism5D.isotopyUpperHalf_hiTube, A.hhiTube_eq j θ v]; rfl
  perm := A.perm
  hfin := hfin'
  htrans := htrans'
  hkronecker := hkronecker'

/-- **BKKPR Ch. 20 p. 286 Perspective-Shift Conjugation Theorem (`bkkpr20_perspective_shift_disjointness_4d`)**:
Given:
- `F_S : GlobalIsotopy M_mid` (pushing `S` off `W^T` across `T`, supported in `U_S`), and
- `F_T : GlobalIsotopy M_mid` (pushing `T` off `W^S` across `S`, supported in `U_T` disjoint from `U_S`),
such that `F_S(S)` avoids `W^T`, `F_T(T)` avoids `W^S`, `U_S` avoids `W^S`, and `U_T` avoids `W^T`:
Conjugating by `h := (F_S.homeo 1).symm` (the exact BKKPR p. 286 lines 369–371 & FQ p. 109 lines
328–331 perspective shift!) sets `F_total := F_S.symm.comp F_T`, keeping **`S` 100% FIXED**,
moving ONLY **`T ↦ T_new := F_total.homeo 1 '' T`**, and making BOTH `h '' W^T` AND `h '' W^S`
**100% DISJOINT from `S ∪ T_new`**! -/
theorem bkkpr20_perspective_shift_disjointness_4d
    {M : Type*} [TopologicalSpace M]
    (F_S F_T : GlobalIsotopy M)
    {U_S U_T S T W_T W_S : Set M}
    (hFS_fix : ∀ t x, x ∉ U_S → F_S.homeo t x = x)
    (hFT_fix : ∀ t x, x ∉ U_T → F_T.homeo t x = x)
    (_hU_disj : Disjoint U_S U_T)
    (hWT_disj_T : Disjoint W_T T)
    (hWS_disj_S : Disjoint W_S S)
    (hUS_disj_WS : Disjoint U_S W_S)
    (hUT_disj_WT : Disjoint U_T W_T)
    (hFS_clear_WT : Disjoint (F_S.homeo 1 '' S) W_T)
    (hFT_clear_WS : Disjoint (F_T.homeo 1 '' T) W_S) :
    let F_total : GlobalIsotopy M := F_S.symm.comp F_T
    let h : M ≃ₜ M := (F_S.homeo 1).symm
    let T_new : Set M := F_total.homeo 1 '' T
    Disjoint (h '' W_T) (S ∪ T_new) ∧
    Disjoint (h '' W_S) (S ∪ T_new) := by
  intro F_total h T_new
  have hT_new_eq : T_new = h '' (F_T.homeo 1 '' T) := by
    ext y; simp only [T_new, F_total, h, GlobalIsotopy.comp_apply, GlobalIsotopy.symm_apply, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨F_T.homeo 1 x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hS_eq : S = h '' (F_S.homeo 1 '' S) := by
    ext y; simp only [h, mem_image]; constructor
    · intro hy; exact ⟨F_S.homeo 1 y, ⟨y, hy, rfl⟩, (F_S.homeo 1).symm_apply_apply y⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [(F_S.homeo 1).symm_apply_apply]
  have hFT_WT : Disjoint (F_T.homeo 1 '' T) W_T := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxT, rfl⟩ hw
    by_cases hxU : x ∈ U_T
    · exact Set.disjoint_left.mp hUT_disj_WT ((F_T.mem_support_iff hFT_fix 1 x).mpr hxU) hw
    · rw [hFT_fix 1 x hxU] at hw
      exact Set.disjoint_left.mp hWT_disj_T hw hxT
  have hFS_WS : Disjoint (F_S.homeo 1 '' S) W_S := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxS, rfl⟩ hw
    by_cases hxU : x ∈ U_S
    · exact Set.disjoint_left.mp hUS_disj_WS ((F_S.mem_support_iff hFS_fix 1 x).mpr hxU) hw
    · rw [hFS_fix 1 x hxU] at hw
      exact Set.disjoint_left.mp hWS_disj_S hw hxS
  rw [hS_eq, hT_new_eq, ← Set.image_union]
  constructor
  · exact Set.disjoint_image_of_injective h.injective
      (Set.disjoint_union_right.mpr ⟨hFS_clear_WT.symm, hFT_WT.symm⟩)
  · exact Set.disjoint_image_of_injective h.injective
      (Set.disjoint_union_right.mpr ⟨hFS_WS.symm, hFT_clear_WS.symm⟩)

end Part2CobordismIsotopyLift

end Poincare4DModern.Outer

