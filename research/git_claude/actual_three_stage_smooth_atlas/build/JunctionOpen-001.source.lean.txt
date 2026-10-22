import JunctionBlend

/-!
# CL-ACTUAL-SEAM-JUNCTION-ATLAS: the closed parent half and half-ball surjectivity

The parent half is extended to the seam by the closed weight `jWC`: `1` on the outside side, `0` on the local side.
- **Continuity up to the seam** (`continuousAt_jPolarC`). Off the slice the closed map is locally the EXACT old collar:
  `jOut` where `s_j X ≤ 0`, and `jLocal` where `2 s_j X ≥ −Im x`. At the slice it is squeezed by the face law.
- **Strong monotonicity up to the seam** (`strong_mono_closed`), by pushing both points inside; hence closed
  injectivity (`injOn_jPolarC`).
- **Seam ↔ boundary.** Admissible values (`jPolarOK`) are preserved by the blend. Negative depth goes to
  `ρ < normalRadius` and depth zero to `ρ = normalRadius` (`jPolarC_rho_lt`, `jPolarC_rho_zero`).
- **Half-ball surjectivity at the slice** (`halfball`). Boundary values (`halfball_bd`): both original collars are
  local homeomorphisms at the slice (inverse function theorem with the invertible models `mA`, `mB`). The base
  radius decides the side: the local trace is exactly affine, and the outside trace is controlled by the Taylor
  estimate. Interior values (`halfball_int`): the open half-ball is preconnected. The image of the open parent part
  is open by the open-set inverse function theorem (`ift_package_on`). It is relatively closed in the half-ball:
  compactness of a closed ball, closed injectivity, and `ρ = normalRadius` exactly on the seam.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology Filter
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### Neighbourhoods of the compact junction slice -/

/-- Every open set containing the compact junction slice of radius `δ` contains a junction box. -/
theorem exists_box_sub (j : Bool) {δ : ℝ} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hK : ∀ ζ : ℂ, ‖ζ‖ ≤ δ → (((jTau j : ℂ), ζ) : ℂ × ℂ) ∈ O) : ∃ η : ℝ, 0 < η ∧ jSrc δ η j ⊆ O := by
  set K : Set (ℂ × ℂ) := (fun ζ : ℂ => (((jTau j : ℂ), ζ) : ℂ × ℂ)) '' closedBall 0 δ with hKdef
  have hKc : IsCompact K := (isCompact_closedBall 0 δ).image (continuous_const.prodMk continuous_id)
  have hKO : K ⊆ O := by rintro _ ⟨ζ, hζ, rfl⟩; exact hK ζ (mem_closedBall_zero_iff.mp hζ)
  obtain ⟨η, hη, hsub⟩ := hKc.exists_thickening_subset_open hO hKO
  refine ⟨η / 2, half_pos hη, fun ξ hξ => hsub ?_⟩
  rw [mem_thickening_iff]
  refine ⟨((jTau j : ℂ), ξ.2), ⟨ξ.2, mem_closedBall_zero_iff.mpr hξ.2.2.le, rfl⟩, ?_⟩
  rw [dist_eq_norm, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  rw [max_eq_left (norm_nonneg _)]
  have := jSrc_norm_lt hξ
  linarith

theorem jSrc_mono {δ η η' : ℝ} {j : Bool} (h : η' ≤ η) : jSrc δ η' j ⊆ jSrc δ η j :=
  fun _ hq => ⟨hq.1.trans_le h, hq.2.1.trans_le h, hq.2.2⟩

/-! ### The closed cone weight and the closed parent polar map -/

/-- The cone weight extended to the seam: `1` on the outside side, `0` on the local side. -/
def jWC (j : Bool) (q : ℂ × ℂ) : ℝ :=
  if q.1.im < 0 then jWeight j q else if jSide j * (q.1.re - jTau j) ≤ 0 then 1 else 0

/-- The parent polar map up to the seam. -/
def jPolarC (negative j : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  jLocal negative j q + jWC j q • (jOut negative j q - jLocal negative j q)

theorem jPolarC_of_neg (negative j : Bool) {q : ℂ × ℂ} (h : q.1.im < 0) : jPolarC negative j q = jPolar negative j q := by
  unfold jPolarC jPolar jWC; rw [ite_eq_left h]

theorem jWC_mem (j : Bool) (q : ℂ × ℂ) : 0 ≤ jWC j q ∧ jWC j q ≤ 1 := by
  unfold jWC
  split_ifs
  · exact jWeight_mem j q
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- On the outside side the closed weight is `1` near the seam. -/
theorem jWC_out (j : Bool) {q : ℂ × ℂ} (h : jSide j * (q.1.re - jTau j) ≤ 0) : jWC j q = 1 := by
  unfold jWC
  by_cases hneg : q.1.im < 0
  · rw [ite_eq_left hneg]
    unfold jWeight
    have : 2 * jSide j * (q.1.re - jTau j) / -q.1.im ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos this, sub_zero]
  · rw [ite_eq_right hneg, ite_eq_left h]

/-- On the local side, where `2 s_j X ≥ −Im x`, the closed weight is `0`. -/
theorem jWC_loc (j : Bool) {q : ℂ × ℂ} (h : 0 < jSide j * (q.1.re - jTau j))
    (hc : -q.1.im ≤ 2 * (jSide j * (q.1.re - jTau j))) : jWC j q = 0 := by
  unfold jWC
  by_cases hneg : q.1.im < 0
  · rw [ite_eq_left hneg]
    unfold jWeight
    have : 1 ≤ 2 * jSide j * (q.1.re - jTau j) / -q.1.im := by
      rw [le_div_iff₀ (by linarith)]; linarith
    rw [Real.smoothTransition.one_of_one_le this, sub_self]
  · rw [ite_eq_right hneg, ite_eq_right (not_le.mpr h)]


theorem slice_eq {j : Bool} {q : ℂ × ℂ} (h0 : q.1.im = 0) (hX : q.1.re - jTau j = 0) :
    q = ((jTau j : ℂ), q.2) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp; linarith
  · simp [h0]

/-- **The closed parent polar map is continuous up to the seam.** -/
theorem continuousAt_jPolarC (negative j : Bool) {q : ℂ × ℂ} (hL : q ∈ goodL negative) (hB : q ∈ goodB j)
    (him : q.1.im ≤ 0) (hu : |q.2.re| < 1 / 16) : ContinuousAt (jPolarC negative j) q := by
  have hcL := (cda_jLocal negative j hL).continuousAt
  have hcB := (cda_jOut negative j hB).continuousAt
  rcases him.lt_or_eq with hlt | heq
  · have hev : jPolarC negative j =ᶠ[𝓝 q] jPolar negative j := by
      filter_upwards [(isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const).mem_nhds hlt]
        with q' hq' using jPolarC_of_neg negative j hq'
    exact ((cda_jPolar negative j hlt hL hB).continuousAt).congr_of_eventuallyEq hev
  · have hXc : Continuous (fun q : ℂ × ℂ => jSide j * (q.1.re - jTau j)) := by fun_prop
    rcases lt_trichotomy (jSide j * (q.1.re - jTau j)) 0 with hX | hX | hX
    · have hev : jPolarC negative j =ᶠ[𝓝 q] jOut negative j := by
        filter_upwards [(isOpen_lt hXc continuous_const).mem_nhds hX] with q' hq'
        unfold jPolarC; rw [jWC_out j hq'.le, one_smul, add_sub_cancel]
      exact hcB.congr_of_eventuallyEq hev
    · -- the junction slice: squeeze
      have hX0 : q.1.re - jTau j = 0 := by
        have hs := jSide_sq j
        have : jSide j * (jSide j * (q.1.re - jTau j)) = 0 := by rw [hX, mul_zero]
        rwa [← mul_assoc, hs, one_mul] at this
      have hq := slice_eq heq hX0
      have hD0 : jOut negative j q - jLocal negative j q = 0 := by rw [hq]; exact slice_diff_zero negative j q.2 hu
      have hval : jPolarC negative j q = jLocal negative j q := by
        unfold jPolarC; rw [hD0, smul_zero, add_zero]
      have hsq : Tendsto (fun q' => jWC j q' • (jOut negative j q' - jLocal negative j q')) (𝓝 q) (𝓝 0) := by
        have hD : Tendsto (fun q' => jOut negative j q' - jLocal negative j q') (𝓝 q) (𝓝 0) := by
          have : Tendsto (fun q' => jOut negative j q' - jLocal negative j q') (𝓝 q)
              (𝓝 (jOut negative j q - jLocal negative j q)) := hcB.tendsto.sub hcL.tendsto
          rwa [hD0] at this
        refine squeeze_zero_norm (fun q' => ?_) (tendsto_norm_zero.comp hD)
        rw [norm_smul, Real.norm_of_nonneg (jWC_mem j q').1]
        simpa using mul_le_of_le_one_left (norm_nonneg _) (jWC_mem j q').2
      have := hcL.tendsto.add hsq
      rw [add_zero, ← hval] at this
      exact this
    · have hev : jPolarC negative j =ᶠ[𝓝 q] jLocal negative j := by
        have hN : IsOpen {q' : ℂ × ℂ | 0 < jSide j * (q'.1.re - jTau j) ∧ -q'.1.im < 2 * (jSide j * (q'.1.re - jTau j))} :=
          (isOpen_lt continuous_const hXc).inter (isOpen_lt (Complex.continuous_im.comp continuous_fst).neg
            (continuous_const.mul hXc))
        filter_upwards [hN.mem_nhds ⟨hX, by rw [heq]; linarith⟩] with q' hq'
        unfold jPolarC; rw [jWC_loc j hq'.1 hq'.2.le, zero_smul, add_zero]
      exact hcL.congr_of_eventuallyEq hev

/-- The closed parent half of the junction source. -/
def jParC (δ η : ℝ) (j : Bool) : Set (ℂ × ℂ) := jSrc δ η j ∩ {q | q.1.im ≤ 0}

/-- **Strong monotonicity up to the seam.** -/
theorem strong_mono_closed (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox negative j δ η)
    {ξ ξ' : ℂ × ℂ} (hξ : ξ ∈ jParC δ η j) (hξ' : ξ' ∈ jParC δ η j) :
    jp / 8 * nsq (ξ - ξ') ≤ jPair jp j (jPolarC negative j ξ - jPolarC negative j ξ') (ξ - ξ') := by
  set sh : ℝ → ℂ × ℂ → ℂ × ℂ := fun ε q => (q.1 - (ε : ℂ) * Complex.I, q.2) with hsh
  have hshim : ∀ ε q, (sh ε q).1.im = q.1.im - ε := by intro ε q; simp [hsh]
  have hmem : ∀ q ∈ jParC δ η j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), sh ε q ∈ jPar δ η j := by
    intro q hq
    have hqi : q.1.im ≤ 0 := hq.2
    have hgap : 0 < η - |q.1.im| := by linarith [hq.1.2.1]
    filter_upwards [Ioo_mem_nhdsGT hgap] with ε hε
    refine ⟨⟨by simpa [hsh] using hq.1.1, ?_, by simpa [hsh] using hq.1.2.2⟩, ?_⟩
    · rw [hshim, abs_lt]
      constructor
      · have := neg_abs_le q.1.im; linarith [hε.2]
      · linarith [hε.1, abs_nonneg q.1.im]
    · change (sh ε q).1.im < 0
      rw [hshim]; linarith [hε.1]
  have hlim : ∀ q ∈ jParC δ η j, Tendsto (fun ε => jPolarC negative j (sh ε q)) (𝓝[>] 0) (𝓝 (jPolarC negative j q)) := by
    intro q hq
    obtain ⟨g1, g2, -, -, -⟩ := hbox q hq.1
    have hc := continuousAt_jPolarC negative j g1 g2 hq.2
      ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.2.trans hδ))
    have hsc : Tendsto (fun ε => sh ε q) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
      have : Continuous (fun ε : ℝ => sh ε q) := by simp only [hsh]; fun_prop
      have h0 : sh 0 q = q := by simp [hsh]
      simpa [h0] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp hsc
  have hΔ : ∀ ε, sh ε ξ - sh ε ξ' = ξ - ξ' := by intro ε; simp only [hsh]; ext <;> simp
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), jp / 8 * nsq (ξ - ξ') ≤
      jPair jp j (jPolarC negative j (sh ε ξ) - jPolarC negative j (sh ε ξ')) (ξ - ξ') := by
    filter_upwards [hmem ξ hξ, hmem ξ' hξ'] with ε h1 h2
    rw [jPolarC_of_neg negative j h1.2, jPolarC_of_neg negative j h2.2, ← hΔ ε]
    exact strong_mono negative j hbox h1 h2
  have hpair : Tendsto (fun ε => jPair jp j (jPolarC negative j (sh ε ξ) - jPolarC negative j (sh ε ξ')) (ξ - ξ'))
      (𝓝[>] 0) (𝓝 (jPair jp j (jPolarC negative j ξ - jPolarC negative j ξ') (ξ - ξ'))) := by
    have hc : Continuous (fun y : ℂ × ℂ => jPair jp j y (ξ - ξ')) := by unfold jPair; fun_prop
    exact (hc.tendsto _).comp ((hlim ξ hξ).sub (hlim ξ' hξ'))
  exact ge_of_tendsto hpair hev

theorem injOn_jPolarC (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox negative j δ η) :
    InjOn (jPolarC negative j) (jParC δ η j) := by
  intro ξ hξ ξ' hξ' he
  have h := strong_mono_closed negative j hδ hbox hξ hξ'
  rw [he, sub_self] at h
  have h0 : jPair jp j (0 : ℂ × ℂ) (ξ - ξ') = 0 := by unfold jPair; simp
  rw [h0] at h
  have hn : 0 ≤ nsq (ξ - ξ') := by unfold nsq; positivity
  exact sub_eq_zero.mp (nsq_eq_zero (by nlinarith [jp_pos]))


/-! ### Admissible port polar points -/

/-- The normal angle of a port polar point. -/
def jTheta (negative : Bool) (y : ℂ × ℂ) : ℝ := y.2.im - epsilon negative * y.2.re + phaseConstant negative

/-- Admissible port polar points: radii in range and both angles in the windows around `π/2`. -/
def jPolarOK (negative : Bool) (y : ℂ × ℂ) : Prop :=
  normalRadius < y.1.re ∧ y.1.re < 1 / 2 ∧ 0 < y.1.im ∧ |y.2.re - Real.pi / 2| < Real.pi / 2 ∧
    |jTheta negative y - Real.pi / 2| < Real.pi / 2

theorem jTheta_comb (negative : Bool) (y y' : ℂ × ℂ) (w : ℝ) :
    jTheta negative (y + w • (y' - y)) = (1 - w) * jTheta negative y + w * jTheta negative y' := by
  unfold jTheta; simp; ring

theorem comb_gt {m a b w : ℝ} (ha : m < a) (hb : m < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : m < (1 - w) * a + w * b := by
  rcases eq_or_lt_of_le hw1 with h | h
  · subst h; linarith
  · have h1 : 0 < 1 - w := by linarith
    nlinarith [mul_pos h1 (sub_pos.2 ha), mul_nonneg hw0 (sub_nonneg.2 hb.le)]

theorem comb_lt {m a b w : ℝ} (ha : a < m) (hb : b < m) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : (1 - w) * a + w * b < m := by
  have := comb_gt (m := -m) (a := -a) (b := -b) (by linarith) (by linarith) hw0 hw1
  linarith

theorem abs_comb_lt {a b c R w : ℝ} (ha : |a - c| < R) (hb : |b - c| < R) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |(1 - w) * a + w * b - c| < R := by
  rw [abs_lt] at ha hb ⊢
  constructor
  · have := comb_gt (m := c - R) (a := a) (b := b) (by linarith [ha.1]) (by linarith [hb.1]) hw0 hw1; linarith
  · have := comb_lt (m := c + R) (a := a) (b := b) (by linarith [ha.2]) (by linarith [hb.2]) hw0 hw1; linarith

/-- Admissibility is stable under the cone blend. -/
theorem jPolarOK_comb (negative : Bool) {y y' : ℂ × ℂ} (hy : jPolarOK negative y) (hy' : jPolarOK negative y')
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : jPolarOK negative (y + w • (y' - y)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hy
  obtain ⟨b1, b2, b3, b4, b5⟩ := hy'
  have e1 : (y + w • (y' - y)).1.re = (1 - w) * y.1.re + w * y'.1.re := by simp; ring
  have e2 : (y + w • (y' - y)).1.im = (1 - w) * y.1.im + w * y'.1.im := by simp; ring
  have e3 : (y + w • (y' - y)).2.re = (1 - w) * y.2.re + w * y'.2.re := by simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact comb_gt a1 b1 hw0 hw1
  · rw [e1]; exact comb_lt a2 b2 hw0 hw1
  · rw [e2]; exact comb_gt a3 b3 hw0 hw1
  · rw [e3]; exact abs_comb_lt a4 b4 hw0 hw1
  · rw [jTheta_comb]; exact abs_comb_lt a5 b5 hw0 hw1

theorem isOpen_jPolarOK (negative : Bool) : IsOpen {y : ℂ × ℂ | jPolarOK negative y} := by
  have h1 : Continuous (fun y : ℂ × ℂ => y.1.re) := Complex.continuous_re.comp continuous_fst
  have h2 : Continuous (fun y : ℂ × ℂ => y.1.im) := Complex.continuous_im.comp continuous_fst
  have h3 : Continuous (fun y : ℂ × ℂ => |y.2.re - Real.pi / 2|) := by fun_prop
  have h4 : Continuous (fun y : ℂ × ℂ => |jTheta negative y - Real.pi / 2|) := by unfold jTheta; fun_prop
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter ((isOpen_lt h3 continuous_const).inter (isOpen_lt h4 continuous_const))))

theorem jSlice_OK (negative j : Bool) {ζ : ℂ} (hu : |ζ.re| < 1 / 16) (hv : |ζ.im| < 1 / 16) :
    jPolarOK negative (jSlice j ζ) := by
  have hπ := Real.two_le_pi
  have hs := abs_jSide j
  unfold jPolarOK jSlice jTheta
  simp only
  refine ⟨by norm_num [normalRadius, portRadius], by norm_num [portRadius], by norm_num [normalRadius], ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_div, abs_mul, hs, one_mul, abs_two]; linarith
  · have hu2 : |jSide j * ζ.re / 2| < 1 / 32 := by
      rw [abs_div, abs_mul, hs, one_mul, abs_two]; linarith
    cases negative
    · simp only [epsilon, phaseConstant, Bool.false_eq_true, ite_false]
      rw [show ζ.im - 1 * (Real.pi / 2 + jSide j * ζ.re / 2) + Real.pi - Real.pi / 2 = ζ.im - jSide j * ζ.re / 2 by
        ring]
      calc _ ≤ |ζ.im| + |jSide j * ζ.re / 2| := abs_sub _ _
        _ < Real.pi / 2 := by linarith
    · simp only [epsilon, phaseConstant, ite_true]
      rw [show ζ.im - -1 * (Real.pi / 2 + jSide j * ζ.re / 2) + 0 - Real.pi / 2 = ζ.im + jSide j * ζ.re / 2 by ring]
      calc _ ≤ |ζ.im| + |jSide j * ζ.re / 2| := abs_add_le _ _
        _ < Real.pi / 2 := by linarith

/-! ### The normal radius of the local collar -/

theorem jLocal_rho (negative j : Bool) (q : ℂ × ℂ) (hσ : 0 < jSide j * (jBase negative q).1) :
    (jLocal negative j q).1.im = normalRadius + (Real.sqrt ((jBase negative q).1 ^ 2 + q.1.im ^ 2) -
      |(jBase negative q).1|) / 2 + q.1.im := by
  rw [jLocal_eq]
  cases j
  · have h : 0 < (jBase negative q).1 := by simpa [jSide] using hσ
    simp only [Bool.false_eq_true, ite_false, collarRadius2, neg_sq, abs_of_pos h]; ring
  · have h : (jBase negative q).1 < 0 := by simp [jSide] at hσ; linarith
    simp only [ite_true, collarRadius1, neg_sq, abs_of_neg h]; ring

theorem sqrt_sub_abs_bounds (σ d : ℝ) : 0 ≤ Real.sqrt (σ ^ 2 + d ^ 2) - |σ| ∧
    Real.sqrt (σ ^ 2 + d ^ 2) - |σ| ≤ |d| := by
  constructor
  · rw [sub_nonneg, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])
  · rw [sub_le_iff_le_add, Real.sqrt_le_left]
    · nlinarith [sq_abs σ, sq_abs d, abs_nonneg σ, abs_nonneg d]
    · positivity

/-- **The local collar is inside the parent exactly at negative depth.** -/
theorem jLocal_rho_lt (negative j : Bool) {q : ℂ × ℂ} (hσ : 0 < jSide j * (jBase negative q).1) (him : q.1.im < 0) :
    (jLocal negative j q).1.im < normalRadius := by
  rw [jLocal_rho negative j q hσ]
  obtain ⟨-, h2⟩ := sqrt_sub_abs_bounds (jBase negative q).1 q.1.im
  rw [abs_of_neg him] at h2
  linarith

theorem jLocal_rho_gt (negative j : Bool) {q : ℂ × ℂ} (hσ : 0 < jSide j * (jBase negative q).1) (him : 0 < q.1.im) :
    normalRadius < (jLocal negative j q).1.im := by
  rw [jLocal_rho negative j q hσ]
  obtain ⟨h1, -⟩ := sqrt_sub_abs_bounds (jBase negative q).1 q.1.im
  linarith

theorem jLocal_rho_zero (negative j : Bool) {q : ℂ × ℂ} (hσ : 0 < jSide j * (jBase negative q).1) (him : q.1.im = 0) :
    (jLocal negative j q).1.im = normalRadius := by
  rw [jLocal_rho negative j q hσ, him]
  simp [Real.sqrt_sq_eq_abs]

theorem jOut_rho (negative j : Bool) (q : ℂ × ℂ) : (jOut negative j q).1.im = normalRadius + q.1.im := by
  unfold jOut; simp


/-! ### The extended box -/

/-- The junction box: the analytic estimates plus the open admissibility conditions on both collars. -/
def JBox2 (negative j : Bool) (δ η : ℝ) : Prop :=
  JBox negative j δ η ∧ ∀ q ∈ jSrc δ η j, jPolarOK negative (jLocal negative j q) ∧
    jPolarOK negative (jOut negative j q) ∧ 0 < jSide j * (jBase negative q).1 ∧
    |2 * jRL negative * (q.1.re - jTau j)| < gap / 2

theorem exists_box2 (negative j : Bool) {δ : ℝ} (hδ : δ < 1 / 16) : ∃ η : ℝ, 0 < η ∧ JBox2 negative j δ η := by
  obtain ⟨η₁, hη₁, hbox⟩ := exists_box negative j hδ
  set O : Set (ℂ × ℂ) := ((goodL negative ∩ goodB j) ∩ jLocal negative j ⁻¹' {y | jPolarOK negative y}) ∩
    (jOut negative j ⁻¹' {y | jPolarOK negative y} ∩ {q | 0 < jSide j * (jBase negative q).1}) with hOdef
  have hO : IsOpen O := by
    have hcA : ContinuousOn (jLocal negative j) (goodL negative ∩ goodB j) :=
      (contDiffOn_jLocal negative j).continuousOn.mono inter_subset_left
    have hcB : ContinuousOn (jOut negative j) (goodL negative ∩ goodB j) :=
      (contDiffOn_jOut negative j).continuousOn.mono inter_subset_right
    have h1 := hcA.isOpen_inter_preimage ((isOpen_goodL negative).inter (isOpen_goodB j)) (isOpen_jPolarOK negative)
    have h2 := hcB.isOpen_inter_preimage ((isOpen_goodL negative).inter (isOpen_goodB j)) (isOpen_jPolarOK negative)
    have h3 : IsOpen {q : ℂ × ℂ | 0 < jSide j * (jBase negative q).1} :=
      isOpen_lt continuous_const (continuous_const.mul (continuous_jBase negative).fst)
    have : O = ((goodL negative ∩ goodB j) ∩ jLocal negative j ⁻¹' {y | jPolarOK negative y}) ∩
        ((goodL negative ∩ goodB j) ∩ jOut negative j ⁻¹' {y | jPolarOK negative y}) ∩
          {q | 0 < jSide j * (jBase negative q).1} := by
      rw [hOdef]; ext q; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    rw [this]
    exact (h1.inter h2).inter h3
  have hK : ∀ ζ : ℂ, ‖ζ‖ ≤ δ → (((jTau j : ℂ), ζ) : ℂ × ℂ) ∈ O := by
    intro ζ hζ
    have hu : |ζ.re| < 1 / 16 := (Complex.abs_re_le_norm ζ).trans_lt (hζ.trans_lt hδ)
    have hv : |ζ.im| < 1 / 16 := (Complex.abs_im_le_norm ζ).trans_lt (hζ.trans_lt hδ)
    have hg : (1 / 16 : ℝ) < gap := by rw [gap_val]; norm_num
    refine ⟨⟨⟨slice_mem_goodL negative j ζ hu, slice_mem_goodB j ζ (hu.trans (by norm_num))⟩, ?_⟩, ?_, ?_⟩
    · change jPolarOK negative (jLocal negative j _)
      rw [jLocal_slice negative j ζ (hu.trans hg)]; exact jSlice_OK negative j hu hv
    · change jPolarOK negative (jOut negative j _)
      rw [jOut_slice negative j ζ (hu.trans (by norm_num))]; exact jSlice_OK negative j hu hv
    · change 0 < jSide j * (jBase negative _).1
      rw [jBase_slice negative j ζ (hu.trans hg)]
      have := BoundaryPeriodicLocal.gap_pos
      cases j <;> simp [jSide] <;> linarith
  obtain ⟨η₂, hη₂, hsub⟩ := exists_box_sub j hO hK
  have hRL := (jRL_bounds negative).1
  set η₃ := gap / (8 * jRL negative) with hη₃
  have hη₃pos : 0 < η₃ := by have := BoundaryPeriodicLocal.gap_pos; positivity
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃pos), fun ξ hξ => hbox ξ (jSrc_mono (min_le_left _ _) hξ),
    fun q hq => ?_⟩
  obtain ⟨⟨-, h1⟩, h2, h3⟩ := hsub (jSrc_mono ((min_le_right _ _).trans (min_le_left _ _)) hq)
  refine ⟨h1, h2, h3, ?_⟩
  have hX : |q.1.re - jTau j| < η₃ := hq.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * jRL negative)]
  have hg := BoundaryPeriodicLocal.gap_pos
  calc 2 * jRL negative * |q.1.re - jTau j| < 2 * jRL negative * η₃ := by gcongr
    _ = gap / 4 := by rw [hη₃]; field_simp; ring
    _ < gap / 2 := by linarith

/-! ### The closed parent polar map on the box -/

theorem jPolarC_OK (negative j : Bool) {δ η : ℝ} (hbox : JBox2 negative j δ η) {q : ℂ × ℂ} (hq : q ∈ jSrc δ η j) :
    jPolarOK negative (jPolarC negative j q) := by
  obtain ⟨h1, h2, -, -⟩ := hbox.2 q hq
  exact jPolarOK_comb negative h1 h2 (jWC_mem j q).1 (jWC_mem j q).2

/-- **Interior goes to interior**: at negative depth the normal radius is `< normalRadius`. -/
theorem jPolarC_rho_lt (negative j : Bool) {δ η : ℝ} (hbox : JBox2 negative j δ η) {q : ℂ × ℂ} (hq : q ∈ jSrc δ η j)
    (him : q.1.im < 0) : (jPolarC negative j q).1.im < normalRadius := by
  obtain ⟨-, -, hσ, -⟩ := hbox.2 q hq
  have hA := jLocal_rho_lt negative j hσ him
  have hB : (jOut negative j q).1.im < normalRadius := by rw [jOut_rho]; linarith
  have e : (jPolarC negative j q).1.im = (1 - jWC j q) * (jLocal negative j q).1.im + jWC j q * (jOut negative j q).1.im := by
    unfold jPolarC; simp; ring
  rw [e]
  exact comb_lt hA hB (jWC_mem j q).1 (jWC_mem j q).2

/-- **The seam goes to the boundary**: at depth zero the normal radius is `normalRadius`. -/
theorem jPolarC_rho_zero (negative j : Bool) {δ η : ℝ} (hbox : JBox2 negative j δ η) {q : ℂ × ℂ} (hq : q ∈ jSrc δ η j)
    (him : q.1.im = 0) : (jPolarC negative j q).1.im = normalRadius := by
  obtain ⟨-, -, hσ, -⟩ := hbox.2 q hq
  have hA := jLocal_rho_zero negative j hσ him
  have hB : (jOut negative j q).1.im = normalRadius := by rw [jOut_rho, him, add_zero]
  have e : (jPolarC negative j q).1.im = (1 - jWC j q) * (jLocal negative j q).1.im + jWC j q * (jOut negative j q).1.im := by
    unfold jPolarC; simp; ring
  rw [e, hA, hB]; ring

/-! ### The inverse function theorem on an open set -/

theorem ift_package_on {f : ℂ × ℂ → ℂ × ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hinv : ∀ a ∈ U, (fderiv ℝ f a).IsInvertible) :
    (∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) ∧
    (InjOn f U → ∃ Q : ℂ × ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ Q (f '' U) ∧ ∀ q ∈ U, Q (f q) = q) := by
  have hcda : ∀ a ∈ U, ContDiffAt ℝ ∞ f a := fun a ha => hf.contDiffAt (hU.mem_nhds ha)
  have hstrict : ∀ a ∈ U, ∃ e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ), HasStrictFDerivAt f (e : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) a ∧
      HasFDerivAt f (e : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) a := by
    intro a ha
    obtain ⟨e, he⟩ := hinv a ha
    have hd : HasFDerivAt f (fderiv ℝ f a) a := ((hcda a ha).differentiableAt (by simp)).hasFDerivAt
    rw [← he] at hd
    exact ⟨e, (hcda a ha).hasStrictFDerivAt' hd (by simp), hd⟩
  refine ⟨fun V hVU hV => ?_, fun hinj => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, hs, -⟩ := hstrict a (hVU ha)
    rw [← hs.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hV.mem_nhds ha)
  · refine ⟨Function.invFunOn f U, ?_, fun q hq => hinj.leftInvOn_invFunOn hq⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, hs, hd⟩ := hstrict a ha
    have hg : ContDiffAt ℝ ∞ (hs.localInverse f e a) (f a) := ContDiffAt.to_localInverse (hcda a ha) hd (by simp)
    have hev : Function.invFunOn f U =ᶠ[𝓝 (f a)] hs.localInverse f e a := by
      have hU' : ∀ᶠ y in 𝓝 (f a), hs.localInverse f e a y ∈ U := by
        have := hs.localInverse_continuousAt
        rw [ContinuousAt, hs.localInverse_apply_image] at this
        exact this (hU.mem_nhds ha)
      filter_upwards [hs.eventually_right_inverse, hU'] with y hy hyU
      conv_lhs => rw [← hy]
      exact hinj.leftInvOn_invFunOn hyU
    exact (hg.congr_of_eventuallyEq hev).contDiffWithinAt


/-! ### Both original collars are local homeomorphisms at the slice -/

theorem LA_injective (negative j : Bool) : Injective (LA negative j : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) := by
  have hR := (jRL_bounds negative).1
  have hs := jSide_sq j
  have key : ∀ Δ, LA negative j Δ = 0 → Δ = 0 := by
    intro Δ h
    rw [LA_apply] at h
    unfold mA at h
    have h1 := congrArg (fun y : ℂ × ℂ => y.1.re) h
    have h2 := congrArg (fun y : ℂ × ℂ => y.1.im) h
    have h3 := congrArg (fun y : ℂ × ℂ => y.2.re) h
    have h4 := congrArg (fun y : ℂ × ℂ => y.2.im) h
    simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
    have e2 : Δ.1.im = 0 := h2
    have e4 : Δ.2.im = 0 := h4
    have e1 : Δ.1.re = 0 := by
      rw [e2, add_zero] at h1
      have : (2 * jRL negative) * Δ.1.re = 0 := by
        linear_combination (-jSide j) * h1 - (2 * jRL negative * Δ.1.re) * hs
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have e3 : Δ.2.re = 0 := by
      have : jSide j * (jSide j * Δ.2.re / 2) = 0 := by rw [h3, mul_zero]
      rw [← mul_div_assoc, ← mul_assoc, hs, one_mul] at this
      linarith
    exact Prod.ext (Complex.ext e1 e2) (Complex.ext e3 e4)
  intro a b hab
  have : LA negative j (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
  exact sub_eq_zero.mp (key _ this)

theorem LB_injective (negative j : Bool) : Injective (LB negative j : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) := by
  have hs := jSide_sq j
  have key : ∀ Δ, LB negative j Δ = 0 → Δ = 0 := by
    intro Δ h
    rw [LB_apply] at h
    unfold mB at h
    have h1 := congrArg (fun y : ℂ × ℂ => y.1.re) h
    have h2 := congrArg (fun y : ℂ × ℂ => y.1.im) h
    have h3 := congrArg (fun y : ℂ × ℂ => y.2.re) h
    have h4 := congrArg (fun y : ℂ × ℂ => y.2.im) h
    simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
    have e1 : Δ.1.re = 0 := by
      have : (3 / 2 : ℝ) * Δ.1.re = 0 := by
        linear_combination (-jSide j) * h1 - (3 / 2 * Δ.1.re) * hs
      linarith
    have e3 : Δ.2.re = 0 := by
      have : jSide j * (jSide j * Δ.2.re / 2) = 0 := by rw [h3, mul_zero]
      rw [← mul_div_assoc, ← mul_assoc, hs, one_mul] at this
      linarith
    exact Prod.ext (Complex.ext e1 h2) (Complex.ext e3 h4)
  intro a b hab
  have : LB negative j (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
  exact sub_eq_zero.mp (key _ this)

def eA (negative j : Bool) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (LinearEquiv.ofInjectiveEndo (LA negative j : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) (LA_injective negative j)).toContinuousLinearEquiv

def eB (negative j : Bool) : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (LinearEquiv.ofInjectiveEndo (LB negative j : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) (LB_injective negative j)).toContinuousLinearEquiv

theorem eA_coe (negative j : Bool) : (eA negative j : ℂ × ℂ →L[ℝ] ℂ × ℂ) = LA negative j := by ext x <;> rfl
theorem eB_coe (negative j : Bool) : (eB negative j : ℂ × ℂ →L[ℝ] ℂ × ℂ) = LB negative j := by ext x <;> rfl

/-- The local collar maps every neighbourhood of a slice point onto a neighbourhood of its image. -/
theorem jLocal_map_nhds (negative j : Bool) {ζ : ℂ} (hu : |ζ.re| < 1 / 16) :
    Filter.map (jLocal negative j) (𝓝 (((jTau j : ℂ), ζ) : ℂ × ℂ)) = 𝓝 (jLocal negative j ((jTau j : ℂ), ζ)) := by
  have hc := cda_jLocal negative j (slice_mem_goodL negative j ζ hu)
  have hs := hc.hasStrictFDerivAt (by simp)
  rw [fderiv_jLocal_eq_LA negative j ζ hu, ← eA_coe] at hs
  exact hs.map_nhds_eq_of_equiv

theorem jOut_map_nhds (negative j : Bool) {ζ : ℂ} (hu : |ζ.re| < 1 / 16) :
    Filter.map (jOut negative j) (𝓝 (((jTau j : ℂ), ζ) : ℂ × ℂ)) = 𝓝 (jOut negative j ((jTau j : ℂ), ζ)) := by
  have hc := cda_jOut negative j (slice_mem_goodB j ζ (hu.trans (by norm_num)))
  have hs := hc.hasStrictFDerivAt (by simp)
  rw [fderiv_jOut_eq_LB negative j ζ hu, ← eB_coe] at hs
  exact hs.map_nhds_eq_of_equiv


/-! ### Half-ball surjectivity at the junction slice -/

theorem jε_le : jε ≤ 1 / 32 := by
  unfold jε
  have h1 := jp_le
  have h2 := jB_nonneg
  have hp := jp_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem jRL_pos' (negative : Bool) : 0 < 2 * jRL negative := by linarith [(jRL_bounds negative).1]

theorem slice_pt_mem {δ η : ℝ} {j : Bool} (hη : 0 < η) {ζ : ℂ} (hζ : ‖ζ‖ < δ) :
    (((jTau j : ℂ), ζ) : ℂ × ℂ) ∈ jSrc δ η j := ⟨by simpa using hη, by simpa using hη, hζ⟩

theorem jPolarC_slice (negative j : Bool) {ζ : ℂ} (hu : |ζ.re| < 1 / 16) :
    jPolarC negative j ((jTau j : ℂ), ζ) = jLocal negative j ((jTau j : ℂ), ζ) := by
  unfold jPolarC; rw [slice_diff_zero negative j ζ hu, smul_zero, add_zero]

/-- On the seam the local collar's base radius is affine. -/
theorem jLocal_r_seam (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox2 negative j δ η) {q : ℂ × ℂ}
    (hq : q ∈ jSrc δ η j) (him : q.1.im = 0) :
    (jLocal negative j q).1.re = portRadius - jSide j * (2 * jRL negative) * (q.1.re - jTau j) := by
  obtain ⟨-, -, -, hX⟩ := hbox.2 q hq
  have hu : |q.2.re| < 1 / 16 := (Complex.abs_re_le_norm _).trans_lt (hq.2.2.trans hδ)
  have hqe : q = ((((jTau j + (q.1.re - jTau j) : ℝ)) : ℂ), q.2) := by
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [him]
  rw [hqe, jLocal_tau_eq negative j q.2 hu _ hX]
  simp

theorem seam_X_le (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox2 negative j δ η) {q : ℂ × ℂ}
    (hq : q ∈ jSrc δ η j) (him : q.1.im = 0) (hr : portRadius < (jOut negative j q).1.re) :
    jSide j * (q.1.re - jTau j) ≤ 0 := by
  obtain ⟨-, -, -, -, hT⟩ := hbox.1 q hq
  have hAr := jLocal_r_seam negative j hδ hbox hq him
  have hre := (abs_re_le_prod _).trans hT
  have hn : ‖q.1 - (jTau j : ℂ)‖ = |q.1.re - jTau j| := by
    have : q.1 - (jTau j : ℂ) = ((q.1.re - jTau j : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  rw [hn] at hre
  have hlin : (jLin negative j q).1.re = jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) := by
    unfold jLin; simp [him]
  simp only [Prod.fst_sub, Complex.sub_re] at hre
  rw [hAr, hlin] at hre
  by_contra hpos
  push Not at hpos
  have hs := jSide_sq j
  have habs : |q.1.re - jTau j| = jSide j * (q.1.re - jTau j) := by
    have : |q.1.re - jTau j| = |jSide j * (q.1.re - jTau j)| := by rw [abs_mul, abs_jSide, one_mul]
    rw [this, abs_of_pos hpos]
  rw [habs] at hre
  have hε := jε_le
  have hεp := jε_pos
  have key : (jOut negative j q).1.re - portRadius =
      (jOut negative j q).1.re - (portRadius - jSide j * (2 * jRL negative) * (q.1.re - jTau j)) -
        jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) - 3 / 2 * (jSide j * (q.1.re - jTau j)) := by ring
  have hle := le_abs_self ((jOut negative j q).1.re - (portRadius - jSide j * (2 * jRL negative) * (q.1.re - jTau j)) -
    jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j))
  have hsm : 2 * jε * (jSide j * (q.1.re - jTau j)) ≤ 1 / 16 * (jSide j * (q.1.re - jTau j)) := by
    nlinarith
  have hE : (jOut negative j q).1.re - (portRadius - jSide j * (2 * jRL negative) * (q.1.re - jTau j)) -
      jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) =
      ((jOut negative j q).1.re - portRadius) + 3 / 2 * (jSide j * (q.1.re - jTau j)) := by ring
  rw [hE] at hle hre
  clear key hE hT hAr hlin hn habs
  generalize jSide j * (q.1.re - jTau j) = S at hle hre hsm hpos
  generalize (jOut negative j q).1.re = Bre at hle hre hr
  generalize |Bre - portRadius + 3 / 2 * S| = E at hle hre
  have hpR : portRadius = 1 / 4 := rfl
  rw [hpR] at hle hr
  linarith

/-- **Boundary half-ball surjectivity.** Every boundary polar point near a junction-slice value is the value of a seam
parameter near the slice point. -/
theorem halfball_bd (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox2 negative j δ η) {ζ₀ : ℂ}
    (hζ₀ : ‖ζ₀‖ < δ) {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 (((jTau j : ℂ), ζ₀) : ℂ × ℂ)) (hVs : V ⊆ jSrc δ η j) :
    ∀ᶠ y in 𝓝 (jPolarC negative j ((jTau j : ℂ), ζ₀)), y.1.im = normalRadius →
      ∃ q ∈ V, q.1.im = 0 ∧ jPolarC negative j q = y := by
  have hu₀ : |ζ₀.re| < 1 / 16 := (Complex.abs_re_le_norm _).trans_lt (hζ₀.trans hδ)
  have hA : jLocal negative j '' V ∈ 𝓝 (jPolarC negative j ((jTau j : ℂ), ζ₀)) := by
    rw [jPolarC_slice negative j hu₀, ← jLocal_map_nhds negative j hu₀]; exact Filter.image_mem_map hV
  have hB : jOut negative j '' V ∈ 𝓝 (jPolarC negative j ((jTau j : ℂ), ζ₀)) := by
    rw [jPolarC_slice negative j hu₀, ← slice_diff_zero negative j ζ₀ hu₀ |> sub_eq_zero.mp,
      ← jOut_map_nhds negative j hu₀]
    exact Filter.image_mem_map hV
  filter_upwards [hA, hB] with y hyA hyB hρ
  by_cases hr : y.1.re ≤ portRadius
  · obtain ⟨q, hqV, rfl⟩ := hyA
    have hq := hVs hqV
    obtain ⟨-, -, hσ, -⟩ := hbox.2 q hq
    have him : q.1.im = 0 := by
      rcases lt_trichotomy q.1.im 0 with h | h | h
      · exact absurd hρ (jLocal_rho_lt negative j hσ h).ne
      · exact h
      · exact absurd hρ (jLocal_rho_gt negative j hσ h).ne'
    refine ⟨q, hqV, him, ?_⟩
    have hAr := jLocal_r_seam negative j hδ hbox hq him
    rw [hAr] at hr
    have hsX : 0 ≤ jSide j * (q.1.re - jTau j) := by
      have h2 := jRL_pos' negative
      nlinarith
    have hzero : jWC j q • (jOut negative j q - jLocal negative j q) = 0 := by
      rcases hsX.lt_or_eq with h | h
      · rw [jWC_loc j h (by rw [him]; linarith), zero_smul]
      · have hX0 : q.1.re - jTau j = 0 := by
          have hs := jSide_sq j
          have : jSide j * (jSide j * (q.1.re - jTau j)) = 0 := by rw [← h, mul_zero]
          rwa [← mul_assoc, hs, one_mul] at this
        have hq' := slice_eq him hX0
        rw [hq', slice_diff_zero negative j q.2 ((Complex.abs_re_le_norm _).trans_lt (hq.2.2.trans hδ)), smul_zero]
    unfold jPolarC; rw [hzero, add_zero]
  · obtain ⟨q, hqV, rfl⟩ := hyB
    have hq := hVs hqV
    have him : q.1.im = 0 := by rw [jOut_rho] at hρ; linarith
    refine ⟨q, hqV, him, ?_⟩
    have hsX := seam_X_le negative j hδ hbox hq him (not_le.mp hr)
    unfold jPolarC; rw [jWC_out j hsX, one_smul, add_sub_cancel]


theorem contDiffOn_jPolar (negative j : Bool) {δ η : ℝ} (hbox : JBox negative j δ η) :
    ContDiffOn ℝ ∞ (jPolar negative j) (jPar δ η j) := by
  intro q hq
  obtain ⟨g1, g2, -, -, -⟩ := hbox q hq.1
  exact (cda_jPolar negative j hq.2 g1 g2).contDiffWithinAt

theorem isOpenMap_jPolar (negative j : Bool) {δ η : ℝ} (hbox : JBox negative j δ η) {V : Set (ℂ × ℂ)}
    (hVs : V ⊆ jPar δ η j) (hV : IsOpen V) : IsOpen (jPolar negative j '' V) :=
  (ift_package_on (isOpen_jPar δ η j) (contDiffOn_jPolar negative j hbox)
    (fun _ ha => isInvertible_jPolar negative j hbox ha)).1 V hVs hV

theorem continuousOn_jPolarC (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox negative j δ η) :
    ContinuousOn (jPolarC negative j) (jParC δ η j) := by
  intro q hq
  obtain ⟨g1, g2, -, -, -⟩ := hbox q hq.1
  exact (continuousAt_jPolarC negative j g1 g2 hq.2
    ((Complex.abs_re_le_norm _).trans_lt (hq.1.2.2.trans hδ))).continuousWithinAt

/-- **Interior half-ball surjectivity** (compactness and connectedness). -/
theorem halfball_int (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox2 negative j δ η) {ζ₀ : ℂ}
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hq₀ : (((jTau j : ℂ), ζ₀) : ℂ × ℂ) ∈ V)
    (hVs : V ⊆ jSrc δ η j) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, ‖y - jPolarC negative j ((jTau j : ℂ), ζ₀)‖ < r → y.1.im < normalRadius →
      y ∈ jPolar negative j '' (V ∩ {q | q.1.im < 0}) := by
  set q₀ : ℂ × ℂ := ((jTau j : ℂ), ζ₀) with hq₀def
  set y₀ := jPolarC negative j q₀ with hy₀
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.mp hV q₀ hq₀
  set ρ₀ := ρ₁ / 2 with hρ₀
  have hρ₀pos : 0 < ρ₀ := half_pos hρ₁
  have hcb : closedBall q₀ ρ₀ ⊆ V := (closedBall_subset_ball (by linarith)).trans hball
  set K := closedBall q₀ ρ₀ ∩ {q : ℂ × ℂ | q.1.im ≤ 0} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall q₀ ρ₀).inter_right (isClosed_le (Complex.continuous_im.comp continuous_fst) continuous_const)
  have hKsub : K ⊆ jParC δ η j := fun q hq => ⟨hVs (hcb hq.1), hq.2⟩
  have hcont : ContinuousOn (jPolarC negative j) K := (continuousOn_jPolarC negative j hδ hbox.1).mono hKsub
  have hinj : InjOn (jPolarC negative j) K := (injOn_jPolarC negative j hδ hbox.1).mono hKsub
  set F := K \ ball q₀ ρ₀ with hF
  have hFc : IsCompact F := hKc.diff isOpen_ball
  have hFim : IsClosed (jPolarC negative j '' F) := (hFc.image_of_continuousOn (hcont.mono sdiff_subset)).isClosed
  have hy₀F : y₀ ∉ jPolarC negative j '' F := by
    rintro ⟨q, hqF, hqe⟩
    have hq0K : q₀ ∈ K := ⟨mem_closedBall_self hρ₀pos.le, by simp [hq₀def]⟩
    have := hinj hqF.1 hq0K hqe
    exact hqF.2 (this ▸ mem_ball_self hρ₀pos)
  obtain ⟨r, hr, hrF⟩ := Metric.isOpen_iff.mp hFim.isOpen_compl y₀ hy₀F
  refine ⟨r, hr, fun y hy hyρ => ?_⟩
  -- the connected open half-ball
  set N := ball y₀ r ∩ {y : ℂ × ℂ | y.1.im < normalRadius} with hN
  have hNconv : Convex ℝ N := by
    refine (convex_ball y₀ r).inter ?_
    have : {y : ℂ × ℂ | y.1.im < normalRadius} = (fun y : ℂ × ℂ => y.1.im) ⁻¹' Iio normalRadius := rfl
    rw [this]
    exact (convex_Iio _).linear_preimage ((Complex.imLm).comp (LinearMap.fst ℝ ℂ ℂ))
  set I := jPolar negative j '' (ball q₀ ρ₀ ∩ {q : ℂ × ℂ | q.1.im < 0}) with hI
  have hIo : IsOpen I := isOpenMap_jPolar negative j hbox.1
    (fun q hq => ⟨hVs (hcb (ball_subset_closedBall hq.1)), hq.2⟩)
    (isOpen_ball.inter (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const))
  -- nonempty: approach the slice point from inside
  have hne : (N ∩ I).Nonempty := by
    have hc0 : ContinuousWithinAt (jPolarC negative j) K q₀ := hcont q₀ ⟨mem_closedBall_self hρ₀pos.le, by simp [hq₀def]⟩
    obtain ⟨ρ₂, hρ₂, hρ₂y⟩ := Metric.continuousWithinAt_iff.mp hc0 r hr
    set ε := min (ρ₂ / 2) (ρ₀ / 2) with hε
    have hεpos : 0 < ε := lt_min (half_pos hρ₂) (half_pos hρ₀pos)
    set q₁ : ℂ × ℂ := (q₀.1 - (ε : ℂ) * Complex.I, q₀.2) with hq₁
    have hd : dist q₁ q₀ = ε := by
      rw [dist_eq_norm, Prod.norm_def]
      simp only [hq₁, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel_left, sub_self, norm_zero, norm_neg, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hεpos.le]
      exact max_eq_left hεpos.le
    have him1 : q₁.1.im < 0 := by simp [hq₁, hq₀def, hεpos]
    have hq₁b : q₁ ∈ ball q₀ ρ₀ := by rw [mem_ball, hd]; linarith [min_le_right (ρ₂ / 2) (ρ₀ / 2)]
    have hq₁K : q₁ ∈ K := ⟨ball_subset_closedBall hq₁b, him1.le⟩
    have hval := hρ₂y hq₁K (by rw [hd]; linarith [min_le_left (ρ₂ / 2) (ρ₀ / 2)])
    refine ⟨jPolar negative j q₁, ⟨?_, ?_⟩, q₁, ⟨hq₁b, him1⟩, rfl⟩
    · rw [← jPolarC_of_neg negative j him1]; exact hval
    · rw [← jPolarC_of_neg negative j him1]
      exact jPolarC_rho_lt negative j hbox (hVs (hcb hq₁K.1)) him1
  -- closed in the half-ball
  have hcl : closure I ∩ N ⊆ I := by
    rintro y' ⟨hy'c, hy'N⟩
    have hIK : I ⊆ jPolarC negative j '' K := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, ⟨ball_subset_closedBall hq.1, show q.1.im ≤ 0 from (show q.1.im < 0 from hq.2).le⟩,
        jPolarC_of_neg negative j hq.2⟩
    have hKim : IsClosed (jPolarC negative j '' K) := (hKc.image_of_continuousOn hcont).isClosed
    obtain ⟨q, hqK, hqe⟩ := (closure_minimal hIK hKim) hy'c
    have hqb : q ∈ ball q₀ ρ₀ := by
      by_contra hqn
      exact hrF hy'N.1 ⟨q, ⟨hqK, hqn⟩, hqe⟩
    have hqim : q.1.im < 0 := by
      rcases (show q.1.im ≤ 0 from hqK.2).lt_or_eq with h | h
      · exact h
      · have := jPolarC_rho_zero negative j hbox (hVs (hcb hqK.1)) h
        rw [hqe] at this
        exact absurd this (ne_of_lt hy'N.2)
    exact ⟨q, ⟨hqb, hqim⟩, (jPolarC_of_neg negative j hqim).symm.trans hqe⟩
  have hsub := hNconv.isPreconnected.subset_of_closure_inter_subset hIo hne hcl
  obtain ⟨q, hq, hqe⟩ := hsub ⟨mem_ball_iff_norm.mpr hy, hyρ⟩
  exact ⟨q, ⟨hball (ball_subset_ball (by linarith) hq.1), hq.2⟩, hqe⟩


/-- **Half-ball surjectivity at the junction slice.** The closed parent polar map sends every neighbourhood of a
slice point onto a relative neighbourhood of its value in the closed half-space `ρ ≤ normalRadius`. -/
theorem halfball (negative j : Bool) {δ η : ℝ} (hδ : δ < 1 / 16) (hbox : JBox2 negative j δ η) {ζ₀ : ℂ}
    (hζ₀ : ‖ζ₀‖ < δ) {V : Set (ℂ × ℂ)} (hV : IsOpen V) (hq₀ : (((jTau j : ℂ), ζ₀) : ℂ × ℂ) ∈ V)
    (hVs : V ⊆ jSrc δ η j) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, ‖y - jPolarC negative j ((jTau j : ℂ), ζ₀)‖ < r → y.1.im ≤ normalRadius →
      ∃ q ∈ V, q.1.im ≤ 0 ∧ jPolarC negative j q = y := by
  obtain ⟨r₁, hr₁, h₁⟩ := halfball_int negative j hδ hbox hV hq₀ hVs
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff.mp
    (halfball_bd negative j hδ hbox hζ₀ (hV.mem_nhds hq₀) hVs)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy hρ => ?_⟩
  rcases hρ.lt_or_eq with h | h
  · obtain ⟨q, ⟨hqV, hqim⟩, hqe⟩ := h₁ y (hy.trans_le (min_le_left _ _)) h
    exact ⟨q, hqV, (show q.1.im < 0 from hqim).le, (jPolarC_of_neg negative j hqim).trans hqe⟩
  · obtain ⟨q, hqV, hqim, hqe⟩ := h₂ (by rw [dist_eq_norm]; exact hy.trans_le (min_le_right _ _)) h
    exact ⟨q, hqV, hqim.le, hqe⟩

end Poincare4D.ThreeStageSmoothAtlas
