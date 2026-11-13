import PCA2Formula
import PCollEstimate
import PCollHomeo
import SeamChart

/-! Fallback-free coordinate constructors and proved membership bounds. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
namespace PCA2
open Set Metric ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
open DifferentialGeometry.Topology (loopCircle)

theorem tube_radius_lt_sixteenth {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    ExplicitFiniteGeneratorTubes.radius sign k < 1 / 16 := by
  have h := ((ExplicitFiniteGeneratorTubes.radius_lt sign k).trans
    (ExplicitProtectedTube.radius_lt (sign k))).trans (ExplicitPeriodicTube.radius_lt_width (sign k))
  have hw : BoundaryPeriodicFamily.width ≤ gap / 2 := min_le_left _ _
  norm_num [gap, normalRadius, portRadius] at hw
  exact h.trans_le hw

/-- Actual attaching torus coordinates; no default point or membership branch. -/
def coreTorus {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (q : ℂ × ℂ)
    (hζ : ‖q.2‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k) : FiniteKinkPorts.OuterTorus N :=
  ((FiniteOuterCoordinates.circleCoordinate N).symm ((q.1.re : ℝ) : loopCircle),
    ⟨(normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2, by
      have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
      have hr : 0 < normalRadius := by norm_num [normalRadius]
      apply mem_closedBall_zero_iff.mpr
      calc
        ‖(normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • q.2‖ =
            (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) * ‖q.2‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hδ)]
        _ ≤ (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) *
            ExplicitFiniteGeneratorTubes.radius sign k :=
          mul_le_mul_of_nonneg_left hζ (div_pos hr hδ).le
        _ = normalRadius := div_mul_cancel₀ _ hδ.ne'⟩)

/-- The radial membership estimate is independent of the regularized angles. -/
theorem radial_cross_mem {D σ : ℝ} (hD : 0 ≤ D) (hDn : D ≤ normalRadius)
    (hσ : |σ| ≤ gap) (a b : ℝ) :
    (collarRadius1 D σ • (Circle.exp a : ℂ), collarRadius2 D σ • (Circle.exp b : ℂ)) ∈
      KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := collarRadius_bounds hD σ
  have h01 : 0 ≤ collarRadius1 D σ := by linarith
  have h02 : 0 ≤ collarRadius2 D σ := by linarith
  have hg : normalRadius + gap = portRadius := by unfold gap; ring
  have hn1 : ‖collarRadius1 D σ • (Circle.exp a : ℂ)‖ = collarRadius1 D σ := by
    rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg h01]
  have hn2 : ‖collarRadius2 D σ • (Circle.exp b : ℂ)‖ = collarRadius2 D σ := by
    rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg h02]
  change (_ ∧ _) ∨ (_ ∧ _)
  rw [hn1, hn2]
  rcases h5 with hs | hs
  · exact Or.inr ⟨hs.trans (sub_le_self _ (div_nonneg hD (by norm_num))),
      h4.trans ((add_le_add_right hσ normalRadius).trans hg.le)⟩
  · exact Or.inl ⟨h3.trans ((add_le_add_right hσ normalRadius).trans hg.le),
      hs.trans (sub_le_self _ (div_nonneg hD (by norm_num)))⟩

/-- Sufficient membership estimate for either corrected local collar. -/
theorem local_mem_of_base_bound (negative : Bool) (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hD : 0 ≤ -q.1.im) (hDn : -q.1.im ≤ normalRadius)
    (hb : |(collarBase negative (regDepth lam (-q.1.im) q.2)
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * q.1.re), q.2.re)).1| ≤ gap) :
    collarRealR negative lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  exact radial_cross_mem hD hDn hb _ _

/-- Uniform negative-sign base estimate, with a half-eta margin in longitudinal time. -/
theorem negative_base_bound {d η u z : ℝ} (hd : 0 ≤ d) (hdη : d ≤ η)
    (hη32 : η ≤ 1 / 32) (hz : |z| ≤ 1 / 16)
    (hulo : Real.pi / 2 - gap + η / 2 ≤ u)
    (huhi : u ≤ 3 * Real.pi / 2 + gap - η / 2) :
    |(collarBase true d (u, z)).1| ≤ gap := by
  have hlip := graph_lip hd (by norm_num : 0 ≤ (0 : ℝ)) (u + z / 2)
  rw [sub_zero, abs_of_nonneg hd, smoothGraph_zero] at hlip
  obtain ⟨hl, hh⟩ := abs_le.mp hlip
  obtain ⟨hzlo, hzhi⟩ := abs_le.mp hz
  change |(smoothGraph d (u + z / 2) - u + z / 2) / 2| ≤ gap
  rw [abs_le]
  unfold BoundaryLocalFlowbox.graph at hl hh
  by_cases hleft : u + z / 2 ≤ Real.pi / 2
  · have hright : u + z / 2 ≤ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    rw [max_eq_right (by linarith : u + z / 2 - Real.pi / 2 ≤ 0),
      max_eq_right (by linarith : u + z / 2 - 3 * Real.pi / 2 ≤ 0)] at hl hh
    norm_num [gap, normalRadius, portRadius] at hulo huhi ⊢
    constructor <;> linarith
  · by_cases hright : u + z / 2 ≤ 3 * Real.pi / 2
    · rw [max_eq_left (by linarith : 0 ≤ u + z / 2 - Real.pi / 2),
        max_eq_right (by linarith : u + z / 2 - 3 * Real.pi / 2 ≤ 0)] at hl hh
      norm_num [gap, normalRadius, portRadius] at hulo huhi ⊢
      constructor <;> linarith
    · rw [max_eq_left (by linarith : 0 ≤ u + z / 2 - Real.pi / 2),
        max_eq_left (by linarith : 0 ≤ u + z / 2 - 3 * Real.pi / 2)] at hl hh
      norm_num [gap, normalRadius, portRadius] at hulo huhi ⊢
      constructor <;> linarith

/-- Negative-sign local membership from explicit depth, time and transverse bounds. -/
theorem negative_local_mem (lam : ℝ → ℝ) (q : ℂ × ℂ) {η : ℝ}
    (hD : 0 ≤ -q.1.im) (hDn : -q.1.im ≤ normalRadius)
    (hdη : regDepth lam (-q.1.im) q.2 ≤ η) (hη32 : η ≤ 1 / 32)
    (hz : |q.2.re| ≤ 1 / 16)
    (hulo : Real.pi / 2 - gap + η / 2 ≤
      AffineMap.lineMap (leftParameter true) (rightParameter true) (2 * q.1.re))
    (huhi : AffineMap.lineMap (leftParameter true) (rightParameter true) (2 * q.1.re) ≤
      3 * Real.pi / 2 + gap - η / 2) :
    collarRealR true lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  apply local_mem_of_base_bound true lam q hD hDn
  exact negative_base_bound (Real.sqrt_nonneg _) hdη hη32 hz hulo huhi

/-- For the positive sign the base bound is uniform over the whole local phase interval. -/
theorem positive_local_mem (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (hD : 0 ≤ -q.1.im) (hDn : -q.1.im ≤ normalRadius)
    (ht : q.1.re ∈ Icc (0 : ℝ) (1 / 2)) :
    collarRealR false lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  apply local_mem_of_base_bound false lam q hD hDn
  simp only [collarBase, Bool.false_eq_true, ↓reduceIte, leftParameter, rightParameter]
  rw [lineMap_real]
  norm_num [gap, normalRadius, portRadius] at *
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- The pinned local interval supplies the negative-sign longitudinal margin. -/
theorem negative_time_bounds {η τ : ℝ} (hη : 0 ≤ η) (htlo : η ≤ τ) (hthi : τ ≤ 1 / 2 - η) :
    Real.pi / 2 - gap + η / 2 ≤
      AffineMap.lineMap (leftParameter true) (rightParameter true) (2 * τ) ∧
    AffineMap.lineMap (leftParameter true) (rightParameter true) (2 * τ) ≤
      3 * Real.pi / 2 + gap - η / 2 := by
  have ha : 0 ≤ Real.pi + 1 / 4 := by positivity
  have h1 := mul_nonneg (sub_nonneg.mpr htlo) ha
  have h2 := mul_nonneg (sub_nonneg.mpr hthi) ha
  have h3 := mul_nonneg hη Real.pi_pos.le
  norm_num [leftParameter, rightParameter, lineMap_real, gap, normalRadius, portRadius]
  constructor <;> nlinarith

/-- Full local membership on the pinned interval, for both signs and every profile. -/
theorem parent_local_mem (negative : Bool) (lam : ℝ → ℝ) {δ ε η L κ : ℝ}
    (hp : IsProfile lam δ L κ) (hδ : 0 < δ) (hη : 0 < η) (hη32 : η ≤ 1 / 32)
    (hsmall : δ + ε ≤ 1 / 16) (hfits : ε + κ ≤ η) (q : ℂ × ℂ)
    (hq : q ∈ parentSide δ ε) (htlo : η ≤ q.1.re) (hthi : q.1.re ≤ 1 / 2 - η) :
    collarRealR negative lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  have hD : 0 ≤ -q.1.im := neg_nonneg.mpr hq.2
  have hDε : -q.1.im < ε := lt_of_le_of_lt (neg_le_abs _) hq.1.1
  have hDn : -q.1.im ≤ normalRadius := by norm_num [normalRadius]; linarith
  have hreg : regDepth lam (-q.1.im) q.2 ≤ η :=
    (regDepth_le_add hp hD q.2).trans (by linarith)
  have hz : |q.2.re| ≤ 1 / 16 :=
    (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans hsmall)
  cases negative with
  | false => exact positive_local_mem lam q hD hDn ⟨by linarith, by linarith⟩
  | true =>
    obtain ⟨hlo, hhi⟩ := negative_time_bounds hη.le htlo hthi
    exact negative_local_mem lam q hD hDn hreg hη32 hz hlo hhi

/-- Port-disk membership follows from explicit polar inequalities. -/
theorem disk_mem_of_polar {n : ℕ} (negative j : Bool) (k : Fin n) (p : ℂ × ℂ)
    (hr : normalRadius < p.1.re) (hr' : p.1.re < 1 / 2) (hw : |p.1.im| ≤ normalRadius) :
    jDisk negative (FiniteKinkPorts.center (k, j)) p ∈ cReg (k, j) := by
  have hnormal : 0 < normalRadius := by norm_num [normalRadius]
  have h0 : 0 ≤ p.1.re := (hnormal.trans hr).le
  have he (r t : ℝ) : ‖r • expI t‖ = |r| := by rw [norm_smul, Real.norm_eq_abs, norm_expI, mul_one]
  have hb : dist (jDisk negative (FiniteKinkPorts.center (k, j)) p).1
      (FiniteKinkPorts.center (k, j)) = p.1.re := by
    simp only [jDisk, dist_eq_norm, add_sub_cancel_left, he, abs_of_nonneg h0]
  exact ⟨hb ▸ hr, hb ▸ hr', by simpa only [jDisk, he] using hw⟩

/-- Parent outside coordinates belong to the actual block, including arc endpoints. -/
theorem outside_mem {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (q : ℂ × ℂ)
    (ht : q.1.re ∈ Icc (1 / 2 : ℝ) 1)
    (hu : |q.2.re| < BoundaryPeriodicFamily.outsideWidth) (hu16 : |q.2.re| ≤ 1 / 16)
    (hD : -normalRadius ≤ q.1.im) (hparent : q.1.im ≤ 0) :
    ∃ o : FiniteKinkPorts.Outside n, ((o.1 : ℂ), (o.2 : ℂ)) = parentCoord sign k q := by
  have ht' : 2 - 2 * q.1.re ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hspec := BoundaryPeriodicOutside.exists_uniform_strip_strict.choose_spec
  have hob := (hspec.2.1 _ ht' _ hu).1
  have hc := gamma_mem_corridor ht' hu16
  have htr : FiniteKinkGeneratorTubes.translation k
      (BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re) =
      FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re := by
    rw [FiniteKinkGeneratorTubes.translation, Homeomorph.coe_addLeft]
  have hb : (parentCoord sign k q).1 ∈ FiniteKinkPorts.Base n := by
    change FiniteKinkGeneratorTubes.blockCenter k + BoundaryPeriodicOutside.gamma
      (2 - 2 * q.1.re) q.2.re ∈ FiniteKinkPorts.Base n
    rw [← htr]
    exact FiniteKinkGeneratorTubes.translation_mem_base k hob hc
  have hw : (parentCoord sign k q).2 ∈ closedBall 0 normalRadius := by
    apply mem_closedBall_zero_iff.mpr
    change ‖(normalRadius + q.1.im) • (Circle.exp _ : ℂ)‖ ≤ normalRadius
    rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg (by linarith)]
    linarith
  exact ⟨(⟨_, hb⟩, ⟨_, hw⟩), rfl⟩

/-- Fallback-free typed local point. Its membership hypothesis is discharged above for the positive sign. -/
def localPoint {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (lam : ℝ → ℝ) (q : ℂ × ℂ)
    (h : collarRealR (sign k) lam (toCollar q) ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius) :
    FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.localInclusion sign k
    ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)

/-- Fallback-free typed cone point, with three scalar inequalities as input. -/
def conePoint {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (lam : ℝ → ℝ) (η : ℝ) (j : Bool)
    (q : ℂ × ℂ) (hr : normalRadius < (jPolarR2 (sign k) j lam η q).1.re)
    (hr' : (jPolarR2 (sign k) j lam η q).1.re < 1 / 2)
    (hw : |(jPolarR2 (sign k) j lam η q).1.im| ≤ normalRadius) : FiniteKinkPlumbing.Space sign :=
  cdisk sign (k, j) ⟨_, disk_mem_of_polar (sign k) j k _ hr hr' hw⟩

end PCA2
end Poincare4D.ParentCollarLead
