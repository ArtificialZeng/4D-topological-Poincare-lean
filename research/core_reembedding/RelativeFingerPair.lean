import FingerPairModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Compactly source-supported regular finger-pair birth.  The cutoff is an
actual smooth bump with fixed radii.  Outside its support the entire moving
sheet and all its normal-fiber parameters remain unchanged.  It is not a
proof of the global complement pi-one improvement in Freedman Lemma 3.1.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.RelativeFingerPair
open Set Metric Topology KinkyPlumbing Filter
open scoped ContDiff Manifold

/-- A concrete cutoff, not input geometric data. -/
def cutoff : ContDiffBump (0 : Plane) where
  rIn := 1 / 64
  rOut := 1 / 32
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def normal (t : ℝ) (z : Plane) : Plane :=
  ((z.re ^ 2 - t * cutoff z : ℝ) : Plane) + (z.im : Plane) * Complex.I

def sheet (t : ℝ) (z : Plane) : Ambient := (z, normal t z)

theorem contDiff_normal_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => normal p.1 p.2) :=
  (Complex.ofRealCLM.contDiff.comp
    (((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).sub
      (contDiff_fst.mul (cutoff.contDiff.comp contDiff_snd)))).add
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const)

theorem contDiff_sheet_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => sheet p.1 p.2) :=
  contDiff_snd.prodMk contDiff_normal_joint

theorem contDiff_normal (t : ℝ) : ContDiff ℝ ∞ (normal t) :=
  contDiff_normal_joint.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_sheet (t : ℝ) : ContDiff ℝ ∞ (sheet t) :=
  contDiff_id.prodMk (contDiff_normal t)

theorem fderiv_sheet (t : ℝ) (z : Plane) :
    fderiv ℝ (sheet t) z = (ContinuousLinearMap.id ℝ Plane).prod
      (fderiv ℝ (normal t) z) :=
  ((hasFDerivAt_id z).prodMk
    ((contDiff_normal t).differentiable (by simp) z).hasFDerivAt).fderiv

theorem injective_sheet_derivative (t : ℝ) (z : Plane) :
    Function.Injective (fderiv ℝ (sheet t) z) := by
  intro u v h
  simpa only [fderiv_sheet, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] using
    congrArg Prod.fst h

theorem isImmersionAt_sheet (t : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞ (sheet t) z := by
  apply DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) (contDiff_sheet t).contMDiff z
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (sheet t z)).symm.injective.comp
    ((injective_sheet_derivative t z).comp (NormedSpace.fromTangentSpace z).injective)

theorem isEmbedding_sheet (t : ℝ) : IsEmbedding (sheet t) :=
  isEmbedding_graph (contDiff_normal t).continuous

theorem normal_eq_zero_iff (t : ℝ) (z : Plane) :
    normal t z = 0 ↔ z.im = 0 ∧ z.re ^ 2 = t * cutoff z := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    norm_num [normal, pow_two] at hr hi
    exact ⟨hi, by nlinarith⟩
  · rintro ⟨hi, hr⟩
    simp [normal, hi, hr]

theorem normal_eq_polynomial {t : ℝ} {z : Plane} (hz : ‖z‖ ≤ 1 / 64) :
    normal t z = FingerPair.normal t z := by
  have hc : cutoff z = 1 := cutoff.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
  simp [normal, FingerPair.normal, hc]

theorem normal_eventually_eq_polynomial {t : ℝ} {z : Plane} (hz : ‖z‖ < 1 / 64) :
    normal t =ᶠ[𝓝 z] FingerPair.normal t := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with v hv
  exact normal_eq_polynomial (mem_ball_zero_iff.mp hv).le

/-- The unchanged region is independent of the parameter. -/
theorem sheet_eq_zero_off_support (t : ℝ) {z : Plane} (hz : 1 / 32 ≤ ‖z‖) :
    sheet t z = sheet 0 z := by
  have hc : cutoff z = 0 := cutoff.zero_of_le_dist (by simpa [cutoff] using hz)
  simp [sheet, normal, hc]

theorem normal_eq_zero_implies_inner {t : ℝ} {z : Plane}
    (ht : t < (1 / 64 : ℝ) ^ 2) (hz : normal t z = 0) : ‖z‖ < 1 / 64 := by
  obtain ⟨hi, hr⟩ := (normal_eq_zero_iff t z).mp hz
  have hzre : z = (z.re : Plane) := Complex.ext rfl (by simpa using hi)
  have hnn := cutoff.nonneg (x := z)
  have hle := cutoff.le_one (x := z)
  have ht0 : 0 ≤ t := by
    by_contra h
    have hlt : t < 0 := lt_of_not_ge h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re]
    have hz0 : z = 0 := Complex.ext hre hi
    have hc : cutoff z = 1 := by
      subst z
      exact cutoff.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 64))
    rw [hc, mul_one] at hr
    nlinarith
  have hs : z.re ^ 2 < (1 / 64 : ℝ) ^ 2 := by nlinarith
  rw [hzre, Complex.norm_real]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem disjoint_before (t : ℝ) (ht : t < 0) :
    Disjoint (range (sheet t)) (range (leftBranch : Plane → Ambient)) := by
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨v, hv⟩
  have hz : normal t z = 0 := (congrArg Prod.snd hv).symm
  have hinner := normal_eq_zero_implies_inner (by nlinarith) hz
  have hp : FingerPair.normal t z = 0 := (normal_eq_polynomial hinner.le).symm.trans hz
  have hh := (FingerPair.normal_eq_zero_iff t z).mp hp
  nlinarith [sq_nonneg z.re]

/-- No intersections hide in the transition region of the cutoff. -/
theorem sheet_eq_fixed_square_iff {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 64)
    (z v : Plane) :
    sheet (s ^ 2) z = leftBranch v ↔
      (z = (s : Plane) ∧ v = (s : Plane)) ∨
      (z = (-s : Plane) ∧ v = (-s : Plane)) := by
  constructor
  · intro h
    have hn : normal (s ^ 2) z = 0 := congrArg Prod.snd h
    have hi := normal_eq_zero_implies_inner (by nlinarith) hn
    have he : sheet (s ^ 2) z = FingerPair.sheet (s ^ 2) z :=
      Prod.ext rfl (normal_eq_polynomial hi.le)
    exact (FingerPair.sheet_eq_fixed_square_iff s z v).mp (he.symm.trans h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    all_goals
      have hn : ‖(s : Plane)‖ = s := by simp [abs_of_pos hs0]
      have hn' : ‖(-s : Plane)‖ = s := by simpa using hn
      have hi : ‖(s : Plane)‖ ≤ 1 / 64 := hn.le.trans hs.le
      have hi' : ‖(-s : Plane)‖ ≤ 1 / 64 := hn'.le.trans hs.le
      first
        | exact Prod.ext rfl ((normal_eq_polynomial hi).trans (by simp [FingerPair.normal]))
        | exact Prod.ext rfl ((normal_eq_polynomial hi').trans (by simp [FingerPair.normal]))

/-- A smooth parameter path from the disjoint position to the paired position. -/
def parameter (s : ℝ) (u : ℝ) : ℝ := (2 * u - 1) * s ^ 2

def regularFamily (s : ℝ) (u : ℝ) (z : Plane) : Ambient := sheet (parameter s u) z

theorem contDiff_regularFamily (s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => regularFamily s p.1 p.2) := by
  unfold regularFamily parameter
  exact contDiff_sheet_joint.comp
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).mul contDiff_const |>.prodMk
      contDiff_snd)

@[simp] theorem regularFamily_zero (s : ℝ) (z : Plane) :
    regularFamily s 0 z = sheet (-(s ^ 2)) z := by simp [regularFamily, parameter]

@[simp] theorem regularFamily_one (s : ℝ) (z : Plane) :
    regularFamily s 1 z = sheet (s ^ 2) z := by norm_num [regularFamily, parameter]

theorem regularFamily_fixed_off_support (s u v : ℝ) {z : Plane}
    (hz : 1 / 32 ≤ ‖z‖) : regularFamily s u z = regularFamily s v z :=
  (sheet_eq_zero_off_support _ hz).trans (sheet_eq_zero_off_support _ hz).symm

/-- Every normal fiber, not merely the zero section, has an explicit inverse. -/
def neighborhood (t : ℝ) : Ambient ≃ₜ Ambient where
  toFun p := (p.1, p.2 + normal t p.1)
  invFun p := (p.1, p.2 - normal t p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add ((contDiff_normal t).continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub ((contDiff_normal t).continuous.comp continuous_fst))

@[simp] theorem neighborhood_zero_normal (t : ℝ) (z : Plane) :
    neighborhood t (z, 0) = sheet t z := by simp [neighborhood, sheet]

theorem neighborhood_fixed_off_support (t : ℝ) (p : Ambient) (hp : 1 / 32 ≤ ‖p.1‖) :
    neighborhood t p = neighborhood 0 p := by
  have hc : cutoff p.1 = 0 := cutoff.zero_of_le_dist (by simpa [cutoff] using hp)
  simp [neighborhood, normal, hc]

/-- The derivatives are obtained from the real moving map near a zero. -/
theorem fderiv_sheet_of_inner (t : ℝ) {z : Plane} (hz : ‖z‖ < 1 / 64) :
    fderiv ℝ (sheet t) z = fderiv ℝ (FingerPair.sheet t) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [normal_eventually_eq_polynomial (t := t) hz] with v hv
  exact Prod.ext rfl hv

def crossingFrame (t : ℝ) (z v : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (sheet t) z).coprod (fderiv ℝ (leftBranch : Plane → Ambient) v)

theorem crossingFrame_of_inner (t : ℝ) {z : Plane} (v : Plane) (hz : ‖z‖ < 1 / 64) :
    crossingFrame t z v = FingerPair.crossingFrame t z v := by
  rw [crossingFrame, FingerPair.crossingFrame, fderiv_sheet_of_inner t hz]

theorem opposite_crossing_determinants {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 64) :
    (crossingFrame (s ^ 2) (s : Plane) (s : Plane)).toLinearMap.det = 2 * s ∧
    (crossingFrame (s ^ 2) (-s : Plane) (-s : Plane)).toLinearMap.det = -(2 * s) := by
  have hn : ‖(s : Plane)‖ < 1 / 64 := by simpa [abs_of_pos hs0] using hs
  have hn' : ‖(-s : Plane)‖ < 1 / 64 := by simpa using hn
  rw [crossingFrame_of_inner _ _ hn, crossingFrame_of_inner _ _ hn']
  exact FingerPair.opposite_crossing_determinants s

end Poincare4D.CoreReembedding.RelativeFingerPair
