import RelativeFingerPair
import Poincare4D.FiniteNormalCharts

/-!
The relative finger-pair family inside the original actual finite plumbing
quotient.  Its fixed sheet is exactly the canonical coreDisk on the stated
open disk.  Whole-neighborhood maps use the already proved actual quotient
chart, so all quotient fibers, not only the displayed two points, are checked.
No global Casson move or pi-one-negligibility conclusion is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ActualFingerPair
open Set Metric Topology KinkyPlumbing
open RelativeFingerPair
variable {n : ℕ}

abbrev Source := ball (0 : Plane) (1 / 16)
abbrev Time := Icc (-((1 / 128 : ℝ) ^ 2)) ((1 / 128 : ℝ) ^ 2)

private theorem center_norm_ge_one (a : FiniteKinkPorts.Label n) :
    1 ≤ ‖FiniteKinkPorts.center a‖ := by
  rw [FiniteKinkPorts.center, Complex.norm_real]
  by_cases hk : a.1.val = 0
  · cases hb : a.2 <;> norm_num [FiniteKinkPorts.centerReal, hk, hb]
  · have hk' : (1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast (show 1 ≤ a.1.val by omega)
    have hc : 1 ≤ FiniteKinkPorts.centerReal a := by
      cases hb : a.2 <;> simp only [FiniteKinkPorts.centerReal, hb, Bool.false_eq_true,
        ↓reduceIte] <;> linarith
    exact hc.trans (le_abs_self _)

/-- This actual free source disk exists for every n, including n=0. -/
theorem small_mem_freeBase (z : Source) : (z : Plane) ∈ FiniteKinkAtlas.freeBase n := by
  have hz : ‖(z : Plane)‖ < 1 / 16 := mem_ball_zero_iff.mp z.2
  refine ⟨?_, fun a => ?_⟩
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [FiniteKinkPorts.outerRadius]
    linarith
  · have hc := center_norm_ge_one a
    have ht := dist_triangle (FiniteKinkPorts.center a) (z : Plane) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (FiniteKinkPorts.center a)] at ht
    norm_num [GlobalSelfPlumbing.portRadius]
    linarith

private theorem norm_normal_bound (t : Time) (z : Source) :
    ‖RelativeFingerPair.normal t z‖ < GlobalSelfPlumbing.normalRadius := by
  have hz : ‖(z : Plane)‖ < 1 / 16 := mem_ball_zero_iff.mp z.2
  have hr := Complex.abs_re_le_norm (z : Plane)
  have hi := Complex.abs_im_le_norm (z : Plane)
  have hchi0 := RelativeFingerPair.cutoff.nonneg (x := (z : Plane))
  have hchi1 := RelativeFingerPair.cutoff.le_one (x := (z : Plane))
  have ht : |(t : ℝ)| ≤ (1 / 128 : ℝ) ^ 2 := abs_le.mpr t.2
  have hb : |(z : Plane).re ^ 2 - (t : ℝ) * RelativeFingerPair.cutoff z| ≤
      (z : Plane).re ^ 2 + |(t : ℝ)| := by
    have h := norm_sub_le ((z : Plane).re ^ 2) ((t : ℝ) * RelativeFingerPair.cutoff z)
    simp only [Real.norm_eq_abs] at h
    rw [abs_of_nonneg (sq_nonneg (z : Plane).re), abs_mul, abs_of_nonneg hchi0] at h
    have hm : |(t : ℝ)| * RelativeFingerPair.cutoff z ≤ |(t : ℝ)| := by
      nlinarith [abs_nonneg (t : ℝ)]
    linarith
  have hn : ‖RelativeFingerPair.normal t z‖ ≤
      |(z : Plane).re ^ 2 - (t : ℝ) * RelativeFingerPair.cutoff z| + |(z : Plane).im| := by
    have h := norm_add_le
      (((z : Plane).re ^ 2 - (t : ℝ) * RelativeFingerPair.cutoff z : ℝ) : Plane)
      (((z : Plane).im : Plane) * Complex.I)
    simpa only [RelativeFingerPair.normal, Complex.norm_real, norm_mul,
      Complex.norm_I, mul_one, Real.norm_eq_abs] using h
  have hre := abs_le.mp (hr.trans hz.le)
  have him := hi.trans hz.le
  change ‖RelativeFingerPair.normal t z‖ < 1 / 8
  nlinarith

/-- The whole parameter family lands in the same actual quotient open chart. -/
def movingCoordinates (t : Time) (z : Source) : FiniteNormalGerms.outsideSource n :=
  ⟨RelativeFingerPair.sheet t z, small_mem_freeBase z, norm_normal_bound t z⟩

def fixedCoordinates (z : Source) : FiniteNormalGerms.outsideSource n :=
  ⟨leftBranch z, small_mem_freeBase z, by norm_num [GlobalSelfPlumbing.normalRadius]⟩

def moving (sign : Fin n → Bool) (t : Time) (z : Source) : FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign (movingCoordinates t z)

def fixed (sign : Fin n → Bool) (z : Source) : FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign (fixedCoordinates z)

theorem continuous_moving_joint (sign : Fin n → Bool) :
    Continuous (fun p : Time × Source => moving sign p.1 p.2) := by
  apply (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp
  apply Continuous.subtype_mk
  exact RelativeFingerPair.contDiff_sheet_joint.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem continuous_fixed (sign : Fin n → Bool) : Continuous (fixed sign) :=
  (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).continuous.comp
    ((contDiff_leftBranch.continuous.comp continuous_subtype_val).subtype_mk _)

/-- The actual inverse chart reads the entire moving map literally. -/
theorem moving_chart_read (sign : Fin n → Bool) (t : Time) (z : Source) :
    ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm
      ⟨moving sign t z, ⟨movingCoordinates t z, rfl⟩⟩ : Ambient) =
      RelativeFingerPair.sheet t z := by
  exact congrArg Subtype.val ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm_apply_apply
    (movingCoordinates t z))

theorem fixed_chart_read (sign : Fin n → Bool) (z : Source) :
    ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm
      ⟨fixed sign z, ⟨fixedCoordinates z, rfl⟩⟩ : Ambient) = leftBranch z := by
  exact congrArg Subtype.val ((FiniteNormalGerms.outsideRangeHomeomorph sign).symm_apply_apply
    (fixedCoordinates z))

theorem isEmbedding_moving (sign : Fin n → Bool) (t : Time) : IsEmbedding (moving sign t) := by
  apply (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).isEmbedding.comp
  exact IsEmbedding.of_comp
    (((RelativeFingerPair.contDiff_sheet t).continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val
    ((RelativeFingerPair.isEmbedding_sheet t).comp IsEmbedding.subtypeVal)

theorem isEmbedding_fixed (sign : Fin n → Bool) : IsEmbedding (fixed sign) := by
  apply (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).isEmbedding.comp
  exact IsEmbedding.of_comp
    ((contDiff_leftBranch.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val
    ((isEmbedding_graph continuous_const).comp IsEmbedding.subtypeVal)

def sourcePoint (z : Source) : FiniteKinkCore.SourceDisk n :=
  ⟨(z : Plane), (FiniteKinkAtlas.freeBase_subset n (small_mem_freeBase z)).1⟩

/-- The stationary sheet is the literal original core, not a substitute map. -/
theorem fixed_eq_actualCore (sign : Fin n → Bool) (z : Source) :
    fixed sign z = FiniteKinkCore.coreDisk sign (sourcePoint z) := by
  have hz : sourcePoint z ∈ FiniteKinkCore.outerPiece n :=
    FiniteKinkAtlas.freeBase_subset n (small_mem_freeBase z)
  rw [FiniteKinkCore.core_on_outerPiece sign ⟨sourcePoint z, hz⟩]
  rfl

theorem moving_fixed_iff (sign : Fin n → Bool) (t : Time) (z v : Source) :
    moving sign t z = fixed sign v ↔
      RelativeFingerPair.sheet t z = leftBranch v := by
  change FiniteNormalGerms.outsideChart sign (movingCoordinates t z) =
    FiniteNormalGerms.outsideChart sign (fixedCoordinates v) ↔ _
  rw [(FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective.eq_iff]
  exact Subtype.ext_iff

/-- The previous position is unchanged on a whole neighborhood of the source boundary. -/
theorem moving_eq_zero_off_support (sign : Fin n → Bool) (t : Time)
    (z : Source) (hz : 1 / 32 ≤ ‖(z : Plane)‖) :
    moving sign t z = moving sign ⟨0, by norm_num⟩ z := by
  apply congrArg (FiniteNormalGerms.outsideChart sign)
  apply Subtype.ext
  exact RelativeFingerPair.sheet_eq_zero_off_support t hz

theorem disjoint_before (sign : Fin n → Bool) (t : Time) (ht : (t : ℝ) < 0) :
    Disjoint (range (moving sign t)) (range (fixed sign)) := by
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨v, hv⟩
  have h := (moving_fixed_iff sign t z v).mp hv.symm
  exact disjoint_left.mp (RelativeFingerPair.disjoint_before t ht) ⟨z, rfl⟩ ⟨v, h.symm⟩

/-- The entire actual intersection source-pair set, not just two exhibited points. -/
theorem moving_fixed_positive_iff (sign : Fin n → Bool) {s : ℝ}
    (hs0 : 0 < s) (hs : s ≤ 1 / 128) (z v : Source) :
    moving sign ⟨s ^ 2, by constructor <;> nlinarith⟩ z = fixed sign v ↔
      ((z : Plane) = (s : Plane) ∧ (v : Plane) = (s : Plane)) ∨
      ((z : Plane) = (-s : Plane) ∧ (v : Plane) = (-s : Plane)) := by
  rw [moving_fixed_iff]
  exact RelativeFingerPair.sheet_eq_fixed_square_iff hs0 (by linarith) z v

/-- A single compactly source-supported actual homotopy, rather than
pointwise existence of paths between the two positions. -/
def timeAt (u : unitInterval) : Time :=
  ⟨(2 * (u : ℝ) - 1) * (1 / 128 : ℝ) ^ 2, by
    constructor <;> nlinarith [u.2.1, u.2.2]⟩

def before (sign : Fin n → Bool) : C(Source, FiniteKinkPlumbing.Space sign) :=
  ⟨moving sign (timeAt 0), (continuous_moving_joint sign).comp
    (continuous_const.prodMk continuous_id)⟩

def after (sign : Fin n → Bool) : C(Source, FiniteKinkPlumbing.Space sign) :=
  ⟨moving sign (timeAt 1), (continuous_moving_joint sign).comp
    (continuous_const.prodMk continuous_id)⟩

def pairHomotopy (sign : Fin n → Bool) : (before sign).Homotopy (after sign) where
  toFun p := moving sign (timeAt p.1) p.2
  continuous_toFun := (continuous_moving_joint sign).comp
    (((((continuous_const.mul continuous_subtype_val).sub continuous_const).mul
      continuous_const).subtype_mk _).comp continuous_fst |>.prodMk continuous_snd)
  map_zero_left _ := rfl
  map_one_left _ := rfl

theorem pairHomotopy_fixed_off_support (sign : Fin n → Bool) (u : unitInterval)
    (z : Source) (hz : 1 / 32 ≤ ‖(z : Plane)‖) : pairHomotopy sign (u, z) = before sign z :=
  (moving_eq_zero_off_support sign _ z hz).trans
    (moving_eq_zero_off_support sign _ z hz).symm

theorem before_disjoint (sign : Fin n → Bool) :
    Disjoint (range (before sign)) (range (fixed sign)) :=
  disjoint_before sign (timeAt 0) (by norm_num [timeAt])

theorem after_complete_source_pairs (sign : Fin n → Bool) (z v : Source) :
    after sign z = fixed sign v ↔
      ((z : Plane) = (1 / 128 : Plane) ∧ (v : Plane) = (1 / 128 : Plane)) ∨
      ((z : Plane) = (-1 / 128 : Plane) ∧ (v : Plane) = (-1 / 128 : Plane)) := by
  have ht : timeAt 1 = (⟨(1 / 128 : ℝ) ^ 2, by norm_num⟩ : Time) := by
    apply Subtype.ext
    norm_num [timeAt]
  change moving sign (timeAt 1) z = fixed sign v ↔ _
  rw [ht]
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_neg, neg_div] using
    moving_fixed_positive_iff sign (s := 1 / 128) (by norm_num) (by norm_num) z v

/-- The common ambient chart retains the entire open complex normal disk. -/
abbrev NormalSource := ball (0 : Plane) GlobalSelfPlumbing.normalRadius

def ambientCoordinates (p : Source × NormalSource) : FiniteNormalGerms.outsideSource n :=
  ⟨((p.1 : Plane), (p.2 : Plane)), small_mem_freeBase p.1,
    mem_ball_zero_iff.mp p.2.2⟩

def ambient (sign : Fin n → Bool) (p : Source × NormalSource) :
    FiniteKinkPlumbing.Space sign := FiniteNormalGerms.outsideChart sign (ambientCoordinates p)

theorem isOpenEmbedding_ambient (sign : Fin n → Bool) : IsOpenEmbedding (ambient sign) := by
  apply (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).comp
  apply IsOpenEmbedding.of_comp _
    (FiniteNormalGerms.isOpen_outsideSource n).isOpenEmbedding_subtypeVal
  exact isOpen_ball.isOpenEmbedding_subtypeVal.prodMap isOpen_ball.isOpenEmbedding_subtypeVal

/-- This computes every point of the actual fixed-sheet complement in the chart. -/
theorem mem_fixed_range_iff (sign : Fin n → Bool) (p : Source × NormalSource) :
    ambient sign p ∈ range (fixed sign) ↔ (p.2 : Plane) = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    have he := (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective hz
    exact (congrArg (fun q : FiniteNormalGerms.outsideSource n => q.val.2) he).symm
  · intro h
    refine ⟨p.1, ?_⟩
    apply congrArg (FiniteNormalGerms.outsideChart sign)
    apply Subtype.ext
    exact Prod.ext rfl h.symm

/-- This computes every point of the actual moving-sheet complement in the chart. -/
theorem mem_moving_range_iff (sign : Fin n → Bool) (t : Time) (p : Source × NormalSource) :
    ambient sign p ∈ range (moving sign t) ↔
      (p.2 : Plane) = RelativeFingerPair.normal t p.1 := by
  constructor
  · rintro ⟨z, hz⟩
    have he := (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective hz
    have hbase : z = p.1 := Subtype.ext (congrArg
      (fun q : FiniteNormalGerms.outsideSource n => q.val.1) he)
    subst z
    exact (congrArg (fun q : FiniteNormalGerms.outsideSource n => q.val.2) he).symm
  · intro h
    refine ⟨p.1, ?_⟩
    apply congrArg (FiniteNormalGerms.outsideChart sign)
    apply Subtype.ext
    exact Prod.ext rfl h.symm

/-- Complete local complement preimage.  This asserts no pi-one comparison
between different parameters or with the whole ambient manifold complement. -/
theorem complement_preimage (sign : Fin n → Bool) (t : Time) :
    ambient sign ⁻¹' (range (fixed sign) ∪ range (moving sign t))ᶜ =
      {p : Source × NormalSource | (p.2 : Plane) ≠ 0 ∧
        (p.2 : Plane) ≠ RelativeFingerPair.normal t p.1} := by
  ext p
  simp only [mem_preimage, mem_compl_iff, mem_union, mem_fixed_range_iff,
    mem_moving_range_iff, not_or, mem_ofPred_eq]

/-- A full moving normal neighborhood in the actual four-dimensional quotient. -/
def neighborhoodDomain (n : ℕ) (t : ℝ) : Set Ambient :=
  RelativeFingerPair.neighborhood t ⁻¹' FiniteNormalGerms.outsideSource n

def actualNeighborhood (sign : Fin n → Bool) (t : ℝ)
    (p : neighborhoodDomain n t) : FiniteKinkPlumbing.Space sign :=
  FiniteNormalGerms.outsideChart sign ⟨RelativeFingerPair.neighborhood t p, p.2⟩

theorem isOpen_neighborhoodDomain (n : ℕ) (t : ℝ) : IsOpen (neighborhoodDomain n t) :=
  (FiniteNormalGerms.isOpen_outsideSource n).preimage
    (RelativeFingerPair.neighborhood t).continuous

theorem isOpenEmbedding_actualNeighborhood (sign : Fin n → Bool) (t : ℝ) :
    IsOpenEmbedding (actualNeighborhood sign t) := by
  apply (FiniteNormalGerms.isOpenEmbedding_outsideChart sign).comp
  exact (RelativeFingerPair.neighborhood t).isOpenEmbedding.restrict
    (fun _ hp => hp) (isOpen_neighborhoodDomain n t)

/-- The explicit inverse retains the complete complex normal fiber. -/
theorem actualNeighborhood_eq_chart_iff (sign : Fin n → Bool) (t : ℝ)
    (p : neighborhoodDomain n t) (q : FiniteNormalGerms.outsideSource n) :
    actualNeighborhood sign t p = FiniteNormalGerms.outsideChart sign q ↔
      (p : Ambient) = (RelativeFingerPair.neighborhood t).symm q := by
  change FiniteNormalGerms.outsideChart sign ⟨RelativeFingerPair.neighborhood t p, p.2⟩ =
    FiniteNormalGerms.outsideChart sign q ↔ _
  rw [(FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective.eq_iff]
  change (⟨RelativeFingerPair.neighborhood t p, p.2⟩ : FiniteNormalGerms.outsideSource n) = q ↔ _
  rw [Subtype.ext_iff]
  exact (RelativeFingerPair.neighborhood t).toEquiv.eq_symm_apply.symm

end Poincare4D.CoreReembedding.ActualFingerPair
