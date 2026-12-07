import Poincare4DModern.Core.OAI_P1C_CornerModelDomain4D
import OAI.DifferentialTopology.Handles.CornerCoordinates

/-! A concrete, nonempty incoming collar for the corner-domain criterion.
The open positive quadrant of the real coordinate plane has one round
disk of radius one removed, with centre (2, 2).
-/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open scoped ContDiff
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

private def p1cCornerSwap : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
  (show complexTwoSpace ≃ₗ[ℝ] complexTwoSpace from {
    toFun := fun z => (⟨z.1.re, z.2.re⟩, ⟨z.1.im, z.2.im⟩)
    invFun := fun z => (⟨z.1.re, z.2.re⟩, ⟨z.1.im, z.2.im⟩)
    left_inv := by intro z; ext <;> rfl
    right_inv := by intro z; ext <;> rfl
    map_add' := by intro x y; ext <;> rfl
    map_smul' := by intro r z; apply Prod.ext <;> apply Complex.ext <;> simp
  }).toContinuousLinearEquiv

/-- Global affine chart straightening the real plane. -/
def p1cCornerAffine : ambientSelfMap :=
  fun z => (2, 2) + p1cCornerSwap z

private def p1cCornerAffineInv : ambientSelfMap :=
  fun z => p1cCornerSwap.symm (z - (2, 2))

private lemma p1cCornerAffine_leftInverse : LeftInverse p1cCornerAffineInv p1cCornerAffine := by
  intro z
  simp [p1cCornerAffineInv, p1cCornerAffine]

private lemma p1cCornerAffine_rightInverse : RightInverse p1cCornerAffineInv p1cCornerAffine := by
  intro z
  simp [p1cCornerAffineInv, p1cCornerAffine]

private lemma p1cCornerAffine_continuous : Continuous p1cCornerAffine :=
  continuous_const.add p1cCornerSwap.continuous

private lemma p1cCornerAffineInv_continuous : Continuous p1cCornerAffineInv :=
  p1cCornerSwap.symm.continuous.comp (continuous_id.sub continuous_const)

private lemma p1cCornerAffine_differential (z : complexTwoSpace) :
    differential p1cCornerAffine z = p1cCornerSwap.toContinuousLinearMap := by
  rw [differential_eq_fderiv]
  exact (p1cCornerSwap.toContinuousLinearMap.hasFDerivAt.const_add (2, 2)).fderiv

theorem p1cCornerAffine_diffeo : IsDiffeomorphism p1cCornerAffine := by
  refine ⟨fun z => LocalDiffeoAt.of_iso ?_ ?_,
    p1cCornerAffine_leftInverse.injective, p1cCornerAffine_rightInverse.surjective⟩
  · exact (SmoothAt.const z (2, 2)).add
      (SmoothAt.lin p1cCornerSwap.toContinuousLinearMap z)
  · rw [p1cCornerAffine_differential]
    exact make_iso p1cCornerSwap.bijective

theorem p1cCornerAffine_nullFrame : HasNullFrameLoop p1cCornerAffine := by
  rw [HasNullFrameLoop, show differential p1cCornerAffine ∘ circleInPlane =
    fun _ : unitCircle => p1cCornerSwap.toContinuousLinearMap from
      funext fun z => p1cCornerAffine_differential _]
  exact NullhomotopicIn.take (mem_isomorphismLocus.mpr (make_iso p1cCornerSwap.bijective))

private lemma p1cCornerAffine_re1 (z : complexTwoSpace) :
    (p1cCornerAffine z).1.re = 2 + z.1.re := rfl
private lemma p1cCornerAffine_re2 (z : complexTwoSpace) :
    (p1cCornerAffine z).2.re = 2 + z.1.im := rfl
private lemma p1cCornerAffine_im1 (z : complexTwoSpace) :
    (p1cCornerAffine z).1.im = z.2.re := by
  change 0 + z.2.re = z.2.re
  simp
private lemma p1cCornerAffine_im2 (z : complexTwoSpace) :
    (p1cCornerAffine z).2.im = z.2.im := by
  change 0 + z.2.im = z.2.im
  simp

private lemma p1cCornerRegion_of_positive {z : complexTwoSpace}
    (h₁ : 0 < z.1.re) (h₂ : 0 < z.2.re) : z ∈ p1cCornerRegion := by
  intro h
  rcases h with h | h
  · have := congrArg Complex.re h.1
    simp at this
    linarith
  · have := congrArg Complex.re h.1
    simp at this
    linarith

private lemma p1cCornerRegion_positive_of_nonneg {z : complexTwoSpace}
    (h : z ∈ p1cCornerRegion) (hi₁ : z.1.im = 0) (hi₂ : z.2.im = 0)
    (hr₁ : 0 ≤ z.1.re) (hr₂ : 0 ≤ z.2.re) :
    0 < z.1.re ∧ 0 < z.2.re := by
  constructor
  · apply lt_of_le_of_ne hr₁
    intro e
    have h0 : z.1 = 0 := Complex.ext e.symm hi₁
    exact h (Or.inr ⟨h0, hi₂, hr₂⟩)
  · apply lt_of_le_of_ne hr₂
    intro e
    have h0 : z.2 = 0 := Complex.ext e.symm hi₂
    exact h (Or.inl ⟨h0, hi₁, hr₁⟩)

private def p1cCornerClosedSheet : Set complexTwoSpace :=
  {z | z.1.im = 0} ∩ {z | z.2.im = 0} ∩
    {z | 0 ≤ z.1.re} ∩ {z | 0 ≤ z.2.re} ∩
      {z | 1 ≤ ‖(p1cCornerAffineInv z).1‖}

private lemma p1cCornerClosedSheet_closed : IsClosed p1cCornerClosedSheet := by
  exact (((isClosed_eq (Complex.continuous_im.comp continuous_fst) continuous_const).inter
      (isClosed_eq (Complex.continuous_im.comp continuous_snd) continuous_const)).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp continuous_fst))).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)) |>.inter
        (isClosed_le continuous_const (continuous_fst.comp p1cCornerAffineInv_continuous).norm)

def p1cCornerCollarSupport : Set complexTwoSpace :=
  p1cCornerRegion ∩ p1cCornerClosedSheet

private lemma p1cCornerCollarSupport_affine_iff (z : complexTwoSpace) :
    p1cCornerAffine z ∈ p1cCornerCollarSupport ↔
      z.2 = 0 ∧ -2 < z.1.re ∧ -2 < z.1.im ∧ 1 ≤ ‖z.1‖ := by
  change (p1cCornerAffine z ∈ p1cCornerRegion ∧
    ((((p1cCornerAffine z).1.im = 0 ∧ (p1cCornerAffine z).2.im = 0) ∧
       0 ≤ (p1cCornerAffine z).1.re) ∧ 0 ≤ (p1cCornerAffine z).2.re) ∧
       1 ≤ ‖(p1cCornerAffineInv (p1cCornerAffine z)).1‖) ↔ _
  rw [p1cCornerAffine_leftInverse z]
  constructor
  · rintro ⟨hV, ⟨⟨⟨⟨hi₁, hi₂⟩, hr₁⟩, hr₂⟩, hn⟩⟩
    obtain ⟨u, v⟩ := p1cCornerRegion_positive_of_nonneg hV hi₁ hi₂ hr₁ hr₂
    rw [p1cCornerAffine_re1] at u
    rw [p1cCornerAffine_re2] at v
    rw [p1cCornerAffine_im1] at hi₁
    rw [p1cCornerAffine_im2] at hi₂
    exact ⟨Complex.ext hi₁ hi₂, by linarith, by linarith, hn⟩
  · rintro ⟨hzero, hx, hy, hn⟩
    have hr₁ : 0 < (p1cCornerAffine z).1.re := by rw [p1cCornerAffine_re1]; linarith
    have hr₂ : 0 < (p1cCornerAffine z).2.re := by rw [p1cCornerAffine_re2]; linarith
    refine ⟨p1cCornerRegion_of_positive hr₁ hr₂, ⟨⟨⟨?_, ?_⟩, hr₁.le⟩, hr₂.le⟩, hn⟩
    · simp [p1cCornerAffine_im1, hzero]
    · simp [p1cCornerAffine_im2, hzero]

private def p1cCornerFramedCircle : FramedCircle :=
  ⟨p1cCornerAffine, p1cCornerAffine_diffeo.diffeoOn _, p1cCornerAffine_nullFrame⟩

private lemma p1cCornerFramedCircle_mem_affine (z : complexTwoSpace) :
    p1cCornerAffine z ∈ p1cCornerFramedCircle.support ↔
    ‖z.1‖ = 1 ∧ z.2 = 0 := by
  change p1cCornerAffine z ∈ p1cCornerAffine '' attachingCircle ↔ _
  rw [p1cCornerAffine_leftInverse.injective.mem_set_image]
  exact attachingCircle_iff

private lemma p1cCorner_re_im_room {u : ℂ} (h : ‖u‖ < 2) :
    -2 < u.re ∧ -2 < u.im := by
  have hre := (abs_le.mp (Complex.abs_re_le_norm u)).1
  have him := (abs_le.mp (Complex.abs_im_le_norm u)).1
  exact ⟨by linarith, by linarith⟩

private def p1cCornerOutsideDisk : Set ℂ :=
  {u | -2 < u.re ∧ -2 < u.im ∧ 1 < ‖u‖}

/-- Radial segments to the circle of radius 3/2 remain in the punctured quadrant. -/
private lemma p1cCornerOutsideDisk_isPreconnected :
    IsPreconnected p1cCornerOutsideDisk := by
  let S : Set ℂ := (fun u : unitCircle => (3/2 : ℝ) • u.val) '' (univ : Set unitCircle)
  have hS : IsPreconnected S :=
    isPreconnected_univ.image _ (show ContinuousOn (fun u : unitCircle => (3/2 : ℝ) • u.val) univ by fun_prop)
  have hSsub : S ⊆ p1cCornerOutsideDisk := by
    rintro _ ⟨u, -, rfl⟩
    have hn : ‖(3/2 : ℝ) • u.val‖ = (3/2 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), unitSphere.unit]
      ring
    obtain ⟨hx, hy⟩ := p1cCorner_re_im_room (show ‖(3/2 : ℝ) • u.val‖ < 2 by rw [hn]; norm_num)
    exact ⟨hx, hy, by rw [hn]; norm_num⟩
  let A (u : p1cCornerOutsideDisk) :=
    S ∪ (fun r : ℝ => r • (radialDirection u.val : unitCircle).val) '' Set.uIcc (3/2 : ℝ) ‖u.val‖
  have hA (u : p1cCornerOutsideDisk) : IsPreconnected (A u) := by
    refine IsPreconnected.union' ?_ hS ?_
    · exact ⟨(3/2 : ℝ) • (radialDirection u.val : unitCircle).val,
        ⟨⟨radialDirection u.val, trivial, rfl⟩, ⟨3/2, left_mem_uIcc, rfl⟩⟩⟩
    · exact isPreconnected_uIcc.image _ (show ContinuousOn (fun r : ℝ => r • (radialDirection u.val : unitCircle).val) _ by fun_prop)
  have hA_sub (u : p1cCornerOutsideDisk) : A u ⊆ p1cCornerOutsideDisk := by
    intro v hv
    rcases hv with hv | ⟨r, hr, rfl⟩
    · exact hSsub hv
    have hu := u.property
    have hn : 1 < ‖u.val‖ := hu.2.2
    have hr1 : 1 < r := lt_of_lt_of_le (lt_min (by norm_num) hn) hr.1
    have hnorm : ‖r • (radialDirection u.val : unitCircle).val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one]
    refine ⟨?_, ?_, by rw [hnorm]; exact hr1⟩
    · by_cases hn' : r < 2
      · exact (p1cCorner_re_im_room (show ‖r • (radialDirection u.val : unitCircle).val‖ < 2 by rw [hnorm]; exact hn')).1
      · have hru : r ≤ ‖u.val‖ := by
          rcases le_max_iff.mp hr.2 with h | h
          · linarith
          · exact h
        have hscale : r • (radialDirection u.val : unitCircle).val =
            (r / ‖u.val‖) • u.val := by
          calc
            _ = (r / ‖u.val‖ * ‖u.val‖) • (radialDirection u.val : unitCircle).val := by
              congr 1
              field_simp
            _ = _ := by rw [← smul_smul, scale_radialDirection]
        change -2 < (r • (radialDirection u.val : unitCircle).val).re
        rw [hscale, Complex.smul_re, smul_eq_mul]
        have hq0 : 0 ≤ r / ‖u.val‖ := div_nonneg (by linarith) (norm_nonneg _)
        have hq1 : r / ‖u.val‖ ≤ 1 := (div_le_one (by linarith)).mpr hru
        by_cases hsign : 0 ≤ u.val.re
        · nlinarith [mul_nonneg hq0 hsign]
        · have hmul := mul_le_mul_of_nonpos_right hq1 (le_of_not_ge hsign)
          linarith [hu.1]
    · by_cases hn' : r < 2
      · exact (p1cCorner_re_im_room (show ‖r • (radialDirection u.val : unitCircle).val‖ < 2 by rw [hnorm]; exact hn')).2
      · have hru : r ≤ ‖u.val‖ := by
          rcases le_max_iff.mp hr.2 with h | h
          · linarith
          · exact h
        have hscale : r • (radialDirection u.val : unitCircle).val =
            (r / ‖u.val‖) • u.val := by
          calc
            _ = (r / ‖u.val‖ * ‖u.val‖) • (radialDirection u.val : unitCircle).val := by
              congr 1
              field_simp
            _ = _ := by rw [← smul_smul, scale_radialDirection]
        change -2 < (r • (radialDirection u.val : unitCircle).val).im
        rw [hscale, Complex.smul_im, smul_eq_mul]
        have hq0 : 0 ≤ r / ‖u.val‖ := div_nonneg (by linarith) (norm_nonneg _)
        have hq1 : r / ‖u.val‖ ≤ 1 := (div_le_one (by linarith)).mpr hru
        by_cases hsign : 0 ≤ u.val.im
        · nlinarith [mul_nonneg hq0 hsign]
        · have hmul := mul_le_mul_of_nonpos_right hq1 (le_of_not_ge hsign)
          linarith [hu.2.1]
  have heq : (⋃ u, A u) = p1cCornerOutsideDisk := by
    apply Subset.antisymm (iUnion_subset hA_sub)
    intro u hu
    refine mem_iUnion.mpr ⟨⟨u, hu⟩, Or.inr ⟨‖u‖, right_mem_uIcc, ?_⟩⟩
    exact scale_radialDirection u
  rw [← heq]
  exact isPreconnected_iUnion ⟨(3/2 : ℝ) • (1 : unitCircle).val,
    mem_iInter.mpr fun _ => Or.inl ⟨1, trivial, rfl⟩⟩ hA

/-- The corner collar itself. -/
def p1cCornerCollar : Collar p1cCornerRegion where
  boundary := p1cCornerFramedCircle
  support := p1cCornerCollarSupport
  containsBoundary := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hn, hz0⟩ := attachingCircle_iff.mp hz
    obtain ⟨hr, hi⟩ := p1cCorner_re_im_room (show ‖z.1‖ < 2 by rw [hn]; norm_num)
    exact (p1cCornerCollarSupport_affine_iff z).mpr ⟨hz0, hr, hi, hn.ge⟩
  subset := inter_subset_left
  openComplement := by
    rw [p1cCornerCollarSupport]
    have heq : p1cCornerRegion \ (p1cCornerRegion ∩ p1cCornerClosedSheet) =
        p1cCornerRegion \ p1cCornerClosedSheet := by ext x; simp
    rw [heq]
    exact p1cCornerRegion_isOpen.sdiff p1cCornerClosedSheet_closed
  boundaryModel := by
    intro z hz
    have hn : ‖z.1‖ = 1 := (attachingCircle_iff.mp hz).1
    have hu : ∀ᶠ y : complexTwoSpace in 𝓝 z, ‖y.1‖ < 2 :=
      (continuousAt_fst.norm.eventually (eventually_lt_nhds (show ‖z.1‖ < 2 by rw [hn]; norm_num)))
    filter_upwards [hu] with y hy
    obtain ⟨hr, hi⟩ := p1cCorner_re_im_room hy
    change p1cCornerAffine y ∈ p1cCornerCollarSupport ↔
      1 ≤ ‖y.1‖ ∧ y.2 = 0
    rw [p1cCornerCollarSupport_affine_iff]
    tauto
  regularInterior := by
    intro x hx
    let z := p1cCornerAffineInv x
    have hz : p1cCornerAffine z = x := p1cCornerAffine_rightInverse x
    obtain ⟨h0, hr, hi, hn⟩ := (p1cCornerCollarSupport_affine_iff z).mp (hz.symm ▸ hx.1)
    have hn' : 1 < ‖z.1‖ := lt_of_le_of_ne hn (fun e => hx.2
      (hz ▸ (p1cCornerFramedCircle_mem_affine z).mpr ⟨e.symm, h0⟩))
    refine ⟨p1cCornerAffine, z, hz, p1cCornerAffine_diffeo.localDiffeoAt _, h0, ?_⟩
    filter_upwards [(continuousAt_fst.comp continuousAt_id).norm.eventually (eventually_gt_nhds hn'),
      (Complex.continuous_re.comp continuous_fst).continuousAt.eventually (eventually_gt_nhds hr),
      (Complex.continuous_im.comp continuous_fst).continuousAt.eventually (eventually_gt_nhds hi)]
      with y hnorm hre him
    rw [p1cCornerCollarSupport_affine_iff]
    exact ⟨And.left, fun h => ⟨h, hre, him, hnorm.le⟩⟩
  connected := by
    have heq : p1cCornerCollarSupport \ p1cCornerFramedCircle.support =
        (fun u : ℂ => p1cCornerAffine (u, 0)) '' p1cCornerOutsideDisk := by
      ext x
      constructor
      · intro hx
        let z := p1cCornerAffineInv x
        have hz : p1cCornerAffine z = x := p1cCornerAffine_rightInverse x
        obtain ⟨h0, hr, hi, hn⟩ := (p1cCornerCollarSupport_affine_iff z).mp (hz.symm ▸ hx.1)
        have hn' : 1 < ‖z.1‖ := lt_of_le_of_ne hn (fun e => hx.2
          (hz ▸ (p1cCornerFramedCircle_mem_affine z).mpr ⟨e.symm, h0⟩))
        exact ⟨z.1, ⟨hr, hi, hn'⟩, by rw [← h0]; exact hz⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(p1cCornerCollarSupport_affine_iff _).mpr ⟨rfl, hu.1, hu.2.1, hu.2.2.le⟩,
          fun h => hu.2.2.ne' (p1cCornerFramedCircle_mem_affine _ |>.mp h).1⟩
    rw [heq]
    exact p1cCornerOutsideDisk_isPreconnected.image _
      (p1cCornerAffine_continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

def p1cCornerCollarFamily : Unit → Collar p1cCornerRegion := fun _ => p1cCornerCollar

private lemma p1cCornerRegion_zero_not_mem : (0 : complexTwoSpace) ∉ p1cCornerRegion := by
  intro h
  exact h (Or.inl (by simp))

private lemma p1cCorner_radialDirection_one {z : ℂ} (hn : 0 < ‖z‖) :
    radialDirection z = 1 ↔ z.im = 0 ∧ 0 < z.re := by
  constructor
  · intro h
    have he := scale_radialDirection z
    rw [h] at he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp at hr hi
    exact ⟨hi.symm, by linarith⟩
  · rintro ⟨hi, hr⟩
    have he : z = z.re • (1 : ℂ) := Complex.ext (by simp) (by simp [hi])
    nth_rw 1 [he]
    rw [radialDirection_smul hr]
    exact radialDirection_at (1 : unitCircle)

/-- At the missing corner, every sufficiently small punctured bidisk is
in the region and the collar is exactly its positive real quadrant. -/
theorem p1cCornerCollar_condition :
    CornerTorusCondition p1cCornerCollarFamily (fun _ => id) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))] with r hr
    intro i
    refine ⟨DiffeoOn.id _, ?_⟩
    intro x hx
    have hx1 : x.1 ≠ 0 := norm_pos_iff.mp hx.1.1
    have hx2 : x.2 ≠ 0 := norm_pos_iff.mp hx.2.1
    have hV : x ∈ p1cCornerRegion := by
      intro h; rcases h with h | h
      · exact hx2 h.1
      · exact hx1 h.1
    have hiff : PositiveRays x ↔
        x.1.im = 0 ∧ x.2.im = 0 ∧ 0 < x.1.re ∧ 0 < x.2.re := by
      rw [PositiveRays, p1cCorner_radialDirection_one hx.1.1,
        p1cCorner_radialDirection_one hx.2.1]
      tauto
    let z := p1cCornerAffineInv x
    have hzx : p1cCornerAffine z = x := p1cCornerAffine_rightInverse x
    have hlarge : 1 < ‖z.1‖ := by
      have hxlt : x.1.re < 1/2 := (abs_le.mp (Complex.abs_re_le_norm _)).2.trans_lt (hx.1.2.trans hr)
      have he : x.1.re = 2 + z.1.re := hzx ▸ p1cCornerAffine_re1 z
      have hl := (abs_le.mp (Complex.abs_re_le_norm z.1)).1
      linarith
    have hs : x ∈ p1cCornerCollar.support ↔ PositiveRays x := by
      change x ∈ p1cCornerCollarSupport ↔ PositiveRays x
      rw [hiff, ← hzx, p1cCornerCollarSupport_affine_iff]
      rw [p1cCornerAffine_re1, p1cCornerAffine_re2,
        p1cCornerAffine_im1, p1cCornerAffine_im2]
      constructor
      · rintro ⟨h0, hr', hi', _⟩
        refine ⟨by simp [h0], by simp [h0], by linarith, by linarith⟩
      · rintro ⟨h1, h2, hr', hi'⟩
        exact ⟨Complex.ext h1 h2, by linarith, by linarith, hlarge.le⟩
    refine ⟨hV, ?_, ?_⟩
    · simpa [collarUnion, p1cCornerCollarFamily] using hs
    · intro hp
      change x ∈ p1cCornerCollarSupport \ p1cCornerFramedCircle.support
      refine ⟨hs.mpr hp, ?_⟩
      intro h
      exact hlarge.ne' ((p1cCornerFramedCircle_mem_affine z).mp (hzx.symm ▸ h)).1
  · exact Eventually.of_forall fun _ i j hij => (hij (Subsingleton.elim _ _)).elim
  · intro K hK hk
    have hz : (0 : complexTwoSpace) ∉ K := fun h => p1cCornerRegion_zero_not_mem (hK h)
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.mp (hk.isClosed.isOpen_compl.mem_nhds hz)
    filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hε)] with r hr
    intro i
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxK
    have hn : ‖x‖ < ε := by rw [Prod.norm_def]; exact (max_lt hx.1.2 hx.2.2).trans hr
    exact (hεK (mem_ball_zero_iff.mpr hn)) hxK

theorem p1cCornerCollar_ambientTowerDomain :
    AmbientTowerDomain p1cCornerCollarFamily :=
  p1cCornerCollar_condition.ambientTowerDomain_of_disjoint_collars
    p1cCornerRegion_isOpen p1cCornerRegion_inessential
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)

theorem p1cCornerAffine_diskInterior :
    diskMap p1cCornerAffine '' ball (0:ℂ) 1 ⊆
      p1cCornerRegion \ p1cCornerCollar.support := by
  rintro _ ⟨u, hu, rfl⟩
  have hn : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  obtain ⟨hr, hi⟩ := p1cCorner_re_im_room (hn.trans (by norm_num))
  change p1cCornerAffine (u, 0) ∈ p1cCornerRegion \ p1cCornerCollarSupport
  refine ⟨p1cCornerRegion_of_positive ?_ ?_, ?_⟩
  · rw [p1cCornerAffine_re1]; linarith
  · rw [p1cCornerAffine_re2]; linarith
  · intro h
    exact hn.not_ge ((p1cCornerCollarSupport_affine_iff _).mp h).2.2.2

theorem p1cCornerCollar_nonvacuous :
    p1cCornerCollar.interiorSupport.Nonempty := by
  let x : complexTwoSpace := (1, 1)
  -- The explicit point corresponds to the base coordinate -1 - i,
  -- whose norm is sqrt 2 > 1.
  let z : complexTwoSpace := (⟨-1,-1⟩,0)
  have he : p1cCornerAffine z = x := by
    apply Prod.ext <;> apply Complex.ext <;> norm_num [p1cCornerAffine_re1, p1cCornerAffine_re2,
      p1cCornerAffine_im1, p1cCornerAffine_im2, z, x]
  have hn : 1 < ‖z.1‖ := by
    have he' : ‖z.1‖ ^ 2 = 2 := by rw [Complex.sq_norm]; norm_num [z, Complex.normSq]
    nlinarith [norm_nonneg z.1]
  refine ⟨x, ?_, ?_⟩
  · rw [← he]
    exact (p1cCornerCollarSupport_affine_iff z).mpr ⟨rfl, by norm_num [z], by norm_num [z], hn.le⟩
  · rw [← he]
    intro h'
    exact hn.ne' ((p1cCornerFramedCircle_mem_affine z).mp h').1

#print axioms p1cCornerAffine_diffeo
#print axioms p1cCornerCollar_condition
#print axioms p1cCornerCollar_ambientTowerDomain
#print axioms p1cCornerAffine_diskInterior
#print axioms p1cCornerCollar_nonvacuous

end Poincare4DModern.Core
