import Poincare4DModern.Core.BKKPR13_2ModelPuncturedTorusHomeo4D
import Poincare4DModern.Core.BKKPR18_28KirbyStageHomeo4D

/-!
# Square-to-disc collar for the punctured-torus realization

The collar rounds a square transverse section to a unit disc while fixing the
outer square and the opposite end of the collar.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric
open Poincare4DModern.Decomposition
open scoped Manifold ContDiff unitInterval

namespace PuncturedTorusCollar

/-- The max norm in the two transverse coordinates. -/
def squareRadius (x : Euc 2) : ℝ := max |x 0| |x 1|

private theorem continuous_squareRadius : Continuous squareRadius := by
  unfold squareRadius
  exact ((PiLp.continuous_apply 2 _ 0).abs).max ((PiLp.continuous_apply 2 _ 1).abs)

private theorem squareRadius_nonneg (x : Euc 2) : 0 ≤ squareRadius x :=
  (abs_nonneg _).trans (le_max_left _ _)

private theorem squareRadius_le_norm (x : Euc 2) : squareRadius x ≤ ‖x‖ :=
  max_le (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0)
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1)

private theorem squareRadius_zero : squareRadius (0 : Euc 2) = 0 := by
  simp [squareRadius]

private theorem squareRadius_eq_zero {x : Euc 2} (h : squareRadius x = 0) : x = 0 := by
  have h₀ : |x 0| ≤ 0 := (le_max_left |x 0| |x 1|).trans_eq h
  have h₁ : |x 1| ≤ 0 := (le_max_right |x 0| |x 1|).trans_eq h
  ext i
  fin_cases i
  · exact abs_eq_zero.mp (le_antisymm h₀ (abs_nonneg _))
  · exact abs_eq_zero.mp (le_antisymm h₁ (abs_nonneg _))

private theorem squareRadius_smul (r : ℝ) (x : Euc 2) (hr : 0 ≤ r) :
    squareRadius (r • x) = r * squareRadius x := by
  simp only [squareRadius, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  rw [mul_max_of_nonneg _ _ hr]

/-- The outer square of the collar chart is `[-2, 2]²`. -/
def OuterSquare : Set (Euc 2) := {x | squareRadius x ≤ 2}

private instance : CompactSpace OuterSquare := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Euc 2) 3).of_isClosed_subset
    (isClosed_le continuous_squareRadius continuous_const)
  intro x hx
  have h₀ : |x 0| ≤ 2 := (le_max_left |x 0| |x 1|).trans hx
  have h₁ : |x 1| ≤ 2 := (le_max_right |x 0| |x 1|).trans hx
  rw [mem_closedBall_zero_iff]
  have hs₀ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  have hs₁ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at hs₀ hs₁
  nlinarith only [norm_sq_euc2 x, norm_nonneg x, hs₀, hs₁]

private def radialRound (x : Euc 2) : Euc 2 :=
  (squareRadius x / ‖x‖) • x

private theorem norm_radialRound (x : Euc 2) : ‖radialRound x‖ = squareRadius x := by
  by_cases h : x = 0
  · subst x
    simp [radialRound, squareRadius_zero]
  · rw [radialRound, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (squareRadius_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private theorem continuous_radialRound : Continuous radialRound := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [show radialRound (0 : Euc 2) = 0 by simp [radialRound], dist_zero_right, norm_radialRound]
    exact (squareRadius_le_norm y).trans_lt (by rwa [dist_zero_right] at hy)
  · have h : ContinuousAt (fun y : Euc 2 => squareRadius y / ‖y‖) x :=
      continuous_squareRadius.continuousAt.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hx)
    exact h.smul continuousAt_id

private def collarWeight (r : ℝ) : ℝ := max 0 (min 1 (2 - r))

private theorem collarWeight_nonneg (r : ℝ) : 0 ≤ collarWeight r := le_max_left _ _

private theorem collarWeight_le_one (r : ℝ) : collarWeight r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem collarWeight_antitone : Antitone collarWeight := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left h 2))

private theorem collarWeight_of_le_one {r : ℝ} (h : r ≤ 1) : collarWeight r = 1 := by
  simp [collarWeight, min_eq_left (show 1 ≤ 2 - r by linarith)]

private theorem collarWeight_two : collarWeight 2 = 0 := by norm_num [collarWeight]

private def warp (s : I) (x : Euc 2) : Euc 2 :=
  let w := (s : ℝ) * collarWeight (squareRadius x)
  (1 - w) • x + w • radialRound x

private theorem continuous_warp : Continuous fun p : I × Euc 2 => warp p.1 p.2 := by
  have hweight : Continuous fun p : I × Euc 2 => (p.1 : ℝ) * collarWeight (squareRadius p.2) :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_squareRadius.comp continuous_snd))))
  exact (continuous_const.sub hweight |>.smul continuous_snd).add
    (hweight.smul (continuous_radialRound.comp continuous_snd))

private def profile (a r : ℝ) : ℝ :=
  r * (1 - a * collarWeight r)

private theorem profile_strictMonoOn {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    StrictMonoOn (profile a) (Ici 0) := by
  intro r hr t ht hrt
  have hp : 0 < 1 - a * collarWeight r := by
    linarith [mul_le_of_le_one_right ha (collarWeight_le_one r)]
  exact (mul_lt_mul_of_pos_right hrt hp).trans_le
    (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (collarWeight_antitone hrt.le) ha) 1) ht)

private theorem profile_zero (a : ℝ) : profile a 0 = 0 := by simp [profile]

private theorem profile_two (a : ℝ) : profile a 2 = 2 := by
  simp [profile, collarWeight_two]

private theorem continuous_profile (a : ℝ) : Continuous (profile a) := by
  unfold profile collarWeight
  fun_prop

private def compression (s : I) (u : Euc 2) : ℝ :=
  (s : ℝ) * (1 - 1 / ‖u‖)

private theorem compression_bounds (s : I) {u : Euc 2} (hu : squareRadius u = 1) :
    0 ≤ compression s u ∧ compression s u < 1 := by
  have hn : 1 ≤ ‖u‖ := hu ▸ squareRadius_le_norm u
  have hpos : 0 < 1 / ‖u‖ := by positivity
  have hle : 1 / ‖u‖ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hn)
  have hnonneg : 0 ≤ 1 - 1 / ‖u‖ := sub_nonneg.mpr hle
  exact ⟨mul_nonneg s.2.1 hnonneg,
    (mul_le_of_le_one_left hnonneg s.2.2).trans_lt (by linarith)⟩

private theorem warp_on_ray (s : I) {u : Euc 2} (hu : squareRadius u = 1)
    {r : ℝ} (hr : 0 ≤ r) : warp s (r • u) = profile (compression s u) r • u := by
  have hsr : squareRadius (r • u) = r := by rw [squareRadius_smul r u hr, hu, mul_one]
  rw [warp, hsr]
  rcases hr.eq_or_lt with rfl | hr
  · simp [radialRound, profile_zero]
  have hnu : ‖u‖ ≠ 0 := by
    linarith [squareRadius_le_norm u]
  have hround : radialRound (r • u) = (1 / ‖u‖) • (r • u) := by
    rw [radialRound, hsr, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    congr 1
    field_simp [hr.ne']
  rw [hround, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  unfold profile compression
  ring

private theorem exists_on_square_ray {x : Euc 2} (hx : x ≠ 0) :
    ∃ u : Euc 2, squareRadius u = 1 ∧ x = squareRadius x • u := by
  have hp : 0 < squareRadius x :=
    lt_of_le_of_ne (squareRadius_nonneg _) (fun h => hx (squareRadius_eq_zero h.symm))
  refine ⟨(squareRadius x)⁻¹ • x, ?_, ?_⟩
  · rw [squareRadius_smul _ _ (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem warp_zero (s : I) : warp s 0 = 0 := by
  simp [warp, radialRound]

private theorem warp_mem_outerSquare (s : I) (x : OuterSquare) :
    warp s x.1 ∈ OuterSquare := by
  rcases x with ⟨x, hx⟩
  change squareRadius x ≤ 2 at hx
  by_cases h : x = 0
  · subst x
    simp [warp_zero, OuterSquare, squareRadius_zero]
  obtain ⟨u, hu, hxu⟩ := exists_on_square_ray h
  have h₀ := squareRadius_nonneg x
  have hb := compression_bounds s hu
  have hm := (profile_strictMonoOn hb.1 hb.2).monotoneOn
  have hp : 0 ≤ profile (compression s u) (squareRadius x) := by
    simpa only [profile_zero] using hm (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) h₀ h₀
  have h₂ : profile (compression s u) (squareRadius x) ≤ 2 := by
    simpa only [profile_two] using hm h₀ (show (2 : ℝ) ∈ Ici 0 by norm_num) hx
  change squareRadius (warp s x) ≤ 2
  conv_lhs => rw [hxu, warp_on_ray s hu h₀, squareRadius_smul _ _ hp, hu, mul_one]
  exact h₂

private def warpSquare (s : I) (x : OuterSquare) : OuterSquare :=
  ⟨warp s x.1, warp_mem_outerSquare s x⟩

private theorem warpSquare_bijective (s : I) : Function.Bijective (warpSquare s) := by
  have hinv (x : Euc 2) (hx : x ≠ 0) :
      ∃ u : Euc 2, squareRadius u = 1 ∧
        x = squareRadius x • u ∧
        warp s x = profile (compression s u) (squareRadius x) • u ∧
        0 < profile (compression s u) (squareRadius x) := by
    obtain ⟨u, hu, hxu⟩ := exists_on_square_ray hx
    have hr : 0 < squareRadius x :=
      lt_of_le_of_ne (squareRadius_nonneg _) (fun h => hx (squareRadius_eq_zero h.symm))
    have ha := compression_bounds s hu
    refine ⟨u, hu, hxu, (congrArg (warp s) hxu).trans (warp_on_ray s hu hr.le), ?_⟩
    simpa only [profile_zero] using profile_strictMonoOn ha.1 ha.2
      (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) hr.le hr
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    have hw : warp s x = warp s y := congrArg Subtype.val h
    by_cases h₁ : x = 0
    · by_contra hn
      obtain ⟨v, hv, _, hwy, hp⟩ := hinv y (by simpa [h₁] using Ne.symm hn)
      have hs := congrArg squareRadius hw
      rw [h₁, warp_zero, squareRadius_zero, hwy, squareRadius_smul _ _ hp.le, hv, mul_one] at hs
      exact hp.ne' hs.symm
    by_cases h₂ : y = 0
    · obtain ⟨u, hu, _, hwx, hp⟩ := hinv x h₁
      have hs := congrArg squareRadius hw
      rw [h₂, warp_zero, squareRadius_zero, hwx, squareRadius_smul _ _ hp.le, hu, mul_one] at hs
      exact (hp.ne' hs).elim
    obtain ⟨u, hu, hxu, hwx, hp⟩ := hinv x h₁
    obtain ⟨v, hv, hyv, hwy, hq⟩ := hinv y h₂
    rw [hwx, hwy] at hw
    have he := congrArg squareRadius hw
    rw [squareRadius_smul _ _ hp.le, squareRadius_smul _ _ hq.le, hu, hv, mul_one, mul_one] at he
    have huv : u = v := smul_right_injective (Euc 2) hp.ne' (by rwa [← he] at hw)
    subst v
    have ha := compression_bounds s hu
    have hr := (profile_strictMonoOn ha.1 ha.2).injOn (squareRadius_nonneg x)
      (squareRadius_nonneg y) he
    exact hxu.trans (hr ▸ hyv.symm)
  · rintro ⟨y, hy⟩
    apply Exists.imp _ (show ∃ x : OuterSquare, warp s x.1 = y from ?_)
    · intro x hx
      exact Subtype.ext hx
    by_cases h : y = 0
    · exact ⟨⟨0, by simp [OuterSquare, squareRadius_zero]⟩, (warp_zero s).trans h.symm⟩
    obtain ⟨u, hu, hyu⟩ := exists_on_square_ray h
    have hy' : squareRadius y ∈ Icc (profile (compression s u) 0) (profile (compression s u) 2) := by
      simpa only [profile_zero, profile_two] using
        (show squareRadius y ∈ Icc 0 2 from ⟨squareRadius_nonneg y, hy⟩)
    obtain ⟨r, hr, hry⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
      (continuous_profile (compression s u)).continuousOn hy'
    refine ⟨⟨r • u, ?_⟩, ?_⟩
    · change squareRadius (r • u) ≤ 2
      rw [squareRadius_smul _ _ hr.1, hu, mul_one]
      exact hr.2
    · rw [warp_on_ray s hu hr.1, hry]
      exact hyu.symm

/-- Radial collar homeomorphism, with the collar coordinate rescaled to `[0, 1]`. -/
def squareToDiscCollar : I × OuterSquare ≃ₜ I × OuterSquare := by
  let f : I × OuterSquare → I × OuterSquare := fun p => (p.1, warpSquare p.1 p.2)
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ h
      have hst : s = t := congrArg Prod.fst h
      subst t
      exact Prod.ext rfl ((warpSquare_bijective s).1 (congrArg Prod.snd h))
    · rintro ⟨s, y⟩
      obtain ⟨x, hx⟩ := (warpSquare_bijective s).2 y
      exact ⟨(s, x), Prod.ext rfl hx⟩
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) ?_
  exact continuous_fst.prodMk
    (Continuous.subtype_mk (continuous_warp.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _)

@[simp] theorem squareToDiscCollar_fst (s : I) (x : OuterSquare) :
    (squareToDiscCollar (s, x)).1 = s := rfl

@[simp] theorem squareToDiscCollar_zero (x : OuterSquare) :
    squareToDiscCollar (0, x) = (0, x) := by
  refine Prod.ext (squareToDiscCollar_fst 0 x) ?_
  apply Subtype.ext
  change warp 0 x.1 = x.1
  simp [warp]

theorem squareToDiscCollar_wall (s : I) (x : OuterSquare) (hx : squareRadius x.1 = 2) :
    squareToDiscCollar (s, x) = (s, x) := by
  refine Prod.ext (squareToDiscCollar_fst s x) ?_
  apply Subtype.ext
  change warp s x.1 = x.1
  simp [warp, hx, collarWeight_two]

/-- At the rounded end the preimage of the closed unit disc is exactly the inner square. -/
theorem squareToDiscCollar_mem_disc (x : OuterSquare) :
    ‖(squareToDiscCollar (1, x)).2.1‖ ≤ 1 ↔ squareRadius x.1 ≤ 1 := by
  change ‖warp 1 x.1‖ ≤ 1 ↔ squareRadius x.1 ≤ 1
  by_cases hx : squareRadius x.1 ≤ 1
  · rw [warp, collarWeight_of_le_one hx]
    simp [norm_radialRound]
  · have hn := squareRadius_le_norm x.1
    have hr : 1 < squareRadius x.1 := lt_of_not_ge hx
    have hnn : 0 < ‖x.1‖ := lt_trans (by norm_num) (hr.trans_le hn)
    let w := collarWeight (squareRadius x.1)
    have h₀ : 0 ≤ w := collarWeight_nonneg _
    have h₁ : w ≤ 1 := collarWeight_le_one _
    have hpos : 0 ≤ 1 - w + w * (squareRadius x.1 / ‖x.1‖) :=
      add_nonneg (sub_nonneg.mpr h₁) (mul_nonneg h₀ (div_nonneg (squareRadius_nonneg _) hnn.le))
    have hnorm : ‖warp 1 x.1‖ = (1 - w) * ‖x.1‖ + w * squareRadius x.1 := by
      change ‖(1 - 1 * w) • x.1 + (1 * w) • radialRound x.1‖ = _
      rw [one_mul, radialRound, smul_smul, ← add_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hpos, add_mul, mul_assoc, div_mul_cancel₀ _ hnn.ne']
    constructor
    · intro h
      have hle := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h₁)
      exfalso
      rw [hnorm] at h
      nlinarith only [hle, h, hr]
    · exact fun h => (hx h).elim

/-- The round disc has the radial parametrization of the inner square. -/
theorem squareToDiscCollar_apply_inner (x : OuterSquare) (hx : squareRadius x.1 ≤ 1) :
    (squareToDiscCollar (1, x)).2.1 = (squareRadius x.1 / ‖x.1‖) • x.1 := by
  change warp 1 x.1 = _
  rw [warp, collarWeight_of_le_one hx]
  simp [radialRound]

private def extendFun {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ A) (x : X) : X := by
  classical
  exact if hx : x ∈ A then (e ⟨x, hx⟩).1 else x

private theorem extendFun_mem {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ A) (x : A) : extendFun e x.1 = (e x).1 := by
  simp [extendFun, x.2]

private theorem extendFun_continuous {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) (e : A ≃ₜ A)
    (hfix : ∀ x : A, x.1 ∈ frontier A → e x = x) : Continuous (extendFun e) := by
  have hcover : A ∪ closure Aᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  rw [← continuousOn_univ, ← hcover]
  apply ContinuousOn.union_of_isClosed _ _ hA isClosed_closure
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr (fun x => (extendFun_mem e x).symm)
  · apply continuous_id.continuousOn.congr
    intro x hxc
    by_cases hx : x ∈ A
    · have hf : x ∈ frontier A := by
        rw [frontier_eq_closure_inter_closure, hA.closure_eq]
        exact ⟨hx, hxc⟩
      exact (extendFun_mem e ⟨x, hx⟩).trans (congrArg Subtype.val (hfix ⟨x, hx⟩ hf))
    · simp [extendFun, hx]

private theorem extendFun_leftInverse {X : Type*} [TopologicalSpace X] {A : Set X}
    (e : A ≃ₜ A) : Function.LeftInverse (extendFun e.symm) (extendFun e) := by
  intro x
  by_cases hx : x ∈ A
  · let p : A := ⟨x, hx⟩
    exact (congrArg (extendFun e.symm) (extendFun_mem e p)).trans
      ((extendFun_mem e.symm (e p)).trans (congrArg Subtype.val (e.symm_apply_apply p)))
  · simp [extendFun, hx]

/-- A closed product chart whose frontier lies on the fixed faces supports an ambient
square-to-disc homeomorphism. The first factor is unchanged in chart coordinates. -/
theorem exists_squareToDiscCollar_extension
    {X R : Type*} [TopologicalSpace X] [TopologicalSpace R] {A : Set X}
    (hA : IsClosed A) (c : (R × (I × OuterSquare)) ≃ₜ A)
    (hfrontier : ∀ p, (c p).1 ∈ frontier A → p.2.1 = 0 ∨ squareRadius p.2.2.1 = 2) :
    ∃ H : X ≃ₜ X, (∀ p, H (c p).1 = (c (p.1, squareToDiscCollar p.2)).1) ∧
      (∀ x ∉ A, H x = x) := by
  let d := (Homeomorph.refl R).prodCongr squareToDiscCollar
  let e := (c.symm.trans d).trans c
  have he (p : R × (I × OuterSquare)) : e (c p) = c (d p) := by
    change c (d (c.symm (c p))) = c (d p)
    rw [c.symm_apply_apply]
  have hfix (x : A) (hx : x.1 ∈ frontier A) : e x = x := by
    obtain ⟨⟨r, s, y⟩, rfl⟩ := c.surjective x
    rw [he]
    change c (r, squareToDiscCollar (s, y)) = c (r, s, y)
    rcases hfrontier (r, s, y) hx with (hs | hy)
    · change s = 0 at hs
      subst s
      rw [squareToDiscCollar_zero]
    · rw [squareToDiscCollar_wall s y hy]
  let H : X ≃ₜ X :=
    { toFun := extendFun e
      invFun := extendFun e.symm
      left_inv := extendFun_leftInverse e
      right_inv := extendFun_leftInverse e.symm
      continuous_toFun := extendFun_continuous hA e hfix
      continuous_invFun := extendFun_continuous hA e.symm fun x hx =>
        e.symm_apply_eq.mpr (hfix x hx).symm }
  refine ⟨H, ?_, ?_⟩
  · intro p
    exact (extendFun_mem e (c p)).trans (congrArg Subtype.val (he p))
  · intro x hx
    change extendFun e x = x
    simp [extendFun, hx]

end PuncturedTorusCollar

/-- A longitude in the attaching corner bounds a disc in the vertical boundary.
A reparametrization giving its normal coordinate one full turn cannot extend
over the handle while preserving the vertical boundary. -/
theorem no_verticalBoundary_extension_of_twisted_longitude
    (u : BoundaryS1) (F : StandardHandleH → StandardHandleH) (hF : Continuous F)
    (hV : MapsTo F verticalBoundaryH verticalBoundaryH) :
    ¬ ∀ θ : BoundaryS1, (F (boundaryS1ToD2 θ, boundaryS1ToD2 u)).2 = boundaryS1ToD2 θ := by
  intro htwist
  let first : I × BoundaryS1 → ClosedD2 := fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.2.2), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    linarith [p.1.2.1]⟩
  let path : I × BoundaryS1 → StandardHandleH := fun p => (first p, boundaryS1ToD2 u)
  have hpath : Continuous path :=
    (Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)) _).prodMk continuous_const
  have hp (p : I × BoundaryS1) : path p ∈ verticalBoundaryH :=
    mem_sphere_zero_iff_norm.mp u.2
  let H : I × BoundaryS1 → BoundaryS1 := fun p =>
    ⟨(F (path p)).2.1, mem_sphere_zero_iff_norm.mpr (hV (hp p))⟩
  have hH : Continuous H :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).comp (hF.comp hpath)) _
  apply not_nullhomotopic_id_boundaryS1
  refine ⟨H (1, u), H, hH, ?_, ?_⟩
  · intro θ
    have hstart : path (0, θ) = (boundaryS1ToD2 θ, boundaryS1ToD2 u) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change (1 - (0 : ℝ)) • θ.1 = θ.1
      simp
    exact Subtype.ext ((congrArg (fun q : StandardHandleH => (F q).2.1) hstart).trans
      (congrArg Subtype.val (htwist θ)))
  · intro θ
    have hfinish : path (1, θ) = path (1, u) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      change (1 - (1 : ℝ)) • θ.1 = (1 - (1 : ℝ)) • u.1
      simp
    exact Subtype.ext (congrArg (fun q : StandardHandleH => (F q).2.1) hfinish)

section StageCorollaries

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}

private def surfaceStageBasisIndex (g : ℕ) : Fin (2 * g) ≃ Fin g ⊕ Fin g :=
  (finCongr (two_mul g)).trans finSumFinEquiv.symm

/-- The two ordered halves of the finite index enumerate the A- and B-basis boundaries. -/
def surfaceStageBasisFin (S : SmoothModelSurfaceStage4D b) :
    Fin (2 * S.toThickened.genus) → FramedDiskBoundary M K :=
  (Sum.elim S.toThickened.basisA S.toThickened.basisB) ∘
    surfaceStageBasisIndex S.toThickened.genus

/-- Surface-stage gluing with the basis indexed by `Fin (2 * genus)`. -/
theorem surfaceStageSliceDiscHomeo_of_nonempty_torusModel
    (h : Nonempty ModelPuncturedTorusSliceDiscModel) (S : SmoothModelSurfaceStage4D b) :
    Nonempty (SliceDiscStageHomeo b S.toThickened.thickening S.toThickened.intSet
      (Fin (2 * S.toThickened.genus)) (surfaceStageBasisFin S)) := by
  obtain ⟨T⟩ := h
  exact ⟨(surfaceStageSliceDiscHomeo_of_torusModel T S).reindex rfl rfl
    (surfaceStageBasisIndex S.toThickened.genus) (fun _ => rfl)⟩

/-- Height-two gluing on the body carrier of the embedded capped grope, with the index,
basis, and open interior supplied by `gropeTopData`. -/
theorem gropeSliceDiscHomeo_of_nonempty_torusModel
    (h : Nonempty ModelPuncturedTorusSliceDiscModel) (G : SmoothModelHeight2Grope4D b) :
    let D := gropeTopData 1 G.toSmoothModelGrope2
    Nonempty (@SliceDiscStageHomeo M _ K b G.toEmbeddedCappedGrope4D.bodyCarrier
      D.2.2.2 D.1 D.2.1 D.2.2.1) := by
  obtain ⟨T⟩ := h
  have hstage {b' : FramedDiskBoundary M K} (S : SmoothModelGrope4D b' 1) :
      S.bodyCarrier = S.stage.toThickened.thickening := by
    exact subset_antisymm
      (union_subset (union_subset Subset.rfl (iUnion_subset S.stage.toThickened.basisA_subset))
        (iUnion_subset S.stage.toThickened.basisB_subset))
      (subset_union_left.trans subset_union_left)
  have hA (j : Fin G.stage1.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (h := 1) (G.toSmoothModelGrope2.childA j) =
        (G.stage2A j).toThickened.thickening := (hstage (G.toSmoothModelGrope2.childA j)).trans rfl
  have hB (j : Fin G.stage1.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (h := 1) (G.toSmoothModelGrope2.childB j) =
        (G.stage2B j).toThickened.thickening := (hstage (G.toSmoothModelGrope2.childB j)).trans rfl
  have hbody : G.toEmbeddedCappedGrope4D.bodyCarrier = G.toSmoothModelGrope2.bodyCarrier := by
    change G.stage1.toThickened.thickening ∪ (⋃ j, (G.stage2A j).toThickened.thickening) ∪
      (⋃ j, (G.stage2B j).toThickened.thickening) = G.stage1.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (h := 1) (G.toSmoothModelGrope2.childA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (h := 1) (G.toSmoothModelGrope2.childB j))
    exact congrArg₂ (fun A B => (G.stage1.toThickened.thickening ∪ A) ∪ B)
      (iUnion_congr hA).symm (iUnion_congr hB).symm
  let D := gropeTopData 1 G.toSmoothModelGrope2
  exact ⟨@SliceDiscStageHomeo.reindex M _ K b _ _ _ _ D.1 D.1 D.2.1 D.2.1 _ _
    (gropeSliceDiscHomeo_of_torusModel T 1 G.toSmoothModelGrope2)
    hbody rfl (Equiv.refl D.1) (fun _ => rfl)⟩

end StageCorollaries

#print axioms PuncturedTorusCollar.squareToDiscCollar
#print axioms PuncturedTorusCollar.squareToDiscCollar_fst
#print axioms PuncturedTorusCollar.squareToDiscCollar_zero
#print axioms PuncturedTorusCollar.squareToDiscCollar_wall
#print axioms PuncturedTorusCollar.squareToDiscCollar_mem_disc
#print axioms PuncturedTorusCollar.squareToDiscCollar_apply_inner
#print axioms PuncturedTorusCollar.exists_squareToDiscCollar_extension
#print axioms no_verticalBoundary_extension_of_twisted_longitude
#print axioms surfaceStageSliceDiscHomeo_of_nonempty_torusModel
#print axioms gropeSliceDiscHomeo_of_nonempty_torusModel

end Poincare4DModern.Core
