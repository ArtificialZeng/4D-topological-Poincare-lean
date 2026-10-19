import StarLikeChart
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Polar coordinates: the cone over the unit sphere is the Euclidean space

Freedman 1982, §7, p. 417, Remark: "Replacing the metric space `Z` by `Sⁿ` in the definition below would
recover the usual notion [of star-like]." For a finite-dimensional real normed space `E` (proper and
nontrivial), the map `(z, t) ↦ t⁺ • z` is a homeomorphism `Cone (sphere 0 1) ≃ₜ E` (`polarHomeomorph`).
A closed set `W ⊆ E` which is a cone (closed under multiplication by `t ≥ 0`) meets the unit ball in the
star-like set with radius function `1` on directions in `W` and `0` elsewhere (`coneRadius`, upper
semicontinuous), so `W ∩ closedBall 0 1` is "star-like"-equivalent in `E` (`standardCellChart`). For
`W` a 2-plane in `ℝ⁴` this is the standard flat 2-cell used in Freedman §8.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function
open Cone

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]

/-- The direction space: the unit sphere. -/
abbrev Dir (E : Type) [NormedAddCommGroup E] : Type := sphere (0 : E) 1

instance : Nonempty (Dir E) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

/-- Polar coordinates `(z, t) ↦ t⁺ • z`. -/
def polar : Cone (Dir E) → E :=
  Quotient.lift (fun p : Dir E × ℝ => max p.2 0 • (p.1 : E)) (by
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    · simp [max_eq_right hp, max_eq_right hq])

omit [ProperSpace E] [Nontrivial E] in
@[simp] theorem polar_mk (p : Dir E × ℝ) : polar (Cone.mk p) = max p.2 0 • (p.1 : E) := rfl

omit [ProperSpace E] [Nontrivial E] in
theorem continuous_polar : Continuous (polar : Cone (Dir E) → E) :=
  ((continuous_snd.max continuous_const).smul (continuous_subtype_val.comp continuous_fst)).quotient_lift _

omit [ProperSpace E] [Nontrivial E] in
theorem norm_polar (w : Cone (Dir E)) : ‖polar w‖ = radius w := by
  induction w using Cone.ind with
  | h p =>
    rw [polar_mk, radius_mk, norm_smul_of_nonneg (le_max_right _ _), norm_eq_of_mem_sphere p.1, mul_one]

omit [ProperSpace E] [Nontrivial E] in
theorem polar_injective : Injective (polar : Cone (Dir E) → E) := by
  intro w w' h
  induction w using Cone.ind with
  | h p =>
    induction w' using Cone.ind with
    | h q =>
      rw [polar_mk, polar_mk] at h
      have hn : max p.2 0 = max q.2 0 := by
        have := congrArg norm h
        rwa [norm_smul_of_nonneg (le_max_right _ _), norm_smul_of_nonneg (le_max_right _ _),
          norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one] at this
      rcases le_or_gt p.2 0 with hp | hp
      · have hq : q.2 ≤ 0 := by
          rw [max_eq_right hp] at hn
          exact max_eq_right_iff.1 hn.symm
        exact mk_eq_mk_of_nonpos hp hq
      · have hpos : 0 < max q.2 0 := by rw [← hn]; exact lt_max_of_lt_left hp
        have hq : 0 < q.2 := by
          by_contra h0
          push Not at h0
          rw [max_eq_right h0] at hpos
          exact lt_irrefl _ hpos
        rw [max_eq_left hp.le, max_eq_left hq.le] at h hn
        have hz : (p.1 : E) = q.1 := by
          have := congrArg (fun v => (p.2)⁻¹ • v) h
          simp only [inv_smul_smul₀ hp.ne'] at this
          rw [this, hn, inv_smul_smul₀ hq.ne']
        congr 1
        exact Prod.ext (Subtype.ext hz) hn

open scoped Classical in
/-- The direction of a vector (an arbitrary direction for `0`). -/
def dir (x : E) : Dir E :=
  if h : x = 0 then Classical.arbitrary (Dir E) else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

omit [ProperSpace E] in
theorem coe_dir_of_ne_zero {x : E} (h : x ≠ 0) : ((dir x : Dir E) : E) = ‖x‖⁻¹ • x := by
  simp [dir, h]

/-- The inverse of polar coordinates. -/
def polarInv (x : E) : Cone (Dir E) := Cone.mk (dir x, ‖x‖)

omit [ProperSpace E] in
theorem polar_polarInv (x : E) : polar (polarInv x) = x := by
  rw [polarInv, polar_mk]
  show max ‖x‖ 0 • ((dir x : Dir E) : E) = x
  rw [max_eq_left (norm_nonneg x)]
  by_cases h : x = 0
  · subst h; simp
  · rw [coe_dir_of_ne_zero h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

omit [ProperSpace E] in
theorem polarInv_polar (w : Cone (Dir E)) : polarInv (polar w) = w :=
  polar_injective (polar_polarInv _)

omit [ProperSpace E] in
theorem continuousAt_dir {x : E} (hx : x ≠ 0) : ContinuousAt (dir : E → Dir E) x := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have hc : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
  refine hc.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact (coe_dir_of_ne_zero hy).symm

theorem continuous_polarInv : Continuous (polarInv : E → Cone (Dir E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    have : dist (polarInv y) (polarInv 0) = ‖y‖ := by
      show cdist (dir y, ‖y‖) (dir 0, ‖(0 : E)‖) = ‖y‖
      rw [cdist_of_nonpos_right (by simp), max_eq_left (norm_nonneg y)]
    exact this.trans_lt hy
  · exact continuous_mk.continuousAt.comp ((continuousAt_dir hx).prodMk continuous_norm.continuousAt)

/-- Polar coordinates as a homeomorphism `Cone (sphere 0 1) ≃ₜ E`. -/
def polarHomeomorph : Cone (Dir E) ≃ₜ E where
  toFun := polar
  invFun := polarInv
  left_inv := polarInv_polar
  right_inv := polar_polarInv
  continuous_toFun := continuous_polar
  continuous_invFun := continuous_polarInv

@[simp] theorem polarHomeomorph_apply (w : Cone (Dir E)) : polarHomeomorph w = polar w := rfl

@[simp] theorem polarHomeomorph_symm_apply (x : E) : polarHomeomorph.symm x = polarInv x := rfl

/-! ### Cone-shaped closed sets are star-like -/

open scoped Classical in
/-- The radius function of a cone-shaped set `W`: `1` on directions in `W`, `0` elsewhere. -/
def coneRadius (W : Set E) (z : Dir E) : ℝ := if (z : E) ∈ W then 1 else 0

omit [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] in
theorem coneRadius_nonneg (W : Set E) (z : Dir E) : 0 ≤ coneRadius W z := by
  unfold coneRadius; split_ifs <;> norm_num

omit [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] in
theorem coneRadius_le_one (W : Set E) (z : Dir E) : coneRadius W z ≤ 1 := by
  unfold coneRadius; split_ifs <;> norm_num

omit [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E] in
theorem coneRadius_usc {W : Set E} (hW : IsClosed W) : UpperSemicontinuous (coneRadius W) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro c
  by_cases hc0 : c ≤ 0
  · have : (coneRadius W) ⁻¹' Iio c = ∅ := by
      ext z
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hc0.trans (coneRadius_nonneg W z)
    rw [this]; exact isOpen_empty
  by_cases hc1 : 1 < c
  · have : (coneRadius W) ⁻¹' Iio c = univ := by
      ext z
      simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact (coneRadius_le_one W z).trans_lt hc1
    rw [this]; exact isOpen_univ
  · have : (coneRadius W) ⁻¹' Iio c = Subtype.val ⁻¹' Wᶜ := by
      ext z
      simp only [mem_preimage, mem_Iio, mem_compl_iff, coneRadius]
      split_ifs with h
      · exact ⟨fun h1 => absurd h1 hc1, fun hn => absurd h hn⟩
      · exact ⟨fun _ => h, fun _ => lt_of_not_ge hc0⟩
    rw [this]
    exact hW.isOpen_compl.preimage continuous_subtype_val

omit [ProperSpace E] in
/-- A closed cone `W` (containing `0`, closed under `t • ·` for `t ≥ 0`) meets the unit ball in the
image of the star-like set with radius `coneRadius W`. -/
theorem polar_image_closedStar_coneRadius {W : Set E} (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) :
    polar '' closedStar (coneRadius W) = W ∩ closedBall (0 : E) 1 := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    induction w using Cone.ind with
    | h p =>
      rw [mem_closedStar_mk (coneRadius_nonneg W)] at hw
      rw [polar_mk]
      refine ⟨?_, ?_⟩
      · by_cases hz : (p.1 : E) ∈ W
        · exact hWc _ (le_max_right _ _) _ hz
        · have : p.2 ≤ 0 := by simpa [coneRadius, hz] using hw
          rw [max_eq_right this, zero_smul]; exact hW0
      · rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (le_max_right _ _), norm_eq_of_mem_sphere,
          mul_one]
        exact max_le (hw.trans (coneRadius_le_one W p.1)) zero_le_one
  · rintro ⟨hxW, hx1⟩
    refine ⟨polarInv x, ?_, polar_polarInv x⟩
    rw [polarInv]
    apply mk_mem_closedStar
    show ‖x‖ ≤ coneRadius W (dir x)
    by_cases h0 : x = 0
    · subst h0; simpa using coneRadius_nonneg W (dir 0)
    · have hdir : ((dir x : Dir E) : E) ∈ W := by
        rw [coe_dir_of_ne_zero h0]
        exact hWc _ (inv_nonneg.2 (norm_nonneg x)) x hxW
      simp only [coneRadius, hdir, ↓reduceIte]
      exact mem_closedBall_zero_iff.1 hx1

omit [ProperSpace E] in
theorem polarInv_image_standardCell {W : Set E} (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) :
    polarInv '' (W ∩ closedBall (0 : E) 1) = starLike (coneRadius W) := by
  rw [← polar_image_closedStar_coneRadius hW0 hWc, image_image]
  simp only [polarInv_polar, image_id']

/-- The standard cell `W ∩ closedBall 0 1` of a closed cone `W ⊆ E` is "star-like"-equivalent in `E`
(Freedman p. 417), via polar coordinates. -/
def standardCellChart {W : Set E} (hW : IsClosed W) (hW0 : (0 : E) ∈ W)
    (hWc : ∀ t : ℝ, 0 ≤ t → ∀ w ∈ W, t • w ∈ W) : StarLikeChart (W ∩ closedBall (0 : E) 1) where
  Z := Dir E
  k := (polarHomeomorph (E := E)).symm.toPartialHomeomorph
  isOpen_source := by
    show IsOpen (univ : Set E)
    exact isOpen_univ
  isOpen_target := by
    show IsOpen (univ : Set (Cone (Dir E)))
    exact isOpen_univ
  q := coneRadius W
  usc_q := coneRadius_usc hW
  nonneg_q := coneRadius_nonneg W
  subset_source := subset_univ _
  image_eq := polarInv_image_standardCell hW0 hWc

end Poincare4D.BingShrinking

end
