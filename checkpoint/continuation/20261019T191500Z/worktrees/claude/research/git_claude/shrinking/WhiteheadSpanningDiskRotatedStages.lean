import WhiteheadHookSliceGeometry
import WhiteheadSpanningDiskTubeCollar

/-!
# Option (a) of proposal `6e79bcdf`: source-rotated descendant charts — all slices generic, explicit piece tree

**Decision pending at root.** This file adds a proved package and replaces nothing: the actual unrotated analysis
(`WhiteheadSpanningDiskSlice.lean`, `WhiteheadHookSliceGeometry.lean`) is unchanged.

`rotChart x = tubeChart (x.1 + rotA, x.2)`, `rotA = cB + 1/4`, `rotStage (n+1) = rotChart '' rotStage n`.

* `rotChart_image_stageT`: `rotChart '' stageT = tubeChart '' stageT`. The first child tube, and with it every
  first-stage result (δ, hatches, box height, flatness, Cantor exits), is unchanged; only the deeper placements change,
  by the isotopy of a source rotation.
* `childI_generic`, `childIII_generic`, `hatchA_angle_generic`, `hatchB_angle_generic`: orbit closure. The reduced child
  angles `θ/4 + π/4 - 1/4` and `7π/4 - θ/4 - 1/4` of a generic angle are generic, and both hatch angles (`π - 1/4`,
  `2π - 1/4`) are generic. Only `2 ≤ π ≤ 4` is used.
* `mem_rotChart_image_iff`, `stageSlice_succ`: at a generic frame angle `a`, the depth-`j+1` slice of the meridian is
  the union of the two images `crossMap b a '' stageSlice (childAngle b a) j`. Here `crossMap` is the arc
  cross-section similarity `ζ ↦ ±WI a + wtr·frame ζ`, of ratio `wtr` (`dist_crossMap`).
* `mem_stageSlice_iff`: the depth-`j` slice is exactly the union of the `2^j` closed balls
  `pieceSet a w = closedBall (pieceCenter a w) (2·wtr^|w|)`, `|w| = j`.
* `pieceSet_disjoint` (equal-length distinct words), `pieceSet_append_subset_ball` (each child inside its parent's
  OPEN ball), `diam_pieceSet_le` (`≤ 4·wtr^|w|`); bundled in `rotated_piece_package`.
* `hatchLow_mem_rotStage_iff`, `hatchHigh_mem_rotStage_iff`: for `‖z‖ ≤ 2` the hatch point
  `spanMap (1/8 + wtε·wtr·Re z, 4·wtr·Im z)` (resp. hatch B) lies in the depth-`j+1` rotated stage iff `z` lies in one
  of the `2^j` pieces of the hatch angle.

This is the M4 piece input of `injOn_limit_of_pieces` / `exists_relevel` for the rotated tower. Not claimed: the
sub-induction assembly, the Cantor levels on the pieces, the limit, multi-disk families, anything about Casson/DET.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-- The source rotation `α = cB + 1/4`. -/
def rotA : ℝ := cB + 1 / 4

theorem rotA_eq : rotA = 5 * π / 2 - 3 / 16 + 1 / 4 := by unfold rotA cB sW3 LH; ring

/-- The generic window of frame angles (real representatives). -/
def IsGenericAngle (θ : ℝ) : Prop := 15 / 128 + 33 / 4096 < θ ∧ θ < 2 * π - 15 / 128 - 33 / 4096

/-- The first child angle (arc I) of a generic frame angle, in the next rotated frame, reduced. -/
def childI (θ : ℝ) : ℝ := θ / 4 + π / 4 - 1 / 4
/-- The second child angle (arc III), reduced. -/
def childIII (θ : ℝ) : ℝ := 7 * π / 4 - θ / 4 - 1 / 4

/-- The reduced child angles are the true next-frame angles `s - rotA` up to `2π`. -/
theorem childI_spec (θ : ℝ) : ((childI θ : ℝ) : Real.Angle) = (((θ + 3 * π - 3 / 4) / 4 - rotA : ℝ) : Real.Angle) := by
  rw [rotA_eq]
  rw [show (θ + 3 * π - 3 / 4) / 4 - (5 * π / 2 - 3 / 16 + 1 / 4) = childI θ - 2 * π by unfold childI; ring,
    Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

theorem childIII_spec (θ : ℝ) :
    ((childIII θ : ℝ) : Real.Angle) = (((9 * π - 3 / 4 - θ) / 4 - rotA : ℝ) : Real.Angle) := by
  rw [rotA_eq]
  rw [show (9 * π - 3 / 4 - θ) / 4 - (5 * π / 2 - 3 / 16 + 1 / 4) = childIII θ - 2 * π by unfold childIII; ring,
    Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

/-- **Orbit closure**: children of generic angles are generic (only `2 ≤ π ≤ 4` is used). -/
theorem childI_generic {θ : ℝ} (h : IsGenericAngle θ) : IsGenericAngle (childI θ) := by
  have hπ := pi_gt'; have hπ4 := pi_lt'
  obtain ⟨h1, h2⟩ := h
  unfold childI; constructor <;> linarith

theorem childIII_generic {θ : ℝ} (h : IsGenericAngle θ) : IsGenericAngle (childIII θ) := by
  have hπ := pi_gt'; have hπ4 := pi_lt'
  obtain ⟨h1, h2⟩ := h
  unfold childIII; constructor <;> linarith

/-- The hatch angles in the first rotated frame: `cA - rotA ≡ π - 1/4` and `cB - rotA ≡ 2π - 1/4`, both generic. -/
theorem hatchA_angle_spec : (((cA - rotA) : ℝ) : Real.Angle) = ((π - 1 / 4 : ℝ) : Real.Angle) := by
  rw [show cA - rotA = (π - 1 / 4) - 2 * π by rw [rotA_eq, cA_eq]; ring, Real.Angle.coe_sub (π - 1 / 4) (2 * π),
    Real.Angle.coe_two_pi, sub_zero]

theorem hatchB_angle_spec : (((cB - rotA) : ℝ) : Real.Angle) = ((2 * π - 1 / 4 : ℝ) : Real.Angle) := by
  rw [show cB - rotA = (2 * π - 1 / 4) - 2 * π by rw [rotA_eq]; unfold cB sW3 LH; ring,
    Real.Angle.coe_sub (2 * π - 1 / 4) (2 * π), Real.Angle.coe_two_pi, sub_zero]

theorem hatchA_angle_generic : IsGenericAngle (π - 1 / 4) := by
  have hπ := pi_gt'; have hπ4 := pi_lt'; constructor <;> linarith
theorem hatchB_angle_generic : IsGenericAngle (2 * π - 1 / 4) := by
  have hπ := pi_gt'; have hπ4 := pi_lt'; constructor <;> linarith

/-! ### The rotated chart and its stages -/

/-- The source rotation by `rotA`. -/
def rotSrc (x : Real.Angle × ℂ) : Real.Angle × ℂ := (x.1 + (rotA : Real.Angle), x.2)

/-- The rotated chart `Φ_α = Φ ∘ rotSrc`. -/
def rotChart (x : Real.Angle × ℂ) : Real.Angle × ℂ := tubeChart (rotSrc x)

theorem rotSrc_image_stageT : rotSrc '' stageT = stageT := by
  ext x
  constructor
  · rintro ⟨y, ⟨-, hy⟩, rfl⟩; exact ⟨mem_univ _, hy⟩
  · rintro ⟨-, hx⟩
    exact ⟨(x.1 - (rotA : Real.Angle), x.2), ⟨mem_univ _, hx⟩, by simp [rotSrc]⟩

/-- **The first rotated child is the actual first child.** -/
theorem rotChart_image_stageT : rotChart '' stageT = tubeChart '' stageT := by
  rw [show rotChart = tubeChart ∘ rotSrc from rfl, image_comp, rotSrc_image_stageT]

theorem rotSrc_mem_source {x : Real.Angle × ℂ} (hx : x ∈ stageT) : rotSrc x ∈ tubeChart.source :=
  mem_tubeChart_source (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hx.2) (by unfold wtR; norm_num))

theorem injOn_rotChart : InjOn rotChart stageT := by
  intro x hx y hy h
  have h' := tubeChart.injOn (rotSrc_mem_source hx) (rotSrc_mem_source hy) h
  have h1 : x.1 + (rotA : Real.Angle) = y.1 + (rotA : Real.Angle) := by have := congrArg Prod.fst h'; exact this
  have h2 : x.2 = y.2 := by have := congrArg Prod.snd h'; exact this
  exact Prod.ext (add_right_cancel h1) h2

/-- The rotated stages `rotStage (n+1) = rotChart '' rotStage n`. -/
def rotStage : ℕ → Set (Real.Angle × ℂ)
  | 0 => stageT
  | n + 1 => rotChart '' rotStage n

theorem rotStage_subset_stageT (n : ℕ) : rotStage n ⊆ stageT := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    show rotChart '' rotStage n ⊆ stageT
    refine (image_mono ih).trans ?_
    rw [rotChart_image_stageT]
    exact tubeChart_mapsTo_stageT.image_subset

theorem rotStage_one : rotStage 1 = tubeChart '' stageT := rotChart_image_stageT

/-! ### Cross-section maps of the generic slice -/

/-- The two cross-section maps at a frame angle `a` (`false`: arc I, `true`: arc III). -/
def crossMap (b : Bool) (a : ℝ) (ζ : ℂ) : ℂ :=
  if b then WIII a + (wtr : ℂ) * frameMap (AIII a) true ζ else WI a + (wtr : ℂ) * frameMap (AI a) false ζ

/-- The corresponding child frame angle. -/
def childAngle (b : Bool) (a : ℝ) : ℝ := if b then childIII a else childI a

theorem childAngle_generic (b : Bool) {a : ℝ} (ha : IsGenericAngle a) : IsGenericAngle (childAngle b a) := by
  cases b
  · exact childI_generic ha
  · exact childIII_generic ha

theorem rotChart_child (b : Bool) {a : ℝ} (ha : IsGenericAngle a) (ζ : ℂ) :
    rotChart (((childAngle b a : ℝ) : Real.Angle), ζ) = ((a : Real.Angle), crossMap b a ζ) := by
  have hπ := pi_gt'
  have hπ4 := pi_lt'
  obtain ⟨h1, h2⟩ := ha
  cases b
  · have hs : ((childI a : ℝ) : Real.Angle) + (rotA : Real.Angle) = (((a + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle) := by
      rw [childI_spec, ← Real.Angle.coe_add, sub_add_cancel]
    show tubeChart (((childI a : ℝ) : Real.Angle) + (rotA : Real.Angle), ζ) = _
    rw [hs, tubeChart_arcI (by unfold sW4; linarith) (by unfold sW1; linarith)]
    show ((ΘI ((a + 3 * π - 3 / 4) / 4) : Real.Angle), _) = _
    have e : ΘI ((a + 3 * π - 3 / 4) / 4) = a := by unfold ΘI; ring
    rw [e]; rfl
  · have hs : ((childIII a : ℝ) : Real.Angle) + (rotA : Real.Angle) =
        (((9 * π - 3 / 4 - a) / 4 : ℝ) : Real.Angle) := by
      rw [childIII_spec, ← Real.Angle.coe_add, sub_add_cancel]
    show tubeChart (((childIII a : ℝ) : Real.Angle) + (rotA : Real.Angle), ζ) = _
    rw [hs, tubeChart_arcIII (by unfold sW2; linarith) (by unfold sW3; linarith)]
    show ((ΘIII ((9 * π - 3 / 4 - a) / 4) : Real.Angle), _) = _
    have e : ΘIII ((9 * π - 3 / 4 - a) / 4) = a := by unfold ΘIII; ring
    rw [e]; rfl

theorem norm_crossMap_le (b : Bool) (a : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) : ‖crossMap b a ζ‖ ≤ 2 := by
  have hw : (0 : ℝ) < wtr := by unfold wtr; norm_num
  have key : ∀ (W : ℂ) (α : ℝ) (cj : Bool), ‖W‖ ≤ 1 / 4 → ‖W + (wtr : ℂ) * frameMap α cj ζ‖ ≤ 2 := by
    intro W α cj hW
    calc _ ≤ ‖W‖ + ‖(wtr : ℂ) * frameMap α cj ζ‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos hw]
        exact add_le_add hW (mul_le_mul_of_nonneg_left hζ hw.le)
      _ ≤ 2 := by unfold wtr; norm_num
  cases b
  · exact key _ _ _ (norm_WI_le a)
  · exact key _ _ _ (by rw [WIII, norm_neg]; exact norm_WI_le a)

/-- **The generic slice of the rotated child, in coordinates.** -/
theorem mem_rotChart_image_iff {a : ℝ} (ha : IsGenericAngle a) {ζ : ℂ} :
    ((a : Real.Angle), ζ) ∈ rotChart '' stageT ↔ ∃ b : Bool, ∃ ζ' : ℂ, ‖ζ'‖ ≤ 2 ∧ ζ = crossMap b a ζ' := by
  have hsl := slice_generic (θ₀ := a) ha.1 ha.2
  rw [← rotChart_image_stageT] at hsl
  constructor
  · intro hx
    have hx' : ((a : Real.Angle), ζ) ∈ rotChart '' stageT ∩ {x | x.1 = (a : Real.Angle)} := ⟨hx, rfl⟩
    rw [hsl] at hx'
    have hπ := pi_gt'; have hπ4 := pi_lt'
    obtain ⟨h1, h2⟩ := ha
    rcases hx' with ⟨⟨u, ζ'⟩, ⟨hu, hζ'⟩, he⟩ | ⟨⟨u, ζ'⟩, ⟨hu, hζ'⟩, he⟩
    · rw [mem_singleton_iff] at hu
      subst hu
      rw [tubeChart_arcI (by unfold sW4; linarith) (by unfold sW1; linarith)] at he
      refine ⟨false, ζ', mem_closedBall_zero_iff.1 hζ', ?_⟩
      have := congrArg Prod.snd he
      simp only [arcMap] at this
      rw [show ΘI ((a + 3 * π - 3 / 4) / 4) = a by unfold ΘI; ring] at this
      rw [← this]; rfl
    · rw [mem_singleton_iff] at hu
      subst hu
      rw [tubeChart_arcIII (by unfold sW2; linarith) (by unfold sW3; linarith)] at he
      refine ⟨true, ζ', mem_closedBall_zero_iff.1 hζ', ?_⟩
      have := congrArg Prod.snd he
      simp only [arcMap] at this
      rw [show ΘIII ((9 * π - 3 / 4 - a) / 4) = a by unfold ΘIII; ring] at this
      rw [← this]; rfl
  · rintro ⟨b, ζ', hζ', rfl⟩
    exact ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ'⟩, rotChart_child b ha ζ'⟩

/-! ### The stage slices of a meridian -/

/-- Normal coordinates of the depth-`j` rotated stage in the meridian of frame angle `a`. -/
def stageSlice (a : ℝ) (j : ℕ) : Set ℂ := {ζ | ‖ζ‖ ≤ 2 ∧ ((a : Real.Angle), ζ) ∈ rotStage j}

theorem stageSlice_zero (a : ℝ) : stageSlice a 0 = closedBall (0 : ℂ) 2 := by
  ext ζ
  simp only [stageSlice, mem_closedBall_zero_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _, mem_closedBall_zero_iff.2 h⟩⟩

/-- **The stage recursion**: the depth-`j+1` slice is the union of the two cross-section images of the children's
depth-`j` slices. -/
theorem stageSlice_succ {a : ℝ} (ha : IsGenericAngle a) (j : ℕ) :
    stageSlice a (j + 1) = ⋃ b : Bool, crossMap b a '' stageSlice (childAngle b a) j := by
  ext ζ
  constructor
  · rintro ⟨hζ, y, hy, hyx⟩
    have hyT := rotStage_subset_stageT j hy
    have hx : ((a : Real.Angle), ζ) ∈ rotChart '' stageT := ⟨y, hyT, hyx⟩
    obtain ⟨b, ζ', hζ', rfl⟩ := (mem_rotChart_image_iff ha).1 hx
    have hc := rotChart_child b ha ζ'
    have hy' : y = (((childAngle b a : ℝ) : Real.Angle), ζ') :=
      injOn_rotChart hyT ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ'⟩ (hyx.trans hc.symm)
    subst hy'
    exact mem_iUnion.2 ⟨b, ζ', ⟨hζ', hy⟩, rfl⟩
  · intro hζ
    obtain ⟨b, ζ', ⟨hζ', hy⟩, rfl⟩ := mem_iUnion.1 hζ
    exact ⟨norm_crossMap_le b a hζ', _, hy, rotChart_child b ha ζ'⟩

/-! ### The explicit piece tree -/

theorem frameMap_sub (α : ℝ) (cj : Bool) (ζ c : ℂ) : frameMap α cj (ζ - c) = frameMap α cj ζ - frameMap α cj c := by
  unfold frameMap; cases cj <;> simp [map_sub, mul_sub]

theorem frameMap_zero (α : ℝ) (cj : Bool) : frameMap α cj 0 = 0 := by
  unfold frameMap; cases cj <;> simp

theorem wtr_pos' : (0 : ℝ) < wtr := by unfold wtr; norm_num

/-- `crossMap b a` is a similarity of ratio `wtr`. -/
theorem dist_crossMap (b : Bool) (a : ℝ) (ζ c : ℂ) : dist (crossMap b a ζ) (crossMap b a c) = wtr * dist ζ c := by
  have key : ∀ (W : ℂ) (α : ℝ) (cj : Bool),
      dist (W + (wtr : ℂ) * frameMap α cj ζ) (W + (wtr : ℂ) * frameMap α cj c) = wtr * dist ζ c := by
    intro W α cj
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, ← frameMap_sub, norm_mul, Complex.norm_real,
      norm_frameMap, Real.norm_eq_abs, abs_of_pos wtr_pos']
  cases b
  · exact key _ _ _
  · exact key _ _ _

theorem crossMap_injective (b : Bool) (a : ℝ) : Function.Injective (crossMap b a) := by
  intro ζ c h
  have := dist_crossMap b a ζ c
  rw [h, dist_self] at this
  exact dist_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left wtr_pos'.ne')

theorem crossMap_image_closedBall (b : Bool) (a : ℝ) (c : ℂ) (r : ℝ) :
    crossMap b a '' closedBall c r = closedBall (crossMap b a c) (wtr * r) := by
  ext v
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall, dist_crossMap]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hζ) wtr_pos'.le
  · intro hv
    -- invert the similarity
    have key : ∀ (W : ℂ) (α : ℝ) (cj : Bool), (∀ ζ, crossMap b a ζ = W + (wtr : ℂ) * frameMap α cj ζ) →
        v ∈ crossMap b a '' closedBall c r := by
      intro W α cj hform
      set ζ := frameInv α cj ((v - W) / (wtr : ℂ)) with hζdef
      have hv' : crossMap b a ζ = v := by
        rw [hform, hζdef, frameMap_frameInv, mul_div_cancel₀ _ (by exact_mod_cast wtr_pos'.ne'), add_sub_cancel]
      refine ⟨ζ, ?_, hv'⟩
      rw [mem_closedBall]
      have h := dist_crossMap b a ζ c
      rw [hv'] at h
      have hv2 := mem_closedBall.1 hv
      have : wtr * dist ζ c ≤ wtr * r := by rw [← h]; exact hv2
      exact le_of_mul_le_mul_left this wtr_pos'
    cases b
    · exact key _ _ _ fun ζ => rfl
    · exact key _ _ _ fun ζ => rfl

theorem crossMap_image_ball_subset (b : Bool) (a : ℝ) (c : ℂ) (r : ℝ) :
    crossMap b a '' ball c r ⊆ ball (crossMap b a c) (wtr * r) := by
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [mem_ball, dist_crossMap]
  exact mul_lt_mul_of_pos_left (mem_ball.1 hζ) wtr_pos'

/-- Centres of the pieces (first letter = topmost branch). -/
def pieceCenter : ℝ → List Bool → ℂ
  | _, [] => 0
  | a, b :: w => crossMap b a (pieceCenter (childAngle b a) w)

/-- The piece of word `w`: the closed ball of radius `2·wtr^|w|` about its centre. -/
def pieceSet (a : ℝ) (w : List Bool) : Set ℂ := closedBall (pieceCenter a w) (2 * wtr ^ w.length)

theorem crossMap_image_pieceSet (b : Bool) (a : ℝ) (w : List Bool) :
    crossMap b a '' pieceSet (childAngle b a) w = pieceSet a (b :: w) := by
  rw [pieceSet, crossMap_image_closedBall, pieceSet, pieceCenter, List.length_cons, pow_succ]
  congr 1; ring

/-- **The depth-`j` slice is exactly the union of the `2^j` pieces of length-`j` words.** -/
theorem mem_stageSlice_iff {a : ℝ} (ha : IsGenericAngle a) (j : ℕ) (ζ : ℂ) :
    ζ ∈ stageSlice a j ↔ ∃ w : List Bool, w.length = j ∧ ζ ∈ pieceSet a w := by
  induction j generalizing a ζ with
  | zero =>
    rw [stageSlice_zero]
    constructor
    · intro h; exact ⟨[], rfl, by simpa [pieceSet, pieceCenter] using h⟩
    · rintro ⟨w, hw, h⟩
      rw [List.length_eq_zero_iff] at hw
      subst hw
      simpa [pieceSet, pieceCenter] using h
  | succ j ih =>
    rw [stageSlice_succ ha, mem_iUnion]
    constructor
    · rintro ⟨b, ζ', hζ', rfl⟩
      obtain ⟨w, hw, h⟩ := (ih (childAngle_generic b ha) ζ').1 hζ'
      refine ⟨b :: w, by rw [List.length_cons, hw], ?_⟩
      rw [← crossMap_image_pieceSet]
      exact ⟨ζ', h, rfl⟩
    · rintro ⟨w, hw, h⟩
      cases w with
      | nil => simp at hw
      | cons b w =>
        rw [← crossMap_image_pieceSet] at h
        obtain ⟨ζ', hζ', rfl⟩ := h
        rw [List.length_cons, Nat.add_right_cancel_iff] at hw
        exact ⟨b, ζ', (ih (childAngle_generic b ha) ζ').2 ⟨w, hw, hζ'⟩, rfl⟩

theorem pieceSet_subset_closedBall (a : ℝ) (w : List Bool) : pieceSet a w ⊆ closedBall (0 : ℂ) 2 := by
  induction w generalizing a with
  | nil => simp [pieceSet, pieceCenter]
  | cons b w ih =>
    rw [← crossMap_image_pieceSet]
    rintro _ ⟨ζ, hζ, rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_crossMap_le b a (mem_closedBall_zero_iff.1 (ih _ hζ)))

theorem crossMap_zero_norm (b : Bool) (a : ℝ) : ‖crossMap b a 0‖ ≤ 1 / 4 := by
  cases b
  · simp only [crossMap, Bool.false_eq_true, ↓reduceIte, frameMap_zero, mul_zero, add_zero]; exact norm_WI_le a
  · simp only [crossMap, ↓reduceIte, frameMap_zero, mul_zero, add_zero]; rw [WIII, norm_neg]; exact norm_WI_le a

/-- **Nesting in interiors**: a child piece lies in the open ball of its parent. -/
theorem pieceSet_append_subset_ball (a : ℝ) (w : List Bool) (b' : Bool) :
    pieceSet a (w ++ [b']) ⊆ ball (pieceCenter a w) (2 * wtr ^ w.length) := by
  induction w generalizing a with
  | nil =>
    intro v hv
    rw [mem_ball]
    simp only [pieceSet, List.nil_append, List.length_singleton, pow_one, pieceCenter, mem_closedBall] at hv
    simp only [pieceCenter, List.length_nil, pow_zero, mul_one, dist_zero_right]
    have h0 := crossMap_zero_norm b' a
    have hv' : ‖v‖ ≤ ‖crossMap b' a 0‖ + 2 * wtr := by
      have := norm_le_norm_add_norm_sub' v (crossMap b' a 0)
      rw [← dist_eq_norm] at this; linarith
    unfold wtr at hv'; linarith
  | cons b w ih =>
    rw [List.cons_append, ← crossMap_image_pieceSet]
    refine (image_mono (ih (childAngle b a))).trans ((crossMap_image_ball_subset b a _ _).trans ?_)
    rw [pieceCenter, List.length_cons, pow_succ]
    exact ball_subset_ball (by rw [mul_comm wtr, mul_assoc])

/-- **Disjointness** of the pieces of distinct words of equal length. -/
theorem pieceSet_disjoint (a : ℝ) {w w' : List Bool} (hl : w.length = w'.length) (hne : w ≠ w') :
    Disjoint (pieceSet a w) (pieceSet a w') := by
  induction w generalizing a w' with
  | nil =>
    cases w' with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hl
  | cons b w ih =>
    cases w' with
    | nil => simp at hl
    | cons b' w' =>
      rw [← crossMap_image_pieceSet, ← crossMap_image_pieceSet]
      by_cases hb : b = b'
      · subst hb
        have hw : w ≠ w' := fun h => hne (by rw [h])
        exact (ih (childAngle b a) (by simpa using hl) hw).image (crossMap_injective b a).injOn
          (Set.subset_univ _) (Set.subset_univ _) |> fun h => by
            simpa [Set.image_univ] using (Set.disjoint_image_iff (crossMap_injective b a)).2
              (ih (childAngle b a) (by simpa using hl) hw)
      · -- different first letters: the two arc cross-sections are far apart
        rw [Set.disjoint_left]
        rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', he⟩
        have hζ2 := mem_closedBall_zero_iff.1 (pieceSet_subset_closedBall _ w hζ)
        have hζ2' := mem_closedBall_zero_iff.1 (pieceSet_subset_closedBall _ w' hζ')
        have hW := norm_WI_ge a
        have hw : (0 : ℝ) < wtr := wtr_pos'
        have hf : ∀ (α : ℝ) (cj : Bool) (x : ℂ), ‖x‖ ≤ 2 → ‖(wtr : ℂ) * frameMap α cj x‖ ≤ 2 * wtr := by
          intro α cj x hx
          rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos hw]; nlinarith
        have hn : ‖(2 : ℂ) * WI a‖ = 2 * ‖WI a‖ := by rw [norm_mul]; norm_num
        have hfar : ∀ X Y : ℂ, ‖X‖ ≤ 2 * wtr → ‖Y‖ ≤ 2 * wtr → (2 : ℂ) * WI a = X - Y → False := by
          intro X Y hX hY hXY
          have h3 : ‖(2 : ℂ) * WI a‖ ≤ 4 * wtr := by
            rw [hXY]; calc _ ≤ ‖X‖ + ‖Y‖ := _root_.norm_sub_le _ _
              _ ≤ 4 * wtr := by linarith
          rw [hn] at h3
          unfold wtr at h3; linarith
        cases b <;> cases b'
        · exact hb rfl
        · simp only [crossMap, Bool.false_eq_true, ↓reduceIte] at he
          unfold WIII at he
          exact hfar _ _ (hf (AIII a) true ζ' hζ2') (hf (AI a) false ζ hζ2) (by linear_combination -he)
        · simp only [crossMap, Bool.false_eq_true, ↓reduceIte] at he
          unfold WIII at he
          exact hfar _ _ (hf (AIII a) true ζ hζ2) (hf (AI a) false ζ' hζ2') (by linear_combination he)
        · exact hb rfl

theorem diam_pieceSet_le (a : ℝ) (w : List Bool) : Metric.diam (pieceSet a w) ≤ 4 * wtr ^ w.length := by
  have := Metric.diam_closedBall (x := pieceCenter a w) (r := 2 * wtr ^ w.length)
    (by have := pow_nonneg wtr_pos'.le w.length; linarith)
  rw [pieceSet]; linarith

/-! ### The hatched disks against all rotated descendant stages -/

theorem rotChart_hatchA (z : ℂ) : rotChart (((π - 1 / 4 : ℝ) : Real.Angle), z) = tubeChart ((cA : Real.Angle), z) := by
  show tubeChart (((π - 1 / 4 : ℝ) : Real.Angle) + (rotA : Real.Angle), z) = _
  rw [← hatchA_angle_spec, ← Real.Angle.coe_add, sub_add_cancel]

theorem rotChart_hatchB (z : ℂ) :
    rotChart (((2 * π - 1 / 4 : ℝ) : Real.Angle), z) = tubeChart ((cB : Real.Angle), z) := by
  show tubeChart (((2 * π - 1 / 4 : ℝ) : Real.Angle) + (rotA : Real.Angle), z) = _
  rw [← hatchB_angle_spec, ← Real.Angle.coe_add, sub_add_cancel]

theorem mem_rotStage_succ_iff {a : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 2) (j : ℕ) :
    rotChart ((a : Real.Angle), z) ∈ rotStage (j + 1) ↔ z ∈ stageSlice a j := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyx' := injOn_rotChart (rotStage_subset_stageT j hy) ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩ hyx
    subst hyx'
    exact ⟨hz, hy⟩
  · rintro ⟨-, hy⟩
    exact ⟨_, hy, rfl⟩

/-- **Hatch A against the depth-`j+1` rotated stage**: for `‖z‖ ≤ 2`, the hatch point `spanMap (L z)` lies in the
stage iff `z` lies in one of the `2^j` explicit pieces (closed balls of radius `2·wtr^j`). -/
theorem hatchLow_mem_rotStage_iff {z : ℂ} (hz : ‖z‖ ≤ 2) (j : ℕ) :
    spanMap ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im) ∈ rotStage (j + 1) ↔
      ∃ w : List Bool, w.length = j ∧ z ∈ pieceSet (π - 1 / 4) w := by
  rw [spanMap_hatchLow_apply hz, ← rotChart_hatchA, mem_rotStage_succ_iff hz]
  exact mem_stageSlice_iff hatchA_angle_generic j z

/-- **Hatch B against the depth-`j+1` rotated stage.** -/
theorem hatchHigh_mem_rotStage_iff {z : ℂ} (hz : ‖z‖ ≤ 2) (j : ℕ) :
    spanMap (2 * π - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im)) ∈ rotStage (j + 1) ↔
      ∃ w : List Bool, w.length = j ∧ z ∈ pieceSet (2 * π - 1 / 4) w := by
  rw [spanMap_hatchHigh_apply hz, ← rotChart_hatchB, mem_rotStage_succ_iff hz]
  exact mem_stageSlice_iff hatchB_angle_generic j z

/-- **The descendant piece package for a generic frame angle** (consumer: `injOn_limit_of_pieces`,
`exists_relevel`): the pieces of length-`j` words exhaust the depth-`j` slice, are pairwise disjoint, every child lies
in the open ball of its parent, and their diameters are at most `4·wtr^j`. -/
theorem rotated_piece_package {a : ℝ} (ha : IsGenericAngle a) :
    (∀ j ζ, ζ ∈ stageSlice a j ↔ ∃ w : List Bool, w.length = j ∧ ζ ∈ pieceSet a w) ∧
    (∀ w w' : List Bool, w.length = w'.length → w ≠ w' → Disjoint (pieceSet a w) (pieceSet a w')) ∧
    (∀ (w : List Bool) (b : Bool), pieceSet a (w ++ [b]) ⊆ ball (pieceCenter a w) (2 * wtr ^ w.length)) ∧
    (∀ w : List Bool, Metric.diam (pieceSet a w) ≤ 4 * wtr ^ w.length) :=
  ⟨fun j ζ => mem_stageSlice_iff ha j ζ, fun _ _ hl hne => pieceSet_disjoint a hl hne,
    fun w b => pieceSet_append_subset_ball a w b, fun w => diam_pieceSet_le a w⟩

end Poincare4D.BingShrinking.Whitehead
