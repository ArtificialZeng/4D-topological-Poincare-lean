import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-! The actual affine fibre move in Connelly's compact collar proof.

Provenance: Robert Connelly, A New Proof of Brown's Collaring Theorem,
Proc. Amer. Math. Soc. 27 (1971), 180--182, p. 181.  This file proves the
continuous two-sided formulas; no collar or glued embedding is an input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ConnellyCollaring
open Set Topology

/-- Lower the bottom graph toward -1 using a genuine cutoff. -/
def lowered (f χ : ℝ) : ℝ := (1-χ)*f-χ

theorem lowered_bounds {f χ : ℝ} (hf : -1 ≤ f ∧ f ≤ 0)
    (hχ : 0 ≤ χ ∧ χ ≤ 1) : -1 ≤ lowered f χ ∧ lowered f χ ≤ f := by
  dsimp [lowered]
  constructor <;> nlinarith

@[simp] theorem lowered_zero (f : ℝ) : lowered f 0 = f := by simp [lowered]
@[simp] theorem lowered_one (f : ℝ) : lowered f 1 = -1 := by simp [lowered]
@[simp] theorem lowered_neg_one (χ : ℝ) : lowered (-1) χ = -1 := by
  dsimp [lowered]
  ring

theorem continuous_lowered : Continuous (fun p : ℝ × ℝ => lowered p.1 p.2) := by
  dsimp [lowered]
  fun_prop

/-- The affine increasing bijection of the fibre [a,1] onto [b,1]. -/
def fibreValue (a b t : ℝ) : ℝ := b+(t-a)*((1-b)/(1-a))

@[simp] theorem fibreValue_bottom (a b : ℝ) : fibreValue a b a = b := by
  simp [fibreValue]

@[simp] theorem fibreValue_top {a : ℝ} (ha : a < 1) (b : ℝ) :
    fibreValue a b 1 = 1 := by
  dsimp [fibreValue]
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr ha.ne')]
  ring

@[simp] theorem fibreValue_same {a : ℝ} (ha : a < 1) (t : ℝ) :
    fibreValue a a t = t := by
  simp [fibreValue, div_self (sub_ne_zero.mpr ha.ne')]

private theorem ratio_pos {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    0 < (1-b)/(1-a) := div_pos (sub_pos.mpr hb) (sub_pos.mpr ha)

private theorem one_sub_fibreValue {a : ℝ} (ha : a < 1) (b t : ℝ) :
    1-fibreValue a b t = (1-t)*((1-b)/(1-a)) := by
  dsimp [fibreValue]
  field_simp
  ring

theorem fibreValue_mem_iff {a b t : ℝ} (ha : a < 1) (hb : b < 1) :
    fibreValue a b t ∈ Icc b 1 ↔ t ∈ Icc a 1 := by
  have hr := ratio_pos ha hb
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · have : 0 ≤ (t-a)*((1-b)/(1-a)) := by
        simpa only [fibreValue, le_add_iff_nonneg_right] using hl
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hr).mp this)
    · have : 0 ≤ (1-t)*((1-b)/(1-a)) := by
        rw [← one_sub_fibreValue ha b t]
        exact sub_nonneg.mpr hu
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hr).mp this)
  · rintro ⟨hl,hu⟩
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) hr.le)
    · have : 0 ≤ 1-fibreValue a b t := by
        rw [one_sub_fibreValue ha b t]
        exact mul_nonneg (sub_nonneg.mpr hu) hr.le
      exact sub_nonneg.mp this

theorem fibreValue_inverse {a b : ℝ} (ha : a < 1) (hb : b < 1) (t : ℝ) :
    fibreValue b a (fibreValue a b t) = t := by
  dsimp [fibreValue]
  field_simp
  ring

/-- The literal closed region between a bottom graph and height 1. -/
def graphStrip {B : Type*} (f : B → ℝ) : Set (B × ℝ) :=
  {p | p.2 ∈ Icc (f p.1) 1}

variable {B : Type*} [TopologicalSpace B]

theorem isClosed_graphStrip (f : C(B,ℝ)) : IsClosed (graphStrip f) :=
  (isClosed_le (f.continuous.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)

/-- A homeomorphism between the two full graph regions, jointly continuous
in the base point, with the explicit inverse using the reversed affine map. -/
def graphStripHomeomorph (f g : C(B,ℝ)) (hf : ∀ x,f x < 1) (hg : ∀ x,g x < 1) :
    graphStrip f ≃ₜ graphStrip g where
  toFun p := ⟨(p.1.1,fibreValue (f p.1.1) (g p.1.1) p.1.2),
    (fibreValue_mem_iff (hf p.1.1) (hg p.1.1)).mpr p.property⟩
  invFun p := ⟨(p.1.1,fibreValue (g p.1.1) (f p.1.1) p.1.2),
    (fibreValue_mem_iff (hg p.1.1) (hf p.1.1)).mpr p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (fibreValue_inverse (hf p.1.1) (hg p.1.1) p.1.2)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (fibreValue_inverse (hg p.1.1) (hf p.1.1) p.1.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · dsimp [fibreValue]
      apply Continuous.add
      · fun_prop
      · apply Continuous.mul
        · fun_prop
        · apply Continuous.div
          · fun_prop
          · fun_prop
          · intro p
            exact sub_ne_zero.mpr (hf p.1.1).ne'
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · fun_prop
    · dsimp [fibreValue]
      apply Continuous.add
      · fun_prop
      · apply Continuous.mul
        · fun_prop
        · apply Continuous.div
          · fun_prop
          · fun_prop
          · intro p
            exact sub_ne_zero.mpr (hg p.1.1).ne'

@[simp] theorem graphStripHomeomorph_apply (f g : C(B,ℝ))
    (hf : ∀ x,f x < 1) (hg : ∀ x,g x < 1) (p : graphStrip f) :
    (graphStripHomeomorph f g hf hg p : B×ℝ) =
      (p.1.1,fibreValue (f p.1.1) (g p.1.1) p.1.2) := rfl

@[simp] theorem graphStripHomeomorph_symm_apply (f g : C(B,ℝ))
    (hf : ∀ x,f x < 1) (hg : ∀ x,g x < 1) (p : graphStrip g) :
    ((graphStripHomeomorph f g hf hg).symm p : B×ℝ) =
      (p.1.1,fibreValue (g p.1.1) (f p.1.1) p.1.2) := rfl

theorem graphStripHomeomorph_bottom (f g : C(B,ℝ))
    (hf : ∀ x,f x < 1) (hg : ∀ x,g x < 1) (x : B) :
    (graphStripHomeomorph f g hf hg ⟨(x,f x),le_rfl,(hf x).le⟩ : B×ℝ) = (x,g x) := by
  simp

theorem graphStripHomeomorph_top (f g : C(B,ℝ))
    (hf : ∀ x,f x < 1) (hg : ∀ x,g x < 1) (x : B) :
    (graphStripHomeomorph f g hf hg ⟨(x,1),(hf x).le,le_rfl⟩ : B×ℝ) = (x,1) := by
  simp [fibreValue_top (hf x)]

theorem graphStripHomeomorph_fixed (f g : C(B,ℝ))
    (hf : ∀ x,f x < 1) (hg : ∀ x,g x < 1) (p : graphStrip f)
    (h : f p.1.1=g p.1.1) :
    (graphStripHomeomorph f g hf hg p : B×ℝ) = p := by
  rw [graphStripHomeomorph_apply,← h,fibreValue_same (hf p.1.1)]

/-- The actual continuous new graph, not a supplied target graph. -/
def loweredGraph (f χ : C(B,ℝ)) : C(B,ℝ) :=
  ⟨fun x=>lowered (f x) (χ x),continuous_lowered.comp (f.continuous.prodMk χ.continuous)⟩

theorem loweredGraph_le (f χ : C(B,ℝ)) (hf : ∀x,-1≤f x ∧ f x≤0)
    (hχ : ∀x,0≤χ x ∧ χ x≤1) (x : B) : loweredGraph f χ x ≤ f x :=
  (lowered_bounds (hf x) (hχ x)).2

theorem loweredGraph_bounds (f χ : C(B,ℝ)) (hf : ∀x,-1≤f x ∧ f x≤0)
    (hχ : ∀x,0≤χ x ∧ χ x≤1) (x : B) :
    -1≤loweredGraph f χ x ∧ loweredGraph f χ x≤0 :=
  ⟨(lowered_bounds (hf x) (hχ x)).1,(loweredGraph_le f χ hf hχ x).trans (hf x).2⟩

theorem loweredGraph_eq_neg_one (f χ : C(B,ℝ)) (x : B) (hx : χ x=1) :
    loweredGraph f χ x = -1 := by
  change lowered (f x) (χ x) = -1
  rw [hx,lowered_one]

theorem loweredGraph_eq_self (f χ : C(B,ℝ)) (x : B) (hx : χ x=0) :
    loweredGraph f χ x = f x := by
  change lowered (f x) (χ x) = f x
  rw [hx,lowered_zero]

/-- When the new bottom is lower, the full old graph region is retained. -/
theorem graphStrip_subset_lowered (f χ : C(B,ℝ)) (hf : ∀x,-1≤f x ∧ f x≤0)
    (hχ : ∀x,0≤χ x ∧ χ x≤1) : graphStrip f ⊆ graphStrip (loweredGraph f χ) :=
  fun p hp=>⟨(loweredGraph_le f χ hf hχ p.1).trans hp.1,hp.2⟩

end Poincare4D.ConnellyCollaring
