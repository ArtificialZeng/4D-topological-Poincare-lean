import H2R5TargetR21

/-!
# Variable-width and unconditional boundary collars on the capped cylinder `W U`

Constructs `collarBottom`, `collarTop`, `collarFun`, `collarCMap` for any width `w > 0`
and continuous positive widths `δ₀ : P → ℝ`, `δ₁ : U → ℝ` with `w * δ₀ p < 1/2` and
`w * δ₁ u < 1/2`, proving `IsEmbedding`, disjoint face images, and exact boundary values
`bottom U`, `top U`. Instantiates `variableBoundaryCollar` and the unconditional
`cappedBoundaryCollar (U : Opens P) : BoundaryCollar U` with NO extra hypotheses.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton ProperCobordism H2R5

variable {P : Type} [TopologicalSpace P] (U : Opens P)

/-- Bottom collar branch `(p, a) ↦ (p, a * δ₀ p)` into `W U`. -/
def collarBottom (w : ℝ) (δ₀ : P → ℝ)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (z : P × Set.Icc (0 : ℝ) w) : W U :=
  ⟨(z.1, ⟨(z.2 : ℝ) * δ₀ z.1, by
    have ha := z.2.property; have hd := h₀ z.1
    refine ⟨mul_nonneg ha.1 hd.1.le, ?_⟩
    have hmul : (z.2 : ℝ) * δ₀ z.1 ≤ w * δ₀ z.1 := mul_le_mul_of_nonneg_right ha.2 hd.1.le
    linarith [hd.2]⟩),
    Or.inl (by
      show ((z.2 : ℝ) * δ₀ z.1) < (1 : ℝ)
      have hmul : (z.2 : ℝ) * δ₀ z.1 ≤ w * δ₀ z.1 :=
        mul_le_mul_of_nonneg_right z.2.property.2 (h₀ z.1).1.le
      linarith [(h₀ z.1).2])⟩

/-- Top collar branch `(u, a) ↦ (u.val, 1 - a * δ₁ u)` into `W U`. -/
def collarTop (w : ℝ) (δ₁ : U → ℝ)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (z : U × Set.Icc (0 : ℝ) w) : W U :=
  ⟨(z.1.val, ⟨1 - (z.2 : ℝ) * δ₁ z.1, by
    have ha := z.2.property; have hd := h₁ z.1
    have hmul : (z.2 : ℝ) * δ₁ z.1 ≤ w * δ₁ z.1 := mul_le_mul_of_nonneg_right ha.2 hd.1.le
    have hnn : 0 ≤ (z.2 : ℝ) * δ₁ z.1 := mul_nonneg ha.1 hd.1.le
    constructor <;> linarith [hd.2]⟩),
    Or.inr z.1.property⟩

/-- Combined collar map `(P ⊕ U) × [0, w] → W U`. -/
def collarFun (w : ℝ) (δ₀ : P → ℝ) (δ₁ : U → ℝ)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (z : (P ⊕ U) × Set.Icc (0 : ℝ) w) : W U :=
  match z.1 with
  | Sum.inl p => collarBottom U w δ₀ h₀ (p, z.2)
  | Sum.inr u => collarTop U w δ₁ h₁ (u, z.2)

theorem continuous_collarBottom {w : ℝ} {δ₀ : P → ℝ}
    (hδ₀ : Continuous δ₀) (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2) :
    Continuous (collarBottom U w δ₀ h₀) :=
  Continuous.subtype_mk (continuous_fst.prodMk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_snd).mul (hδ₀.comp continuous_fst)) _)) _

theorem continuous_collarTop {w : ℝ} {δ₁ : U → ℝ}
    (hδ₁ : Continuous δ₁) (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    Continuous (collarTop U w δ₁ h₁) :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).prodMk
    (Continuous.subtype_mk (continuous_const.sub
      ((continuous_subtype_val.comp continuous_snd).mul (hδ₁.comp continuous_fst))) _)) _

theorem continuous_collarFun {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    Continuous (collarFun U w δ₀ δ₁ h₀ h₁) := by
  have heq : collarFun U w δ₀ δ₁ h₀ h₁ =
      Sum.elim (collarBottom U w δ₀ h₀) (collarTop U w δ₁ h₁) ∘
        Homeomorph.sumProdDistrib := by
    funext ⟨m, a⟩; cases m <;> rfl
  rw [heq]
  exact (Continuous.sumElim (continuous_collarBottom U hδ₀ h₀)
    (continuous_collarTop U hδ₁ h₁)).comp Homeomorph.sumProdDistrib.continuous

def collarCMap {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    C((P ⊕ U) × Set.Icc (0 : ℝ) w, W U) :=
  ⟨collarFun U w δ₀ δ₁ h₀ h₁, continuous_collarFun U hδ₀ hδ₁ h₀ h₁⟩

theorem collarBottom_snd_lt_half {w : ℝ} {δ₀ : P → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2) (z : P × Set.Icc (0 : ℝ) w) :
    ((collarBottom U w δ₀ h₀ z).val.2 : ℝ) < 1 / 2 := by
  show (z.2 : ℝ) * δ₀ z.1 < 1 / 2
  have hmul : (z.2 : ℝ) * δ₀ z.1 ≤ w * δ₀ z.1 :=
    mul_le_mul_of_nonneg_right z.2.property.2 (h₀ z.1).1.le
  linarith [(h₀ z.1).2]

theorem half_lt_collarTop_snd {w : ℝ} {δ₁ : U → ℝ}
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) (z : U × Set.Icc (0 : ℝ) w) :
    (1 / 2 : ℝ) < ((collarTop U w δ₁ h₁ z).val.2 : ℝ) := by
  show 1 / 2 < 1 - (z.2 : ℝ) * δ₁ z.1
  have hmul : (z.2 : ℝ) * δ₁ z.1 ≤ w * δ₁ z.1 :=
    mul_le_mul_of_nonneg_right z.2.property.2 (h₁ z.1).1.le
  linarith [(h₁ z.1).2]

theorem collarBottom_top_disjoint {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    Disjoint (range (collarBottom U w δ₀ h₀)) (range (collarTop U w δ₁ h₁)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨z', h⟩
  have hlt := collarBottom_snd_lt_half U h₀ z
  have hgt := half_lt_collarTop_snd U h₁ z'
  rw [← h] at hlt; linarith

theorem range_collarFun_eq_union {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    range (collarFun U w δ₀ δ₁ h₀ h₁) =
      range (collarBottom U w δ₀ h₀) ∪ range (collarTop U w δ₁ h₁) := by
  ext z; constructor
  · rintro ⟨⟨p | u, a⟩, rfl⟩
    · exact Or.inl ⟨(p, a), rfl⟩
    · exact Or.inr ⟨(u, a), rfl⟩
  · rintro (⟨⟨p, a⟩, rfl⟩ | ⟨⟨u, a⟩, rfl⟩)
    · exact ⟨(Sum.inl p, a), rfl⟩
    · exact ⟨(Sum.inr u, a), rfl⟩

theorem collarFun_base_bottom {w : ℝ} (hw : 0 ≤ w) {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) (p : P) :
    collarFun U w δ₀ δ₁ h₀ h₁ (Sum.inl p, ⟨0, le_rfl, hw⟩) = bottom (U : Set P) p :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (by change (0 : ℝ) * δ₀ p = 0; ring)))

theorem collarFun_base_top {w : ℝ} (hw : 0 ≤ w) {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) (u : U) :
    collarFun U w δ₀ δ₁ h₀ h₁ (Sum.inr u, ⟨0, le_rfl, hw⟩) = top (U : Set P) u :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (by change 1 - (0 : ℝ) * δ₁ u = 1; ring)))

theorem collarFun_range_mem_U_of_half_lt {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    {h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2}
    {h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2}
    {z : W U} (hz : z ∈ range (collarFun U w δ₀ δ₁ h₀ h₁))
    (ht : ¬ ((z.val.2 : ℝ) < 1 / 2)) : z.val.1 ∈ U := by
  obtain ⟨⟨p | u, a⟩, rfl⟩ := hz
  · exact absurd (collarBottom_snd_lt_half U h₀ (p, a)) ht
  · exact u.property

/-- Explicit inverse on the range of `collarFun`. -/
def collarInv {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (z : range (collarFun U w δ₀ δ₁ h₀ h₁)) : (P ⊕ U) × Set.Icc (0 : ℝ) w :=
  if ht : ((z.val.val.2 : ℝ) < 1 / 2) then
    (Sum.inl z.val.val.1, ⟨(z.val.val.2 : ℝ) / δ₀ z.val.val.1, by
      obtain ⟨⟨p | u, a⟩, hm⟩ := z.property
      · have hp : z.val.val.1 = p := congrArg (fun q : W U => q.val.1) hm.symm
        have ht' : (z.val.val.2 : ℝ) = (a : ℝ) * δ₀ p :=
          congrArg (fun q : W U => (q.val.2 : ℝ)) hm.symm
        rw [hp, ht', mul_div_cancel_right₀ _ (h₀ p).1.ne']; exact a.property
      · have hgt := half_lt_collarTop_snd U h₁ (u, a)
        change collarTop U w δ₁ h₁ (u, a) = z.val at hm; rw [hm] at hgt; linarith⟩)
  else
    let u : U := ⟨z.val.val.1, collarFun_range_mem_U_of_half_lt U z.property ht⟩
    (Sum.inr u, ⟨(1 - (z.val.val.2 : ℝ)) / δ₁ u, by
      obtain ⟨⟨p | u', a⟩, hm⟩ := z.property
      · have hlt := collarBottom_snd_lt_half U h₀ (p, a)
        change collarBottom U w δ₀ h₀ (p, a) = z.val at hm; rw [hm] at hlt; exact absurd hlt ht
      · have hu' : u = u' := Subtype.ext (congrArg (fun q : W U => q.val.1) hm.symm)
        have ht' : (z.val.val.2 : ℝ) = 1 - (a : ℝ) * δ₁ u' :=
          congrArg (fun q : W U => (q.val.2 : ℝ)) hm.symm
        rw [hu', ht', sub_sub_cancel, mul_div_cancel_right₀ _ (h₁ u').1.ne']; exact a.property⟩)

theorem collarInv_left_inv {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (q : (P ⊕ U) × Set.Icc (0 : ℝ) w) :
    collarInv U h₀ h₁ ⟨collarFun U w δ₀ δ₁ h₀ h₁ q, mem_range_self q⟩ = q := by
  rcases q with ⟨p | u, a⟩
  · have hlt := collarBottom_snd_lt_half U h₀ (p, a)
    dsimp only [collarInv, collarFun]; rw [dite_eq_left hlt]
    refine Prod.ext rfl (Subtype.ext ?_)
    show ((a : ℝ) * δ₀ p) / δ₀ p = (a : ℝ)
    exact mul_div_cancel_right₀ _ (h₀ p).1.ne'
  · have hgt := half_lt_collarTop_snd U h₁ (u, a)
    have hnot : ¬ ((collarTop U w δ₁ h₁ (u, a)).val.2 : ℝ) < 1 / 2 := by linarith
    dsimp only [collarInv, collarFun]; rw [dite_eq_right hnot]
    refine Prod.ext (congrArg Sum.inr (Subtype.ext rfl)) (Subtype.ext ?_)
    show (1 - (1 - (a : ℝ) * δ₁ u)) / δ₁ u = (a : ℝ)
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ (h₁ u).1.ne']

theorem collarInv_right_inv {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2)
    (z : range (collarFun U w δ₀ δ₁ h₀ h₁)) :
    (⟨collarFun U w δ₀ δ₁ h₀ h₁ (collarInv U h₀ h₁ z), mem_range_self _⟩ :
      range (collarFun U w δ₀ δ₁ h₀ h₁)) = z := by
  obtain ⟨q, hq⟩ := z.property
  have hz : z = ⟨collarFun U w δ₀ δ₁ h₀ h₁ q, mem_range_self q⟩ := Subtype.ext hq.symm
  rw [hz, collarInv_left_inv]

theorem continuous_collarInv {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    Continuous (collarInv U h₀ h₁) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hemb : Topology.IsInducing
      (fun q : (P ⊕ U) × Set.Icc (0 : ℝ) w => (q.1, (q.2 : ℝ))) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  rw [hemb.continuousAt_iff]
  by_cases ht : ((z.val.val.2 : ℝ) < 1 / 2)
  · let V₀ : Set (range (collarFun U w δ₀ δ₁ h₀ h₁)) := {y | ((y.val.val.2 : ℝ) < 1 / 2)}
    have hV₀ : IsOpen V₀ := isOpen_Iio.preimage (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
    have h1 : Continuous (fun y : range (collarFun U w δ₀ δ₁ h₀ h₁) => y.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : Continuous (fun y : range (collarFun U w δ₀ δ₁ h₀ h₁) => (y.val.val.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hcont : ContinuousAt (fun y : range (collarFun U w δ₀ δ₁ h₀ h₁) =>
        (Sum.inl y.val.val.1, (y.val.val.2 : ℝ) / δ₀ y.val.val.1) :
        range (collarFun U w δ₀ δ₁ h₀ h₁) → (P ⊕ U) × ℝ) z :=
      ((continuous_inl.comp h1).prodMk
        (h2.div (hδ₀.comp h1) fun y => (h₀ y.val.val.1).1.ne')).continuousAt
    refine hcont.congr ?_
    filter_upwards [hV₀.mem_nhds ht] with y hy
    have hy' : (y.val.val.2 : ℝ) < 1 / 2 := hy
    dsimp only [Function.comp_apply, collarInv]
    rw [dite_eq_left hy']
  · let V₁ : Set (range (collarFun U w δ₀ δ₁ h₀ h₁)) := {y | (1 / 2 : ℝ) < (y.val.val.2 : ℝ)}
    have hV₁ : IsOpen V₁ := isOpen_Ioi.preimage (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
    have hzV₁ : z ∈ V₁ := by
      show (1 / 2 : ℝ) < (z.val.val.2 : ℝ)
      obtain ⟨⟨p | u, a⟩, hm⟩ := z.property
      · exact absurd (hm ▸ collarBottom_snd_lt_half U h₀ (p, a)) ht
      · rw [← hm]; exact half_lt_collarTop_snd U h₁ (u, a)
    have hmemU : ∀ y : V₁, y.val.val.val.1 ∈ U := fun y => by
      have hy : (1 / 2 : ℝ) < (y.val.val.val.2 : ℝ) := y.property
      exact collarFun_range_mem_U_of_half_lt U y.val.property (by linarith)
    let gU : V₁ → U := fun y => ⟨y.val.val.val.1, hmemU y⟩
    have hgU : Continuous gU :=
      (continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
    have hgt : Continuous (fun y : V₁ => (y.val.val.val.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
    let g₁ : V₁ → (P ⊕ U) × ℝ := fun y =>
      (Sum.inr (gU y), (1 - (y.val.val.val.2 : ℝ)) / δ₁ (gU y))
    have hg₁ : Continuous g₁ := (continuous_inr.comp hgU).prodMk
      ((continuous_const.sub hgt).div (hδ₁.comp hgU) fun y => (h₁ (gU y)).1.ne')
    have hopen : IsOpenEmbedding (Subtype.val : V₁ → range (collarFun U w δ₀ δ₁ h₀ h₁)) :=
      hV₁.isOpenEmbedding_subtypeVal
    rw [← hopen.continuousAt_iff (x := ⟨z, hzV₁⟩)]
    refine hg₁.continuousAt.congr ?_
    filter_upwards with y
    have hy : (1 / 2 : ℝ) < (y.val.val.val.2 : ℝ) := y.property
    have hnot : ¬ ((y.val.val.val.2 : ℝ) < 1 / 2) := by linarith
    dsimp only [Function.comp_apply, g₁, gU, collarInv]
    rw [dite_eq_right hnot]

theorem isEmbedding_collarFun {w : ℝ} {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ w * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ w * δ₁ u < 1 / 2) :
    IsEmbedding (collarFun U w δ₀ δ₁ h₀ h₁) := by
  let e : (P ⊕ U) × Set.Icc (0 : ℝ) w ≃ₜ range (collarFun U w δ₀ δ₁ h₀ h₁) :=
    { toFun := fun q => ⟨collarFun U w δ₀ δ₁ h₀ h₁ q, mem_range_self q⟩
      invFun := collarInv U h₀ h₁
      left_inv := collarInv_left_inv U h₀ h₁
      right_inv := collarInv_right_inv U h₀ h₁
      continuous_toFun := (continuous_collarFun U hδ₀ hδ₁ h₀ h₁).subtype_mk _
      continuous_invFun := continuous_collarInv U hδ₀ hδ₁ h₀ h₁ }
  exact IsEmbedding.subtypeVal.comp e.isEmbedding

/-- Variable-width `BoundaryCollar U` of width two. -/
def variableBoundaryCollar {δ₀ : P → ℝ} {δ₁ : U → ℝ}
    (hδ₀ : Continuous δ₀) (hδ₁ : Continuous δ₁)
    (h₀ : ∀ p, 0 < δ₀ p ∧ 2 * δ₀ p < 1 / 2)
    (h₁ : ∀ u, 0 < δ₁ u ∧ 2 * δ₁ u < 1 / 2) :
    BoundaryCollar U where
  map := collarCMap U hδ₀ hδ₁ h₀ h₁
  embedding := isEmbedding_collarFun U hδ₀ hδ₁ h₀ h₁
  base_bottom := collarFun_base_bottom U (by norm_num) h₀ h₁
  base_top := collarFun_base_top U (by norm_num) h₀ h₁

/-- Unconditional `BoundaryCollar U` on any topological space `P` and open cap `U : Opens P`. -/
def cappedBoundaryCollar : BoundaryCollar U :=
  variableBoundaryCollar U (δ₀ := fun _ => (1 / 8 : ℝ)) (δ₁ := fun _ => (1 / 8 : ℝ))
    continuous_const continuous_const
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => ⟨by norm_num, by norm_num⟩)

theorem exists_cappedBoundaryCollar : Nonempty (BoundaryCollar U) :=
  ⟨cappedBoundaryCollar U⟩

end Poincare4D.A2G
