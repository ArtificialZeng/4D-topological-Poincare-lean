import RevH6Check
import Mathlib.Topology.Piecewise
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
namespace Poincare4D.Section10H6

/-- Extension by zero from a closed attaching region. -/
def lensHeight {X : Type*} [TopologicalSpace X] (E : Set X) (τ : C(E,ℝ)) (x : X) : ℝ := by
  classical
  exact if hx : x ∈ E then τ ⟨x,hx⟩ else 0

theorem lensHeight_continuous {X : Type*} [TopologicalSpace X] {E : Set X}
    (hE : IsClosed E) (τ : C(E,ℝ)) (hτ : ∀ x : E, x.val ∈ frontier E → τ x = 0) :
    Continuous (lensHeight E τ) := by
  classical
  have hin : ContinuousOn (lensHeight E τ) E := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : E => lensHeight E τ x.val)
    have heq : (fun x : E => lensHeight E τ x.val) = τ := by
      funext x
      unfold lensHeight
      rw [dite_eq_left x.property]
    rw [heq]
    exact τ.continuous
  have hout : ContinuousOn (lensHeight E τ) (closure Eᶜ) := by
    have hz : ContinuousOn (fun _ : X => (0 : ℝ)) (closure Eᶜ) := continuousOn_const
    apply hz.congr
    intro x hx
    by_cases he : x ∈ E
    · unfold lensHeight
      rw [dite_eq_left he]
      exact hτ ⟨x,he⟩ (by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure he,hx⟩)
    · unfold lensHeight
      rw [dite_eq_right he]
  have hc : ContinuousOn (lensHeight E τ) (E ∪ closure Eᶜ) :=
    hin.union_of_isClosed hout hE isClosed_closure
  have hu : E ∪ closure Eᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ E
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  rw [hu] at hc
  exact continuousOn_univ.1 hc

/-- A collar with the nonnegative lens height added to its upper end. -/
abbrev LensCollar {X : Type*} [TopologicalSpace X] (h : X → ℝ) :=
  {p : X × ℝ // 0 ≤ p.2 ∧ p.2 ≤ 1 + h p.1}

/-- Fibrewise affine absorption of all lenses. -/
def lensRescale {X : Type*} [TopologicalSpace X] (h : X → ℝ) (hc : Continuous h)
    (hn : ∀ x, 0 ≤ h x) : LensCollar h ≃ₜ X × unitInterval where
  toFun p := (p.val.1, ⟨p.val.2 / (1 + h p.val.1),
    div_nonneg p.property.1 (by linarith [hn p.val.1]),
    (div_le_one (by linarith [hn p.val.1])).2 p.property.2⟩)
  invFun p := ⟨(p.1,(p.2 : ℝ) * (1 + h p.1)),
    mul_nonneg p.2.property.1 (by linarith [hn p.1]),
    by nlinarith [p.2.property.2,hn p.1]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact div_mul_cancel₀ _ (by linarith [hn p.val.1])
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact mul_div_cancel_right₀ _ (by linarith [hn p.1])
  continuous_toFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact (continuous_snd.comp continuous_subtype_val).div
      (continuous_const.add (hc.comp (continuous_fst.comp continuous_subtype_val)))
      (fun p => by linarith [hn p.val.1])
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.add (hc.comp continuous_fst)))

theorem lensRescale_lower {X : Type*} [TopologicalSpace X] (h : X → ℝ) (hc : Continuous h)
    (hn : ∀ x, 0 ≤ h x) (x : X) :
    lensRescale h hc hn ⟨(x,0),le_rfl,by linarith [hn x]⟩ = (x,0) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact zero_div _

theorem lensRescale_top_iff {X : Type*} [TopologicalSpace X] (h : X → ℝ)
    (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) (p : LensCollar h) :
    (lensRescale h hc hn p).2 = 1 ↔ p.val.2 = 1 + h p.val.1 := by
  change (⟨p.val.2 / (1 + h p.val.1),_⟩ : unitInterval) = 1 ↔ _
  rw [Subtype.ext_iff]
  exact (div_eq_one_iff_eq (by linarith [hn p.val.1]))

theorem lensRescale_off {X : Type*} [TopologicalSpace X] (h : X → ℝ)
    (hc : Continuous h) (hn : ∀ x, 0 ≤ h x) (p : LensCollar h) (hp : h p.val.1 = 0) :
    ((lensRescale h hc hn p).1,((lensRescale h hc hn p).2 : ℝ)) = p.val := by
  apply Prod.ext
  · rfl
  · change p.val.2 / (1 + h p.val.1) = p.val.2
    rw [hp,add_zero,div_one]

section Family
variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
variable (E : ι → Set X) (τ : ∀ i, C(E i,ℝ))

/-- The finite family of heights, extended by zero and added on disjoint supports. -/
def lensesHeight (x : X) : ℝ := ∑ i, lensHeight (E i) (τ i) x

theorem lensesHeight_continuous (hE : ∀ i, IsClosed (E i))
    (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0) :
    Continuous (lensesHeight E τ) :=
  continuous_finsetSum _ (fun i _ => lensHeight_continuous (hE i) (τ i) (hz i))

theorem lensesHeight_nonneg (hn : ∀ i x, 0 ≤ τ i x) (x : X) :
    0 ≤ lensesHeight E τ x := by
  classical
  apply Finset.sum_nonneg
  intro i _
  unfold lensHeight
  split_ifs
  · exact hn i _
  · exact le_rfl

theorem lensesHeight_off (x : X) (hx : ∀ i, x ∉ E i) : lensesHeight E τ x = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  exact dite_eq_right (hx i)

theorem lensesHeight_on (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (i : ι) (x : E i) : lensesHeight E τ x.val = τ i x := by
  classical
  unfold lensesHeight
  rw [Finset.sum_eq_single i]
  · exact dite_eq_left x.property
  · intro j _ hji
    have hnot : x.val ∉ E j := fun hx => Set.disjoint_left.1 (hd hji) hx x.property
    exact dite_eq_right hnot
  · simp

/-- The union of the old collar and the attached lenses, in collar coordinates. -/
def lensesUnion : Set (X × ℝ) := {p | (0 ≤ p.2 ∧ p.2 ≤ 1) ∨
  ∃ i, ∃ hx : p.1 ∈ E i, 1 ≤ p.2 ∧ p.2 ≤ 1 + τ i ⟨p.1,hx⟩}

theorem lensesUnion_eq (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hn : ∀ i x, 0 ≤ τ i x) :
    lensesUnion E τ = {p | 0 ≤ p.2 ∧ p.2 ≤ 1 + lensesHeight E τ p.1} := by
  ext p
  constructor
  · rintro (⟨h0,h1⟩ | ⟨i,hx,h1,h2⟩)
    · exact ⟨h0,by linarith [lensesHeight_nonneg E τ hn p.1]⟩
    · exact ⟨by linarith,by rwa [lensesHeight_on E τ hd i ⟨p.1,hx⟩]⟩
  · rintro ⟨h0,h1⟩
    by_cases ht : p.2 ≤ 1
    · exact Or.inl ⟨h0,ht⟩
    · right
      by_cases hx : ∃ i, p.1 ∈ E i
      · obtain ⟨i,hx⟩ := hx
        exact ⟨i,hx,le_of_not_ge ht,by rwa [← lensesHeight_on E τ hd i ⟨p.1,hx⟩]⟩
      · have hoff : ∀ i, p.1 ∉ E i := by simpa only [not_exists] using hx
        rw [lensesHeight_off E τ p.1 hoff] at h1
        exact (ht (by simpa using h1)).elim

/-- C4: absorb the finite disjoint lenses by the affine rescaling. -/
def absorbLenses (hE : ∀ i, IsClosed (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    (hn : ∀ i x, 0 ≤ τ i x)
    (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0) :
    lensesUnion E τ ≃ₜ X × unitInterval :=
  (Homeomorph.setCongr (lensesUnion_eq E τ hd hn)).trans
    (lensRescale (lensesHeight E τ) (lensesHeight_continuous E τ hE hz)
      (lensesHeight_nonneg E τ hn))

theorem absorbLenses_lower (hE : ∀ i, IsClosed (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) (hn : ∀ i x, 0 ≤ τ i x)
    (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0) (x : X) :
    absorbLenses E τ hE hd hn hz ⟨(x,0),Or.inl ⟨le_rfl,zero_le_one⟩⟩ = (x,0) :=
  lensRescale_lower (lensesHeight E τ) (lensesHeight_continuous E τ hE hz)
    (lensesHeight_nonneg E τ hn) x

theorem absorbLenses_top_iff (hE : ∀ i, IsClosed (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) (hn : ∀ i x, 0 ≤ τ i x)
    (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0) (p : lensesUnion E τ) :
    (absorbLenses E τ hE hd hn hz p).2 = 1 ↔ p.val.2 = 1 + lensesHeight E τ p.val.1 :=
  lensRescale_top_iff (lensesHeight E τ) (lensesHeight_continuous E τ hE hz)
    (lensesHeight_nonneg E τ hn) ((Homeomorph.setCongr (lensesUnion_eq E τ hd hn)) p)

/-- Off the attaching regions every collar line is fixed, including all side lines. -/
theorem absorbLenses_off (hE : ∀ i, IsClosed (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) (hn : ∀ i x, 0 ≤ τ i x)
    (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0) (p : lensesUnion E τ)
    (hp : ∀ i, p.val.1 ∉ E i) :
    ((absorbLenses E τ hE hd hn hz p).1,((absorbLenses E τ hE hd hn hz p).2 : ℝ)) = p.val :=
  lensRescale_off (lensesHeight E τ) (lensesHeight_continuous E τ hE hz)
    (lensesHeight_nonneg E τ hn) ((Homeomorph.setCongr (lensesUnion_eq E τ hd hn)) p)
    (lensesHeight_off E τ p.val.1 hp)

/-- Transport C4 back to the range of any specified embedded base collar. -/
def absorbLensesToBase {Y : Type*} [TopologicalSpace Y]
    (hE : ∀ i, IsClosed (E i))
    (hd : Pairwise (fun i j => Disjoint (E i) (E j))) (hn : ∀ i x, 0 ≤ τ i x)
    (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0)
    (b : X × unitInterval → Y) (hb : IsEmbedding b) : lensesUnion E τ ≃ₜ range b :=
  (absorbLenses E τ hE hd hn hz).trans hb.toHomeomorph
end Family
end Poincare4D.Section10H6
