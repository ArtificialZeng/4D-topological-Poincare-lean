import H2JProfile

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology

namespace Poincare4D.H2J
open H2F H2L

/-- A compact annulus around the ridge has strictly positive depth from
its common zero locus. This supplies the width, rather than assuming
that every sufficiently small box has the necessary support. -/
theorem small_profile_box {A : Type} [TopologicalSpace A] {d : A → ℝ × ℝ}
    (hd : Continuous d) {C K : Set A} (hC : IsCompact C)
    (hzero : ∀ x ∈ C, d x = (0,0) → x ∈ interior K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0:ℝ), ε ≤ δ ∧ ∀ x ∈ C, d x ∈ profileBox ε → x ∈ interior K := by
  let S := C \ interior K
  have hs : IsCompact S := hC.inter_right isOpen_interior.isClosed_compl
  let v := fun x => max |(d x).1| |(d x).2|
  have hvc : Continuous v := (continuous_fst.comp hd).abs.max (continuous_snd.comp hd).abs
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha,hm⟩ := hs.exists_isMinOn hn hvc.continuousOn
    have hv : 0 < v a := by
      by_contra! h
      have h₁ : |(d a).1| ≤ 0 := (le_max_left _ _).trans h
      have h₂ : |(d a).2| ≤ 0 := (le_max_right _ _).trans h
      have he : d a = (0,0) := Prod.ext (abs_eq_zero.1 (le_antisymm h₁ (abs_nonneg _)))
        (abs_eq_zero.1 (le_antisymm h₂ (abs_nonneg _)))
      exact ha.2 (hzero a ha.1 he)
    let ε := min δ (v a/2)
    refine ⟨ε,lt_min hδ (by positivity),min_le_left _ _,?_⟩
    intro x hx hpx
    by_contra hno
    have hlow : v a ≤ v x := hm (show x ∈ S from ⟨hx,hno⟩)
    have hhigh : v x < 2*ε := max_lt hpx.1 hpx.2
    have hε : ε ≤ v a/2 := min_le_right δ _
    linarith only [hlow,hhigh,hε]
  · refine ⟨δ,hδ,le_rfl,fun x hx _ => ?_⟩
    by_contra hno
    exact hn ⟨x,hx,hno⟩

section Gate
variable {A : Type} [TopologicalSpace A]

/-- Outside the chosen actual region the depth used for the displacement
is a constant beyond the box. Smoothness is used only inside the region. -/
def gatedDepth (ε : ℝ) (G : Set A) (d : A → ℝ × ℝ) (x : A) : ℝ × ℝ := by
  classical
  exact if x ∈ G then d x else (2*ε,2*ε)

theorem gatedDepth_inside {ε : ℝ} {G : Set A} {d : A → ℝ × ℝ} {x : A} (hx : x ∈ G) :
    gatedDepth ε G d x = d x := by simp [gatedDepth,hx]

theorem gatedDepth_box {ε : ℝ} (_hε : 0 < ε) {G : Set A} {d : A → ℝ × ℝ} {x : A} :
    gatedDepth ε G d x ∈ profileBox ε ↔ x ∈ G ∧ d x ∈ profileBox ε := by
  by_cases h : x ∈ G
  · rw [gatedDepth_inside h]
    exact iff_of_eq (by simp [h])
  · have hn : ¬ ((2*ε,2*ε) : ℝ × ℝ) ∈ profileBox ε := by
      intro hh
      have hl : |2*ε| < 2*ε := hh.1
      exact (not_lt_of_ge (le_abs_self _)) hl
    simp [gatedDepth,h,hn]

def localProfileFrom {ε : ℝ} (hε : 0 < ε) {G : Set A} {d : A → ℝ × ℝ}
    (Φ : ℝ × A → A) (h0 : ∀ x, Φ (0,x) = x) (hadd : ∀ s t (x : A), Φ (s+t,x) = Φ (s,Φ (t,x)))
    (hread : ∀ x ∈ G, d x ∈ profileBox ε → ∀ t, |t| ≤ ε/2 →
      Φ (t,x) ∈ G ∧ d (Φ (t,x)) = ((d x).1+t,(d x).2+t)) :
    CalibratedProfile ε (gatedDepth ε G d) where
  flow := Φ
  zero := h0
  add := hadd
  read := fun x hx t ht => by
    have h := (gatedDepth_box hε).1 hx
    have he := hread x h.1 h.2 t ht
    rw [gatedDepth_inside h.1,gatedDepth_inside he.1,he.2]

theorem gatedProfile_fixed {ε : ℝ} (hε : 0 < ε) {G : Set A} {d : A → ℝ × ℝ}
    (F : CalibratedProfile ε (gatedDepth ε G d)) (t : unitInterval) {x : A} (hx : x ∉ G) :
    F.move (t,x) = x := F.move_fixed t (profile_zero_off_box hε (fun h => hx ((gatedDepth_box hε).1 h).1))

theorem gatedProfile_germ {ε : ℝ} (hε : 0 < ε) {G C : Set A} {d : A → ℝ × ℝ}
    (F : CalibratedProfile ε (gatedDepth ε G d))
    (hC : ∀ x ∈ G, x ∈ C ↔ 0 ≤ (d x).1 ∧ 0 ≤ (d x).2) :
    ((fun x => F.move (1,x)) '' C) ∩ G = {x | 0 ≤ chamfer ε (d x)} ∩ G := by
  rw [F.image_local hε (G := G) (fun x hx => profile_zero_off_box hε
    (fun h => hx ((gatedDepth_box hε).1 h).1)) (fun x hx => by rw [gatedDepth_inside hx]; exact hC x hx)]
  ext x
  constructor
  · intro h
    have hh : 0 ≤ chamfer ε (gatedDepth ε G d x) := h.1
    rw [gatedDepth_inside h.2] at hh
    exact ⟨hh,h.2⟩
  · intro h
    refine ⟨?_,h.2⟩
    change 0 ≤ chamfer ε (gatedDepth ε G d x)
    rw [gatedDepth_inside h.2]
    exact h.1

end Gate
end Poincare4D.H2J
