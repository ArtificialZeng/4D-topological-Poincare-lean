import Submission.P4D.Port436
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section

/-! Exact period-eight fibres of a cylinder with actual endpoint collars.
No topology, quotient injectivity, or desired fibre classification is assumed. -/

noncomputable section
set_option autoImplicit false

namespace CylinderOrbitFibers

open Set Function

abbrev Long := Icc (-4 : ℝ) 5
abbrev Short := Icc (-4 : ℝ) 4

variable {X : Type*}

def toLong (p : Short × X) : Long × X :=
  (⟨p.1, p.1.property.1, by linarith [p.1.property.2]⟩, p.2)

def raisePoint (p : Short × X) (hp : (p.1 : ℝ) ≤ -23 / 6) : Long × X :=
  (⟨(p.1 : ℝ) + 8, by constructor <;> linarith [p.1.property.1]⟩, p.2)

def top (x : X) : Short × X := (⟨4, by norm_num⟩, x)
def bottom (x : X) : Short × X := (⟨-4, by norm_num⟩, x)

private theorem endpoints_of_positive_orbit
    (h₁ : Long × X → ℝ × X) (h₂ : Short × X → ℝ × X)
    (hinj : Injective h₁)
    (hclose : ∀ p, |(h₂ p).1 - (p.1 : ℝ)| ≤ 1 / 24)
    (hupper : ∀ p, 23 / 6 ≤ (p.1 : ℝ) → h₂ p = h₁ (toLong p))
    (hlower : ∀ p (hp : (p.1 : ℝ) ≤ -23 / 6),
      h₂ p = ((h₁ (raisePoint p hp)).1 - 8, (h₁ (raisePoint p hp)).2))
    (p q : Short × X) (hnormal : (h₂ p).2 = (h₂ q).2)
    (hheight : (h₂ p).1 - (h₂ q).1 = 8) :
    ∃ x, p = top x ∧ q = bottom x := by
  have hc₁ := abs_le.mp (hclose p)
  have hc₂ := abs_le.mp (hclose q)
  have hp : 23 / 6 ≤ (p.1 : ℝ) := by linarith [q.1.property.1]
  have hq : (q.1 : ℝ) ≤ -23 / 6 := by linarith [p.1.property.2]
  rw [hupper p hp, hlower q hq] at hnormal hheight
  have heq : h₁ (toLong p) = h₁ (raisePoint q hq) :=
    Prod.ext (by linarith [hheight]) hnormal
  have hs := hinj heq
  have hfirst := congrArg (fun z : Long × X => (z.1 : ℝ)) hs
  have hsecond := congrArg Prod.snd hs
  change (p.1 : ℝ) = (q.1 : ℝ) + 8 at hfirst
  change p.2 = q.2 at hsecond
  have hpval : (p.1 : ℝ) = 4 := by linarith [p.1.property.2, q.1.property.1]
  have hqval : (q.1 : ℝ) = -4 := by linarith [p.1.property.2, q.1.property.1]
  refine ⟨p.2, ?_, ?_⟩
  · exact Prod.ext (Subtype.ext hpval) rfl
  · exact Prod.ext (Subtype.ext hqval) hsecond.symm

/-- Equal normal coordinates and an integral period-eight height difference
have only the literal original cylinder seam fibres. -/
theorem eq_or_endpoints_of_orbit
    (h₁ : Long × X → ℝ × X) (h₂ : Short × X → ℝ × X)
    (hinj₁ : Injective h₁) (hinj₂ : Injective h₂)
    (hclose : ∀ p, |(h₂ p).1 - (p.1 : ℝ)| ≤ 1 / 24)
    (hupper : ∀ p, 23 / 6 ≤ (p.1 : ℝ) → h₂ p = h₁ (toLong p))
    (hlower : ∀ p (hp : (p.1 : ℝ) ≤ -23 / 6),
      h₂ p = ((h₁ (raisePoint p hp)).1 - 8, (h₁ (raisePoint p hp)).2))
    (p q : Short × X) (k : ℤ) (hnormal : (h₂ p).2 = (h₂ q).2)
    (hheight : (h₂ p).1 - (h₂ q).1 = 8 * (k : ℝ)) :
    p = q ∨ (∃ x, p = top x ∧ q = bottom x) ∨
      (∃ x, p = bottom x ∧ q = top x) := by
  have hc₁ := abs_le.mp (hclose p)
  have hc₂ := abs_le.mp (hclose q)
  have hkl : (-2 : ℝ) < (k : ℝ) := by
    linarith [p.1.property.1, q.1.property.2]
  have hku : (k : ℝ) < 2 := by
    linarith [p.1.property.2, q.1.property.1]
  have hkl' : (-2 : ℤ) < k := by exact_mod_cast hkl
  have hku' : k < (2 : ℤ) := by exact_mod_cast hku
  have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl | rfl
  · right; right
    obtain ⟨x, hq, hp⟩ := endpoints_of_positive_orbit h₁ h₂ hinj₁ hclose
      hupper hlower q p hnormal.symm (by norm_num at hheight; linarith)
    exact ⟨x, hp, hq⟩
  · left
    apply hinj₂
    exact Prod.ext (by norm_num at hheight; linarith) hnormal
  · right; left
    apply endpoints_of_positive_orbit h₁ h₂ hinj₁ hclose hupper hlower p q hnormal
    simpa using hheight

/-- Conversely the entire two endpoint faces, with the same X parameter,
really do give the period-eight relation, not merely a pointwise seam at one basepoint. -/
theorem orbit_iff_eq_or_endpoints
    (h₁ : Long × X → ℝ × X) (h₂ : Short × X → ℝ × X)
    (hinj₁ : Injective h₁) (hinj₂ : Injective h₂)
    (hclose : ∀ p, |(h₂ p).1 - (p.1 : ℝ)| ≤ 1 / 24)
    (hupper : ∀ p, 23 / 6 ≤ (p.1 : ℝ) → h₂ p = h₁ (toLong p))
    (hlower : ∀ p (hp : (p.1 : ℝ) ≤ -23 / 6),
      h₂ p = ((h₁ (raisePoint p hp)).1 - 8, (h₁ (raisePoint p hp)).2))
    (p q : Short × X) :
    (∃ k : ℤ, (h₂ p).2 = (h₂ q).2 ∧
      (h₂ p).1 - (h₂ q).1 = 8 * (k : ℝ)) ↔
    p = q ∨ (∃ x, p = top x ∧ q = bottom x) ∨
      (∃ x, p = bottom x ∧ q = top x) := by
  constructor
  · rintro ⟨k, hn, hh⟩
    exact eq_or_endpoints_of_orbit h₁ h₂ hinj₁ hinj₂ hclose hupper hlower p q k hn hh
  · intro hpq
    have hend (x : X) : (h₂ (top x)).2 = (h₂ (bottom x)).2 ∧
        (h₂ (top x)).1 - (h₂ (bottom x)).1 = 8 := by
      have ht := hupper (top x) (by norm_num [top])
      have hb := hlower (bottom x) (by norm_num [bottom])
      have heq : toLong (top x) = raisePoint (bottom x) (by norm_num [bottom]) := by
        apply Prod.ext
        · apply Subtype.ext
          norm_num [toLong, top, raisePoint, bottom]
        · rfl
      rw [ht, hb, ← heq]
      exact ⟨rfl, by simp⟩
    rcases hpq with rfl | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact ⟨0, rfl, by simp⟩
    · exact ⟨1, (hend x).1, by simpa using (hend x).2⟩
    · exact ⟨-1, (hend x).1.symm, by norm_num; linarith [(hend x).2]⟩

end CylinderOrbitFibers
