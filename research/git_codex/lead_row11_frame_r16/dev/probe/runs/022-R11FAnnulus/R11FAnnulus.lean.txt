import R11FGeometry

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology
open scoped ContinuousMap unitInterval

/-- A root is a genuine simple loop with parametrized source equal to the entire
root circle. The repeated endpoint is the only permitted repetition. -/
structure RootRead (r : ℝ) where
  positive : 0 < r
  root : C(unitInterval, ℂ)
  norm_root : ∀ t, ‖root t‖ = r
  covers : ∀ z : ℂ, ‖z‖ = r → ∃ t, root t = z
  closed : root 0 = root 1
  simple : InjOn root {t : unitInterval | t.val < 1}

def annulus (r : ℝ) : Set ℂ :=
  {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * r}

def RootRead.radial {r : ℝ} (a : RootRead r) (st : unitInterval × unitInterval) : ℂ :=
  (1 + (st.1.val : ℂ)) * a.root st.2

theorem RootRead.radial_norm {r : ℝ} (a : RootRead r) (st : unitInterval × unitInterval) :
    ‖a.radial st‖ = (1 + st.1.val) * r := by
  have hn : 0 ≤ 1 + st.1.val := by linarith [st.1.property.1]
  have hc : (1 + (st.1.val : ℂ)) = (((1 + st.1.val) : ℝ) : ℂ) := by simp
  rw [RootRead.radial, norm_mul, a.norm_root, hc, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hn]

def RootRead.annulusMap {r : ℝ} (a : RootRead r) : C(unitInterval × unitInterval, annulus r) :=
  ⟨fun st => ⟨a.radial st, by
    change r ≤ ‖a.radial st‖ ∧ ‖a.radial st‖ ≤ 2 * r
    rw [a.radial_norm]
    constructor <;> nlinarith [st.1.property.1, st.1.property.2, a.positive]⟩,
    ((continuous_const.add
      (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul
      (a.root.continuous.comp continuous_snd)).subtype_mk _⟩

theorem RootRead.annulusMap_surjective {r : ℝ} (a : RootRead r) :
    Surjective a.annulusMap := by
  intro z
  have h1 : r ≤ ‖z.val‖ := z.property.1
  have h2 : ‖z.val‖ ≤ 2 * r := z.property.2
  have hz : 0 < ‖z.val‖ := a.positive.trans_le h1
  let v : ℂ := ((r / ‖z.val‖ : ℝ) : ℂ) * z.val
  have hv : ‖v‖ = r := by
    rw [show v = ((r / ‖z.val‖ : ℝ) : ℂ) * z.val from rfl, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (div_pos a.positive hz)]
    field_simp
  obtain ⟨t,ht⟩ := a.covers v hv
  let s : unitInterval := ⟨‖z.val‖ / r - 1, by
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ a.positive).2 (by simpa using h1))
    · apply sub_le_iff_le_add.2
      exact (div_le_iff₀ a.positive).2 (by norm_num; exact h2)⟩
  refine ⟨(s,t), Subtype.ext ?_⟩
  change (1 + (s.val : ℂ)) * a.root t = z.val
  rw [ht]
  change (1 + ((‖z.val‖ / r - 1 : ℝ) : ℂ)) * (((r / ‖z.val‖ : ℝ) : ℂ) * z.val) = z.val
  push_cast
  have hzc : (‖z.val‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast a.positive.ne'
  field_simp
  ring

private def turn (t : unitInterval) : unitInterval := if t = 1 then 0 else t

private theorem turn_lt_one (t : unitInterval) : (turn t).val < 1 := by
  by_cases ht : t = 1
  · simp [turn,ht]
  · rw [turn,ite_eq_right ht]
    apply lt_of_le_of_ne t.property.2
    exact fun h => ht (Subtype.ext h)

private theorem root_turn {r : ℝ} (a : RootRead r) (t : unitInterval) :
    a.root (turn t) = a.root t := by
  by_cases ht : t = 1
  · rw [turn,ite_eq_left ht,ht]
    exact a.closed
  · rw [turn,ite_eq_right ht]

theorem RootRead.annulusMap_factors {r : ℝ} (a : RootRead r) {S : Type} [TopologicalSpace S]
    (H : C(unitInterval × unitInterval,S)) (hH : ∀ s, H (s,0) = H (s,1)) :
    FactorsThrough H a.annulusMap := by
  intro x y hxy
  have he : a.radial x = a.radial y := congrArg (fun z : annulus r => z.val) hxy
  have hn := congrArg norm he
  rw [a.radial_norm,a.radial_norm] at hn
  have hs : x.1 = y.1 := Subtype.ext (by
    have hpos := a.positive
    nlinarith)
  have hnz : (1 + (x.1.val : ℂ)) ≠ 0 := by
    have hp : 0 < 1 + x.1.val := by linarith [x.1.property.1]
    exact_mod_cast hp.ne'
  rw [RootRead.radial,RootRead.radial,← hs] at he
  have hv : a.root x.2 = a.root y.2 := mul_left_cancel₀ hnz he
  have ht : turn x.2 = turn y.2 := a.simple (turn_lt_one _) (turn_lt_one _) (by
    rw [root_turn,root_turn,hv])
  have hg (s t : unitInterval) : H (s,turn t) = H (s,t) := by
    by_cases ht : t = 1
    · rw [turn,ite_eq_left ht,ht,hH]
    · rw [turn,ite_eq_right ht]
  calc
    H x = H (x.1,turn x.2) := (hg _ _).symm
    _ = H (y.1,turn y.2) := by rw [hs,ht]
    _ = H y := hg _ _

/-- Closed-quotient descent of the original shadow square. -/
def RootRead.shadowOnAnnulus {r : ℝ} (a : RootRead r) {S : Type} [TopologicalSpace S]
    (H : C(unitInterval × unitInterval,S)) (hH : ∀ s, H (s,0) = H (s,1)) : C(annulus r,S) :=
  let hq := a.annulusMap.continuous.isClosedMap.isQuotientMap a.annulusMap.continuous a.annulusMap_surjective
  hq.lift H (a.annulusMap_factors H hH)

theorem RootRead.shadowOnAnnulus_eq {r : ℝ} (a : RootRead r) {S : Type} [TopologicalSpace S]
    (H : C(unitInterval × unitInterval,S)) (hH : ∀ s, H (s,0) = H (s,1))
    (st : unitInterval × unitInterval) :
    a.shadowOnAnnulus H hH (a.annulusMap st) = H st := by
  let hq := a.annulusMap.continuous.isClosedMap.isQuotientMap a.annulusMap.continuous a.annulusMap_surjective
  exact congrArg (fun f : C(unitInterval × unitInterval,S) => f st)
    (hq.lift_comp H (a.annulusMap_factors H hH))

theorem RootRead.shadowOnAnnulus_injective {r : ℝ} (a : RootRead r)
    {S : Type} [TopologicalSpace S] (H : C(unitInterval × unitInterval,S))
    (hH : ∀ s, H (s,0) = H (s,1))
    (hI : InjOn H {st : unitInterval × unitInterval | st.2.val < 1}) :
    Injective (a.shadowOnAnnulus H hH) := by
  intro x y h
  obtain ⟨st,rfl⟩ := a.annulusMap_surjective x
  obtain ⟨uv,rfl⟩ := a.annulusMap_surjective y
  have hturn (z : unitInterval × unitInterval) :
      a.annulusMap (z.1,turn z.2) = a.annulusMap z := by
    apply Subtype.ext
    change (1 + (z.1.val : ℂ)) * a.root (turn z.2) = (1 + (z.1.val : ℂ)) * a.root z.2
    rw [root_turn]
  rw [← hturn st, ← hturn uv, a.shadowOnAnnulus_eq, a.shadowOnAnnulus_eq] at h
  exact (hturn st).symm.trans ((congrArg a.annulusMap (hI (turn_lt_one _) (turn_lt_one _) h)).trans
    (hturn uv))

end Poincare4D.R11F
