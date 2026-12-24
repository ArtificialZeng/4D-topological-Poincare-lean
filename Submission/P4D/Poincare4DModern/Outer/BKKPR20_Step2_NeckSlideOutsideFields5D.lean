import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckSlideOutside5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Field-based outside locality, for witnesses of regular upper-half
operations already abstracted by exact existential output equations. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

section
variable {W_hi M M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

lemma step2Outside_of_eqFields (H B : RegularUpper3Half5D W_hi M M₁ κ)
    (S : Set κ) (U : Set M)
    (hbot : B.hi.botEmb = H.hi.botEmb)
    (hH3 : ∀ j, B.hi.H3 j = H.hi.H3 j)
    (hCol : ∀ m₁ (s : unitInterval), (B.hi.collarHiHomeo.symm (m₁,s)).1 =
      (H.hi.collarHiHomeo.symm (m₁,s)).1) :
    Step2UpperOutsideLocality S U H B := by
  refine ⟨hbot,?_⟩
  intro m₁ hSeam _
  exact ⟨hCol m₁,fun j hj => by rw [hCol m₁ 0,hH3 j]; exact hSeam j hj⟩

lemma step2Outside_shrink_of_fields (H B : RegularUpper3Half5D W_hi M M₁ κ)
    (T S : Set κ) (hTS : T ⊆ S) (U : Set M)
    (hTube : ∀ k ∈ S, range (H.hiTube k) ⊆ U)
    (hbot : B.hi.botEmb = H.hi.botEmb)
    (hBelt : B.hiBelt3 = H.hiBelt3)
    (hCol : ∀ m₁ (s : unitInterval), m₁ ∉ (⋃ j ∈ T, U_top H j) →
      (B.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) :
    Step2UpperOutsideLocality S U H B := by
  refine ⟨hbot,?_⟩
  intro m₁ hSeam hBot
  have hOut : m₁ ∉ ⋃ j ∈ T, U_top H j := by
    intro hm
    rcases mem_iUnion₂.mp hm with ⟨j,hj,hjU⟩
    rcases collarZero_mem_of_mem_U_top H j hjU with h | ⟨m,hm,hEq⟩
    · exact hSeam j (hTS hj) h
    · exact hBot m (hTube j (hTS hj) hm) hEq
  refine ⟨fun s => hCol m₁ s hOut,?_⟩
  intro k hk
  exact step2_upperSeam_nonmem_of_belt_eq H B k m₁ (congrFun hBelt k) (hSeam k hk)

lemma step2Outside_slide_of_fields (H B : RegularUpper3Half5D W_hi M M₁ κ)
    (S : Set κ) (U : Set M) (a b : κ) (ha : a ∈ S) (hb : b ∈ S)
    (hTube : range (H.hiTube a) ⊆ U)
    (Ψ₁ Ψ₂ : GlobalIsotopy (UpperHalfPeeledSlice H {a}))
    (hFix₁ : ∀ (t : unitInterval) (x : UpperHalfPeeledSlice H {a}),
      x.1 ∉ H.hi.botEmb '' U → Ψ₁.homeo t x = x)
    (hFix₂ : ∀ (t : unitInterval) (x : UpperHalfPeeledSlice H {a}),
      x.1 ∉ H.hi.botEmb '' U → x.1 ∉ H.hi.H3 b → Ψ₂.homeo t x = x)
    (hbot : B.hi.botEmb = H.hi.botEmb)
    (hBelt : B.hiBelt3 a = H.hiBelt3 a)
    (hH3 : ∀ k, k ≠ a → B.hi.H3 k = H.hi.H3 k)
    (hCol : ∀ m₁ (hm₁ : m₁ ∈ (⋃ j ∈ ({a} : Set κ), U_top H j)ᶜ),
      (∀ t : unitInterval,
        (Ψ₁.trans Ψ₂).symm.homeo t
          ⟨(H.hi.collarHiHomeo.symm (m₁,0)).1, collarZero_mem_peeledSlice H {a} hm₁⟩ =
          ⟨(H.hi.collarHiHomeo.symm (m₁,0)).1, collarZero_mem_peeledSlice H {a} hm₁⟩) →
      ∀ s : unitInterval,
        (B.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) :
    Step2UpperOutsideLocality S U H B := by
  classical
  refine ⟨hbot,?_⟩
  intro m₁ hSeam hBot
  have hBot' : (H.hi.collarHiHomeo.symm (m₁,0)).1 ∉ H.hi.botEmb '' U :=
    fun ⟨m,hm,hEq⟩ => hBot m hm hEq
  have hOut : m₁ ∈ (⋃ j ∈ ({a} : Set κ), U_top H j)ᶜ := by
    intro hm
    rcases mem_iUnion₂.mp hm with ⟨j,hj,hjU⟩
    have hj' : j = a := Set.mem_singleton_iff.mp hj
    subst j
    rcases collarZero_mem_of_mem_U_top H a hjU with h | ⟨m,hm,hEq⟩
    · exact hSeam a ha h
    · exact hBot m (hTube hm) hEq
  let x : UpperHalfPeeledSlice H {a} := ⟨(H.hi.collarHiHomeo.symm (m₁,0)).1,
    collarZero_mem_peeledSlice H {a} hOut⟩
  have hFix : ∀ t : unitInterval, (Ψ₁.trans Ψ₂).symm.homeo t x = x := by
    intro t
    have hfwd : (Ψ₁.trans Ψ₂).homeo t x = x := by
      change Ψ₂.homeo t (Ψ₁.homeo t x) = x
      rw [hFix₁ t x hBot',hFix₂ t x hBot' (hSeam b hb)]
    change ((Ψ₁.trans Ψ₂).homeo t).symm x = x
    exact ((Ψ₁.trans Ψ₂).homeo t).injective (by rw [Homeomorph.apply_symm_apply,hfwd])
  have hCol' := hCol m₁ hOut hFix
  refine ⟨hCol',?_⟩
  intro k hk
  by_cases hka : k = a
  · subst k
    exact step2_upperSeam_nonmem_of_belt_eq H B a m₁ hBelt (hSeam a ha)
  · rw [hCol' 0,hH3 k hka]
    exact hSeam k hk

end

#print axioms step2Outside_of_eqFields
#print axioms step2Outside_shrink_of_fields
#print axioms step2Outside_slide_of_fields

end Poincare4DModern.Outer
