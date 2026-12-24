import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SeamLocality5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLiftEndpoint5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Outside locality of the individual actual upper-half operations. These
lemmas compose without reducing the nested geometric half constructions. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

section Outside
variable {W_hi M M₁ κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Outside a chosen middle block and all its original handle seams, the
entire collar is preserved and no new seam of that block appears. -/
structure Step2UpperOutsideLocality (S : Set κ) (U : Set M)
    (A B : RegularUpper3Half5D W_hi M M₁ κ) : Prop where
  bot : B.hi.botEmb = A.hi.botEmb
  outside : ∀ (m₁ : M₁),
    (∀ k ∈ S, (A.hi.collarHiHomeo.symm (m₁,0)).1 ∉ A.hi.H3 k) →
    (∀ m ∈ U, A.hi.botEmb m ≠ (A.hi.collarHiHomeo.symm (m₁,0)).1) →
    (∀ s : unitInterval, (B.hi.collarHiHomeo.symm (m₁,s)).1 =
      (A.hi.collarHiHomeo.symm (m₁,s)).1) ∧
    (∀ k ∈ S, (B.hi.collarHiHomeo.symm (m₁,0)).1 ∉ B.hi.H3 k)

lemma Step2UpperOutsideLocality.trans {S : Set κ} {U : Set M}
    {A B C : RegularUpper3Half5D W_hi M M₁ κ}
    (hAB : Step2UpperOutsideLocality S U A B)
    (hBC : Step2UpperOutsideLocality S U B C) :
    Step2UpperOutsideLocality S U A C := by
  refine ⟨hBC.bot.trans hAB.bot,?_⟩
  intro m₁ hSeam hBot
  obtain ⟨hCol,hSeam'⟩ := hAB.outside m₁ hSeam hBot
  obtain ⟨hCol',hSeam''⟩ := hBC.outside m₁ hSeam' (by
    intro m hm
    rw [hAB.bot,hCol 0]
    exact hBot m hm)
  exact ⟨fun s => (hCol' s).trans (hCol s),hSeam''⟩

lemma step2Outside_reparam (H : RegularUpper3Half5D W_hi M M₁ κ)
    (φ : κ → (unitSphere 3 ≃ₜ unitSphere 3)) (S : Set κ) (U : Set M) :
    Step2UpperOutsideLocality S U H (reparamUpperHalf_5d H φ) :=
  ⟨rfl,fun _ h _ => ⟨fun _ => rfl,h⟩⟩

lemma step2Outside_shrink (H : RegularUpper3Half5D W_hi M M₁ κ)
    (T S : Set κ) (hTS : T ⊆ S) (U : Set M)
    (hTube : ∀ k ∈ S, range (H.hiTube k) ⊆ U)
    (ρ : κ → ℝ) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k ≤ 1/2) :
    Step2UpperOutsideLocality S U H (shrinkUpperHalf_5d H T ρ hρ0 hρ1) := by
  let B := shrinkUpperHalf_5d H T ρ hρ0 hρ1
  refine ⟨rfl,?_⟩
  intro m₁ hSeam hBot
  have hOut : m₁ ∉ ⋃ j ∈ T, U_top H j := by
    intro hm
    rcases mem_iUnion₂.mp hm with ⟨j,hj,hjU⟩
    rcases collarZero_mem_of_mem_U_top H j hjU with h | ⟨m,hm,hEq⟩
    · exact hSeam j (hTS hj) h
    · exact hBot m (hTube j (hTS hj) hm) hEq
  refine ⟨fun s => shrinkUpperHalf_5d_collarHi_outside_local H T ρ hρ0 hρ1 m₁ s (Or.inl hOut),?_⟩
  intro k hk
  exact step2_upperSeam_nonmem_of_belt_eq H B k m₁ rfl (hSeam k hk)

/-- Two pointwise isotopies fixed away from the specified middle block and
one active handle preserve every outside collar and active seam after the
actual single-handle slide. -/
lemma step2Outside_slide (H : RegularUpper3Half5D W_hi M M₁ κ)
    (S : Set κ) (U : Set M) (a b : κ) (ha : a ∈ S) (hb : b ∈ S)
    (hTube : range (H.hiTube a) ⊆ U)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ j, j ∉ ({a} : Set κ) → T_new j = H.hiTube j)
    (Ψ₁ Ψ₂ : GlobalIsotopy (UpperHalfPeeledSlice H {a}))
    (hFix₁ : ∀ (t : unitInterval) (x : UpperHalfPeeledSlice H {a}),
      x.1 ∉ H.hi.botEmb '' U → Ψ₁.homeo t x = x)
    (hFix₂ : ∀ (t : unitInterval) (x : UpperHalfPeeledSlice H {a}),
      x.1 ∉ H.hi.botEmb '' U → x.1 ∉ H.hi.H3 b → Ψ₂.homeo t x = x)
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ ({a} : Set κ)) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H {a},
        ((Ψ₁.trans Ψ₂).symm.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    Step2UpperOutsideLocality S U H
      (slideUpperHalf_5d H {a} hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact (Ψ₁.trans Ψ₂).symm hΦ_tubes) := by
  classical
  let Φ := (Ψ₁.trans Ψ₂).symm
  let B := slideUpperHalf_5d H {a} hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes
  refine ⟨rfl,?_⟩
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
  have hFix : ∀ t : unitInterval, Φ.homeo t x = x := by
    intro t
    have hfwd : (Ψ₁.trans Ψ₂).homeo t x = x := by
      change Ψ₂.homeo t (Ψ₁.homeo t x) = x
      rw [hFix₁ t x hBot',hFix₂ t x hBot' (hSeam b hb)]
    change ((Ψ₁.trans Ψ₂).homeo t).symm x = x
    exact ((Ψ₁.trans Ψ₂).homeo t).injective (by rw [Homeomorph.apply_symm_apply,hfwd])
  have hCol : ∀ s : unitInterval, (B.hi.collarHiHomeo.symm (m₁,s)).1 =
      (H.hi.collarHiHomeo.symm (m₁,s)).1 := fun s =>
    slideUpperHalf_5d_collarHi_outside_local H {a} hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
      hT_lf hT_inact Φ hΦ_tubes hOut hFix s
  refine ⟨hCol,?_⟩
  intro k hk
  by_cases hka : k = a
  · subst k
    exact step2_upperSeam_nonmem_of_belt_eq H B a m₁
      (slideUpperHalf_5d_hiBelt3_active_local H {a} hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
        hT_lf hT_inact Φ hΦ_tubes (Set.mem_singleton a)) (hSeam a ha)
  · intro hmem
    have he := slideUpperHalf_5d_H3_not_mem_local H {a} hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
      hT_lf hT_inact Φ hΦ_tubes hka
    change (B.hi.collarHiHomeo.symm (m₁,0)).1 ∈ B.hi.H3 k at hmem
    rw [hCol 0,he.1] at hmem
    exact hSeam k hk hmem

lemma step2_liftIsotopy_fix_outside_block
    (H : RegularUpper3Half5D W_hi M M₁ κ) (S : Set κ)
    (G : GlobalIsotopy M) (K U : Set M) (hKU : K ⊆ U) (hKG_cpt : IsCompact K)
    (hKG_fix : ∀ t (m : M), m ∉ K → G.homeo t m = m)
    (hKG_disj : Disjoint K (⋃ k ∈ Sᶜ, H.hi.C k))
    (t : unitInterval) (x : UpperHalfPeeledSlice H S) (hx : x.1 ∉ H.hi.botEmb '' U) :
    (liftIsotopyToPeeledSlice H S G K hKG_cpt hKG_fix hKG_disj).homeo t x = x :=
  liftIsotopyToPeeledSlice_apply_outside H S G K hKG_cpt hKG_fix hKG_disj t x
    (fun ⟨m,hm,hEq⟩ => hx ⟨m,hKU hm,hEq⟩)

end Outside

#print axioms step2Outside_reparam
#print axioms step2Outside_shrink
#print axioms step2Outside_slide
#print axioms step2_liftIsotopy_fix_outside_block

end Poincare4DModern.Outer
