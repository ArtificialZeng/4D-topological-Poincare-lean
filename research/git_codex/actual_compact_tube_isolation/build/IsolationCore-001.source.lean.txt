import IsolationTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace

namespace Poincare4D.ActualCompactTubeIsolation

/-- A compact pair of parameter spaces lets the zero-parameter exclusion be made uniform. -/
theorem compact_parameter_isolation {A B Y Z X : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [CompactSpace Z] [TopologicalSpace X] [T2Space X]
    (f : A × Y → X) (g : B × Z → X) (hf : Continuous f) (hg : Continuous g)
    (a₀ : A) (b₀ : B) (V : Set Y) (W : Set Z) (hV : IsOpen V) (hW : IsOpen W)
    (hzero : ∀ y z, f (a₀,y) = g (b₀,z) → y ∈ V ∧ z ∈ W) :
    ∃ U ∈ 𝓝 a₀, ∃ U' ∈ 𝓝 b₀,
      ∀ a ∈ U, ∀ b ∈ U', ∀ y z, f (a,y) = g (b,z) → y ∈ V ∧ z ∈ W := by
  let C : Set ((A × B) × (Y × Z)) :=
    {p | f (p.1.1,p.2.1) = g (p.1.2,p.2.2) ∧ p.2 ∉ V ×ˢ W}
  have hC : IsClosed C := by
    apply IsClosed.inter
    · apply isClosed_eq
      · exact hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)
      · exact hg.comp (continuous_fst.snd.prodMk continuous_snd.snd)
    · exact (hV.prod hW).isClosed_compl.preimage continuous_snd
  have hproj : IsClosed (Prod.fst '' C) := isClosedMap_fst_of_compactSpace C hC
  have hnot : (a₀,b₀) ∉ Prod.fst '' C := by
    rintro ⟨⟨⟨a,b⟩,⟨y,z⟩⟩,hc,he⟩
    change (a,b) = (a₀,b₀) at he
    cases he
    exact hc.2 (hzero y z hc.1)
  obtain ⟨U,hU,U',hU',hsub⟩ := mem_nhds_prod_iff.mp (hproj.isOpen_compl.mem_nhds hnot)
  refine ⟨U,hU,U',hU',?_⟩
  intro a ha b hb y z he
  by_contra hbad
  exact (hsub ⟨ha,hb⟩) ⟨((a,b),(y,z)),⟨he,hbad⟩,rfl⟩

/-- Uniform small normal radii are produced; no finite dimensionality of the normal spaces is used. -/
theorem compactTubeIsolationTarget_holds : compactTubeIsolationTarget := by
  intro E F Y Z X _ _ _ _ _ _ _ _ r₂ r₃ hr₂ hr₃ T₂ T₃ hT₂ hT₃ V₂ V₃ hV₂ hV₃ hzero
  let a₀ : {n : E // ‖n‖ < r₂} := ⟨0, by simpa using hr₂⟩
  let b₀ : {n : F // ‖n‖ < r₃} := ⟨0, by simpa using hr₃⟩
  obtain ⟨U,hU,V,hV,hgood⟩ := compact_parameter_isolation T₂ T₃ hT₂ hT₃ a₀ b₀ V₂ V₃ hV₂ hV₃ hzero
  obtain ⟨d₂,hd₂,hball₂⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d₃,hd₃,hball₃⟩ := Metric.mem_nhds_iff.mp hV
  let e₂ := min d₂ r₂ / 2
  let e₃ := min d₃ r₃ / 2
  have he₂ : 0 < e₂ := by dsimp [e₂]; positivity
  have he₃ : 0 < e₃ := by dsimp [e₃]; positivity
  have he₂d : e₂ < d₂ := by dsimp [e₂]; have := min_le_left d₂ r₂; linarith
  have he₂r : e₂ < r₂ := by dsimp [e₂]; have := min_le_right d₂ r₂; linarith
  have he₃d : e₃ < d₃ := by dsimp [e₃]; have := min_le_left d₃ r₃; linarith
  have he₃r : e₃ < r₃ := by dsimp [e₃]; have := min_le_right d₃ r₃; linarith
  refine ⟨e₂,e₃,he₂,he₂r,he₃,he₃r,?_⟩
  intro n₂ y n₃ m hn₂ hn₃ he
  apply hgood n₂ (hball₂ ?_) n₃ (hball₃ ?_) y m he
  · change dist n₂.val (0 : E) < d₂
    simpa only [dist_zero_right] using hn₂.trans_lt he₂d
  · change dist n₃.val (0 : F) < d₃
    simpa only [dist_zero_right] using hn₃.trans_lt he₃d

/-- Exact native S² tube consumer; global singleton incidence remains an explicit premise. -/
theorem nativeTubeIsolationTarget_holds : nativeTubeIsolationTarget := by
  intro X _ _ r₂ r₃ hr₂ hr₃ T₂ T₃ hT₂ hT₃ y₀ m₀ V₂ V₃ hV₂ hV₃ hy₀ hm₀ hunique
  apply compactTubeIsolationTarget_holds r₂ r₃ hr₂ hr₃ T₂ T₃ hT₂ hT₃ V₂ V₃ hV₂ hV₃
  intro y m he
  obtain ⟨rfl,rfl⟩ := hunique y m he
  exact ⟨hy₀,hm₀⟩

end Poincare4D.ActualCompactTubeIsolation
#print axioms Poincare4D.ActualCompactTubeIsolation.compact_parameter_isolation
#print axioms Poincare4D.ActualCompactTubeIsolation.compactTubeIsolationTarget_holds
#print axioms Poincare4D.ActualCompactTubeIsolation.nativeTubeIsolationTarget_holds
