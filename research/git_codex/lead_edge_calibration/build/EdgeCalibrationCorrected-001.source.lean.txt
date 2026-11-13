import EdgeCalibrationPartialTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.EdgeCalibration
open CassonDesignRealization.ArbitraryTree

def correctedEvaluation (s : Fin 1 → Bool) : OneSource s → Handle 1 :=
  Sum.elim (block s) (cap s 0 1)

theorem correctedEvaluation_continuous (s : Fin 1 → Bool) : Continuous (correctedEvaluation s) :=
  continuous_sum_dom.mpr ⟨(block s).continuous,(cap s 0 1).continuous⟩

theorem correctedEvaluation_relation (s : Fin 1 → Bool) (x y : OneSource s)
    (h : correctedRelation s x y) : correctedEvaluation s x = correctedEvaluation s y := by
  obtain ⟨a,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (cap_trace s 0 1 a).symm
  · exact cap_trace s 0 1 a

def correctedDescend (s : Fin 1 → Bool) : CorrectedFilled s → Handle 1 :=
  Quot.lift (correctedEvaluation s) (correctedEvaluation_relation s)

theorem correctedDescend_continuous (s : Fin 1 → Bool) : Continuous (correctedDescend s) :=
  continuous_quot_lift _ (correctedEvaluation_continuous s)

theorem correctedDescend_surjective (s : Fin 1 → Bool) : Function.Surjective (correctedDescend s) := by
  intro z
  have hm : z ∈ range (block s) ∪ ⋃ k : Fin 1, range (cap s k 1) := by
    rw [block_caps_cover s (fun _ => 1)]
    trivial
  rcases hm with ⟨p,rfl⟩ | hm
  · exact ⟨Quot.mk _ (Sum.inl p),rfl⟩
  · obtain ⟨k,x,hx⟩ := mem_iUnion.mp hm
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact ⟨Quot.mk _ (Sum.inr x),hx⟩

theorem corrected_mixed (s : Fin 1 → Bool) (p : Block s) (x : Handle 1)
    (h : block s p = cap s 0 1 x) :
    Quot.mk (correctedRelation s) (Sum.inl p) = Quot.mk _ (Sum.inr x) := by
  obtain ⟨a,ha⟩ := (block_mem_cap_iff s 0 1 p).mp ⟨x,h.symm⟩
  subst p
  have hx : standardMark 1 a = x :=
    (isClosedEmbedding_cap s 0 1).injective ((cap_trace s 0 1 a).trans h)
  subst x
  exact Quot.sound ⟨a,Or.inl ⟨rfl,rfl⟩⟩

theorem correctedDescend_injective (s : Fin 1 → Bool) : Function.Injective (correctedDescend s) := by
  intro u v h
  induction u using Quot.inductionOn with
  | h x =>
    induction v using Quot.inductionOn with
    | h y =>
      cases x with
      | inl p =>
        cases y with
        | inl q =>
          apply congrArg (fun p : Block s => Quot.mk (correctedRelation s) (Sum.inl p))
          exact (isClosedEmbedding_block s).injective h
        | inr y => exact corrected_mixed s p y h
      | inr x =>
        cases y with
        | inl p => exact (corrected_mixed s p x h.symm).symm
        | inr y =>
          apply congrArg (fun x : Handle 1 => Quot.mk (correctedRelation s) (Sum.inr x))
          exact (isClosedEmbedding_cap s 0 1).injective h

def correctedHomeomorph (s : Fin 1 → Bool) : CorrectedFilled s ≃ₜ Handle 1 :=
  (Equiv.ofBijective (correctedDescend s)
    ⟨correctedDescend_injective s,correctedDescend_surjective s⟩).toHomeomorphOfContinuousClosed
    (correctedDescend_continuous s) (correctedDescend_continuous s).isClosedMap

theorem correctedHomeomorph_outer (s : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    correctedHomeomorph s (correctedParentMark s a) = standardMark 1 a :=
  block_outer s a

theorem edgeCalibrationOneOneCorrected_holds : edgeCalibrationOneOneCorrectedTarget := by
  intro s _σ
  exact ⟨correctedHomeomorph s,correctedHomeomorph_outer s⟩

theorem rawFromComparison_holds : rawFromComparisonStatement := by
  intro s σ h
  obtain ⟨E,hE⟩ := h
  refine ⟨E.trans (correctedHomeomorph s),?_⟩
  intro a
  change correctedHomeomorph s (E (Quot.mk _ (Sum.inl _))) = _
  rw [hE]
  exact correctedHomeomorph_outer s a

end Poincare4D.EdgeCalibration
