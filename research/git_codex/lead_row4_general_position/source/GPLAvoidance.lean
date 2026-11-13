import GPLStatements

noncomputable section
set_option autoImplicit false
open Set Metric

namespace Poincare4D.GPL

theorem disjoint_unions {ι κ X : Type*} (A : ι → Set X) (B : κ → Set X)
    (h : ∀ i j, Disjoint (A i) (B j)) : Disjoint (⋃ i, A i) (⋃ j, B j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact Set.disjoint_left.mp (h i j) hi hj

/-- GP-a applied once to ALL pairs; no intersection-of-dense-sets argument. -/
theorem translationAvoidanceTarget_holds : translationAvoidanceTarget := by
  intro ι κ _ _ a I b J ha hb
  obtain ⟨hdim, hsmall⟩ := ActualArcAnnulusBadDifferenceProof.family
    ActualArcAnnulusBadDifferenceProof.finrank_complex_sq a I b J ha hb
  refine ⟨hdim, fun ε hε => ?_⟩
  obtain ⟨v, hv, hpair⟩ := hsmall ε hε
  exact ⟨v, hv, disjoint_unions _ _ hpair⟩

/-- The homotopy is literal `a s + t • v`; closure and joint continuity
are proved for the closed parameter intervals, including all endpoints. -/
theorem freeLoopAvoidanceTarget_holds : freeLoopAvoidanceTarget := by
  intro κ _ a b J hends ha hb ε hε
  obtain ⟨_, hsmall⟩ := translationAvoidanceTarget_holds Unit κ
    (fun _ => a) (fun _ => Icc 0 1) b J (fun _ => ha) hb
  obtain ⟨v, hv, hdis⟩ := hsmall ε hε
  refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
  · have hca : Continuous (fun s : ↥(Icc (0 : ℝ) 1) => a s) :=
      ha.continuousOn.domRestrict
    exact (hca.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  · intro t
    rw [hends]
  · intro t ht s
    calc
      dist (a s + t • v) (a s) = ‖t • v‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      _ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      _ < ε := hv
  · simpa only [iUnion_const] using hdis

end Poincare4D.GPL
