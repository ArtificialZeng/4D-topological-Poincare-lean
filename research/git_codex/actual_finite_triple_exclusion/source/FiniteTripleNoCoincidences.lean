import TripleResidualStability

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
namespace Poincare4D.ActualFiniteTripleExclusion
open ActualLocalTripleExclusion

/-- Uniform near-diagonal injectivity and the genuine compact residual/core
partition exclude every actual ordered triple of distinct source points. -/
theorem no_selfTriples_of_uniform_separation_and_processed
    {X : Type} {n : ℕ} (β : ℂ → X) (S : Set ℂ) (ε : ℝ)
    (A : Fin n → Set Triple)
    (hsep : ∀ x∈S,∀ y∈S,dist x y<ε → β x=β y → x=y)
    (hfree : TripleFreeOn β
      (processedTripleRegion (residualTripleRegion S ε A) A n)) :
    selfTriples β S=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  rcases hq with ⟨hx,hy,hz,hxy,hxz,hyz,hexy,hexz⟩
  have hab : ε ≤ dist q.1 q.2.1 := by
    by_contra h
    exact hxy (hsep _ hx _ hy (lt_of_not_ge h) hexy)
  have hac : ε ≤ dist q.1 q.2.2 := by
    by_contra h
    exact hxz (hsep _ hx _ hz (lt_of_not_ge h) hexz)
  have hbc : ε ≤ dist q.2.1 q.2.2 := by
    by_contra h
    exact hyz (hsep _ hy _ hz (lt_of_not_ge h) (hexy.symm.trans hexz))
  have hK : q∈separatedTripleRegion S ε := ⟨⟨hx,hy,hz⟩,hab,hac,hbc⟩
  apply hfree q ?_ ⟨hexy,hexz⟩
  rw [processedTripleRegion_full]
  by_cases h : q∈⋃ i, interior (A i)
  · right
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,interior_subset hi⟩
  · exact Or.inl ⟨hK,h⟩

end Poincare4D.ActualFiniteTripleExclusion
