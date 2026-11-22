import R11FProtectedCrossings
import R11FDeltaModels

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Topology TopologicalSpace
open scoped ContinuousMap

private def exteriorCap : Set State := {p | (3/2 : ℝ) ≤ p.2.1}

private def extendedAscender : Set State := range (beltAt 1) ∪ range (beltAt 3)

private def protectedComparison :
    CommonLevelComparisonAway commonLevel extendedAscender (range (beltAt 1)) where
  exceptional := exteriorCap
  closed_on_level := (isClosed_Ici.preimage (continuous_fst.comp continuous_snd)).preimage
    continuous_subtype_val
  agree := by
    intro p _ hp
    apply or_iff_left
    rintro ⟨s,rfl⟩
    exact hp (by change (3/2 : ℝ) ≤ 3; norm_num)

private theorem descender_avoids_cap : Disjoint descender exteriorCap := by
  apply Set.disjoint_left.mpr
  intro p hD hE
  exact (not_lt_of_ge hE) hD.2.2.2

theorem protected_crossing_with_different_carriers :
    ∃ (J : CommonLevelComparisonAway commonLevel extendedAscender (range (beltAt 1))),
      extendedAscender ≠ range (beltAt 1) ∧
      descender ∩ range (beltAt 1) = {beltAt 1 north} ∧
      descender ∩ extendedAscender = {beltAt 1 north} ∧
      (∃ (O : Set commonLevel), IsOpen O ∧
        (⟨beltAt 1 north,beltAt_level 1 (mem_range_self north)⟩ : commonLevel) ∈ O ∧
        ∀ y ∈ O, y.val ∈ extendedAscender ↔ y.val ∈ range (beltAt 1)) := by
  let J := protectedComparison
  refine ⟨J,?_,descender_pair_plus,?_,?_⟩
  · intro h
    have hp : beltAt 3 north ∈ extendedAscender := Or.inr (mem_range_self north)
    rw [h] at hp
    obtain ⟨s,hs⟩ := hp
    have hh := congrArg (fun p : State => p.2.1) hs
    change (1 : ℝ) = 3 at hh
    norm_num at hh
  · rw [← descender_pair_plus]
    refine subset_antisymm ?_ (J.no_new_hits (beltAt_level 1) descender_avoids_cap)
    intro y hy
    have hn : y ∉ J.exceptional := fun he => Set.disjoint_left.mp descender_avoids_cap hy.1 he
    have hl : y ∈ commonLevel := hy.1.1
    exact ⟨hy.1,(J.agree y hl hn).mp hy.2⟩
  · exact J.germ_at (beltAt_level 1 (mem_range_self north)) (by change ¬ (3/2 : ℝ) ≤ 1; norm_num)

end Poincare4D.R11F.R3.Reference
