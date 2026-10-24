import SupportedTranslationCore
import ArcAnnulusBadDifference

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualSupportedTranslation
open Set Metric

/-- Combine one simultaneously good vector with the literal cutoff move.
The shell bound is used explicitly: points outside the translation core cannot
reach an obstacle under the displacement bound. -/
theorem supportedAvoidanceTarget_holds : supportedAvoidanceTarget.{u,v} := by
  intro V _ _ _ _ hV ι κ _ _ a I b J ρ K W δ ε ha hb hρ hδ hε hsep
  obtain ⟨η,hη,hmove⟩ := exists_supported_translation hρ
  obtain ⟨v,hv,havoid⟩ :=
    (ActualArcAnnulusBadDifferenceProof.family hV a I b J ha hb).2
      (min η (min δ ε)) (lt_min hη (lt_min hδ hε))
  have hvη : ‖v‖ < η := lt_of_lt_of_le hv (min_le_left _ _)
  have hvδ : ‖v‖ < δ := lt_of_lt_of_le hv
    ((min_le_right _ _).trans (min_le_left _ _))
  have hvε : ‖v‖ < ε := lt_of_lt_of_le hv
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h,hm⟩ := hmove v hvη
  refine ⟨v,h,hvε,hm,?_⟩
  intro i j
  apply Set.disjoint_left.mpr
  rintro y ⟨s,hs,rfl⟩ ⟨t,ht,heq⟩
  by_cases hk : a i s ∈ K
  · apply Set.disjoint_left.mp (havoid i j)
      (show h (a i s) ∈ (fun s => a i s + v) '' I i from
        ⟨s,hs,(hm.2.2.1 hk).symm⟩)
    exact ⟨t,ht,heq⟩
  · have hfar := hsep i s hs hk j t ht
    have hnear := hm.2.2.2.2.2.1 (a i s)
    rw [heq,dist_comm] at hfar
    exact (not_lt_of_ge hfar) (lt_of_le_of_lt hnear hvδ)

/-- The exact frozen raw consumer, with both constructive inputs discharged. -/
theorem exact_consumer : supportedTranslationTarget.{u} ∧ supportedAvoidanceTarget.{u,v} :=
  exactRaw supportedTranslationTarget_holds supportedAvoidanceTarget_holds

end Poincare4D.ActualSupportedTranslation
