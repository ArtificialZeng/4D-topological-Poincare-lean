import Submission.P4D.Port436
import Submission.P4D.ShellPointTime
import Submission.P4D.ShellFixedTrace
import Submission.P4D.ShellAgreementNeighborhood
import Submission.P4D.ShellStrictEdge
import Submission.P4D.FormalRestrictionFibration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual point-parameter shell comparison from the already-constructed
source isotopy and an original formal datum on the whole cell. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory SSet HomotopicalAlgebra
open scoped Simplicial ContinuousMap SSet.modelCategoryQuillen
open LashofFormalSpatialGerms LashofRegularGermSSet
open LashofPointRelativeRepresentatives
namespace LashofOriginalShellComparison

variable {E M Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace.MetrizableSpace M] [TopologicalSpace Q] [ChartedSpace E Q]
  {A S C K : Set M}

theorem exists_comparison_of_whole_cell_isotopy
    (hAS : A ⊆ S) (hSC : S ⊆ C) (hA : IsClosed A)
    (V : TopologicalSpace.Opens M) (hAV : A ⊆ V)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q V)
    (Φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q C)
    (hΦV : (V : Set M) ⊆ Φ.domain)
    (hOld : FormalRepresentative (E := E) unitInterval M Q V)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      regularDifferential (E := E) (LashofRegularGerms.germ fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (formalCarrier Φ hΦV))
    (Ht : unitInterval → M ≃ₜ M)
    (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hzero : Ht 0 = Homeomorph.refl M)
    (hC : ∀ t, Ht t '' C = C) (hKC : K ⊆ C)
    (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (hSV : MapsTo (Ht 1) S V)
    (O : TopologicalSpace.Opens M) (hAO : A ⊆ O)
    (hfixO : ∀ t x, x ∈ O → Ht t x = x) :
    ∃ (f : LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q S)
      (H : FormalGerm (E := E) unitInterval M Q S),
      LashofLocalGermRestriction.restrict hAS f =
        LashofLocalGermRestriction.restrict hAV (LashofRegularGerms.germ fOld) ∧
      reparam H (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
        regularDifferential (E := E) f ∧
      reparam H (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
        restrict hSC (germ Φ) ∧ restrict hAS H = restrict hAV (germ hOld) := by
  let e := (Ht 1).toOpenPartialHomeomorph
  have hsrc : S ⊆ e.source := subset_univ S
  have hEV : MapsTo e S V := hSV
  let f := LashofRegularSourceChart.pullbackTo e hsrc hEV
    (LashofRegularGerms.germ fOld)
  let Hpull := LashofFormalSourceChart.pullbackTo e hsrc hEV (germ hOld)
  let G := DS027.Gdef Φ.contains hKC hcont hC hfix
  let a : FormalGerm (E := E) (Parameter ⦋1⦌) M Q S :=
    reparam Hpull intervalCoordinate
  let b : FormalGerm (E := E) (Parameter ⦋1⦌) M Q S :=
    restrict hSC (reparam (germ G) pointTime)
  let old : FormalGerm (E := E) (Parameter ⦋1⦌) M Q A :=
    reparam (restrict hAV (germ hOld)) intervalCoordinate
  let q := LashofFormalGermSSet.restriction (E := E) (Q := Q) hAS
  let : Fibration q := LashofFormalGermSSet.formal_restriction_fibration hAS hA
  have ha₀ : (LashofFormalGermSSet.formal (E := E) M Q S).δ 1 a =
      regularDifferential (E := E) f := by
    change reparam (reparam Hpull intervalCoordinate) (parameterMap (SimplexCategory.δ 1)) = _
    rw [reparam_comp,intervalCoordinate_start]
    dsimp only [Hpull]
    rw [← LashofFormalSourceChart.pullbackTo_reparam,reparam_germ,h₀]
    exact LashofSourceChartDifferential.pullbackTo_regularDifferential e hsrc hEV _
  have ha₁ : (LashofFormalGermSSet.formal (E := E) M Q S).δ 0 a =
      LashofFormalSourceChart.pullbackTo e hsrc hEV (germ (formalCarrier Φ hΦV)) := by
    change reparam (reparam Hpull intervalCoordinate) (parameterMap (SimplexCategory.δ 0)) = _
    rw [reparam_comp,intervalCoordinate_end]
    dsimp only [Hpull]
    rw [← LashofFormalSourceChart.pullbackTo_reparam,reparam_germ,h₁]
  have hb₀ : (LashofFormalGermSSet.formal (E := E) M Q S).δ 1 b =
      restrict hSC (germ Φ) := by
    change reparam (restrict hSC (reparam (germ G) pointTime)) (parameterMap (SimplexCategory.δ 1)) = _
    rw [← restrict_reparam,reparam_comp,pointTime_start]
    exact congrArg (LashofFormalSpatialGerms.restrict hSC) (Quotient.sound
      (DS027.Gdef_reparam_zero_agree Φ.contains hKC hcont hzero hC hfix).symm)
  have hb₁ : (LashofFormalGermSSet.formal (E := E) M Q S).δ 0 b =
      LashofFormalSourceChart.pullbackTo e hsrc hEV (germ (formalCarrier Φ hΦV)) := by
    change reparam (restrict hSC (reparam (germ G) pointTime)) (parameterMap (SimplexCategory.δ 0)) = _
    rw [← restrict_reparam,reparam_comp,pointTime_end]
    have he := congrArg (LashofFormalSpatialGerms.restrict hSC) (Quotient.sound
      (isotopy_time_agrees_pullback Φ hKC Ht hcont hC hfix 1))
    exact he
  have ha : q.app _ a = old := by
    change restrict hAS (reparam Hpull intervalCoordinate) = _
    rw [restrict_reparam]
    exact congrArg (fun H => reparam H intervalCoordinate)
      (formal_pullback_fixed_trace (Ht 1) hSV hAS hAV O hAO (hfixO 1) hOld)
  have hbr : q.app _ b =
      (LashofFormalGermSSet.formal (E := E) M Q A).σ 0
        (restrict (hAS.trans hSC) (germ Φ)) := by
    change restrict hAS (restrict hSC (reparam (germ G) pointTime)) = _
    change restrict (hAS.trans hSC) (reparam (germ G) pointTime) = _
    rw [restrict_reparam]
    have hr : restrict (hAS.trans hSC) (germ G) =
        reparam (restrict (hAS.trans hSC) (germ Φ)) DS027.forgetTime :=
      Quotient.sound (DS027.Gdef_relative_agree Φ.contains hKC hcont hC hfix
        (hAS.trans hSC) hAO hfixO)
    rw [hr,reparam_comp,pointTime_forget]
    rfl
  have hold₁ : (LashofFormalGermSSet.formal (E := E) M Q A).δ 0 old =
      restrict (hAS.trans hSC) (germ Φ) := by
    change reparam (reparam (restrict hAV (germ hOld)) intervalCoordinate)
      (parameterMap (SimplexCategory.δ 0)) = _
    rw [reparam_comp,intervalCoordinate_end,← restrict_reparam,reparam_germ,h₁]
    rfl
  have ea : SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm a : Δ[1] ⟶ LashofFormalGermSSet.formal (E := E) M Q S) = a :=
    (SSet.yonedaEquiv (X := LashofFormalGermSSet.formal (E := E) M Q S)
      (n := ⦋1⦌)).apply_symm_apply a
  have eb : SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm b : Δ[1] ⟶ LashofFormalGermSSet.formal (E := E) M Q S) = b :=
    (SSet.yonedaEquiv (X := LashofFormalGermSSet.formal (E := E) M Q S)
      (n := ⦋1⦌)).apply_symm_apply b
  have eo : SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm old : Δ[1] ⟶ LashofFormalGermSSet.formal (E := E) M Q A) = old :=
    (SSet.yonedaEquiv (X := LashofFormalGermSSet.formal (E := E) M Q A)
      (n := ⦋1⦌)).apply_symm_apply old
  obtain ⟨c,hc₀,hc₁,hcq⟩ := exists_strict_edge_of_common_target q
    (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) (SSet.yonedaEquiv.symm old)
    (by apply SSet.yonedaEquiv.injective
        simpa only [SSet.stdSimplex.yonedaEquiv_δ_comp,ea,eb,eo]
          using ha₁.trans hb₁.symm)
    (by apply SSet.yonedaEquiv.injective
        simpa only [SSet.yonedaEquiv_comp,ea,eb,eo] using ha)
    (by apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_σ_comp,SSet.stdSimplex.yonedaEquiv_δ_comp,
          SSet.yonedaEquiv_comp]
        simpa only [ea,eb,eo,hold₁] using hbr)
  let edge : FormalGerm (E := E) (Parameter ⦋1⦌) M Q S := SSet.yonedaEquiv c
  have hstart : reparam edge (parameterMap (SimplexCategory.δ (1 : Fin 2))) =
      regularDifferential (E := E) f := by
    have h := congrArg SSet.yonedaEquiv hc₀
    simp only [SSet.stdSimplex.yonedaEquiv_δ_comp,ea] at h
    exact h.trans ha₀
  have hend : reparam edge (parameterMap (SimplexCategory.δ (0 : Fin 2))) =
      restrict hSC (germ Φ) := by
    have h := congrArg SSet.yonedaEquiv hc₁
    simp only [SSet.stdSimplex.yonedaEquiv_δ_comp,eb] at h
    exact h.trans hb₀
  have hedge : restrict hAS edge = old := by
    change q.app _ (SSet.yonedaEquiv c) = old
    have h := congrArg SSet.yonedaEquiv hcq
    simpa only [SSet.yonedaEquiv_comp,eo] using h
  refine ⟨f,reparam edge intervalSimplex,?_,?_,?_,?_⟩
  · exact regular_pullback_fixed_trace (Ht 1) hSV hAS hAV O hAO (hfixO 1) fOld
  · rw [reparam_comp,intervalSimplex_start]
    exact hstart
  · rw [reparam_comp,intervalSimplex_end]
    exact hend
  · rw [restrict_reparam,hedge,reparam_comp,intervalCoordinate_intervalSimplex,reparam_id]

#print axioms exists_comparison_of_whole_cell_isotopy
end LashofOriginalShellComparison
