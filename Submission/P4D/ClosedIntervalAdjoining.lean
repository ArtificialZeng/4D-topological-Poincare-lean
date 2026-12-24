import Submission.P4D.Port436
import Submission.P4D.DifferentialClosedGluing
import Submission.P4D.PointRepresentativeComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Glue the actual two local point/interval germs, then retain the whole
original representative on the old closed carrier. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms
open LashofRegularGermSSet (Parameter)
open LashofPointRelativeRepresentatives
namespace LashofOriginalShellAdjoining

variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
  {A Y K : Set M}

/-- From the actual local shell germs with full-interval agreement on the
closed overlap, obtain actual representatives on the original union. This
uses no literal equality on the chosen representative domains. -/
theorem exists_closed_union_interval_representatives
    (hA : IsClosed A) (hY : IsClosed Y) (hAK : A ⊆ K) (hYK : Y ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q A)
    (φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalRepresentative (E := E) unitInterval M Q A)
    (fY : LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q Y)
    (HY : FormalGerm (E := E) unitInterval M Q Y)
    (h₀ : reparam (germ hOld) (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
      regularDifferential (E := E) (LashofRegularGerms.germ fOld))
    (h₁ : reparam (germ hOld) (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
      restrict hAK (germ φ))
    (hY₀ : reparam HY (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
      regularDifferential (E := E) fY)
    (hY₁ : reparam HY (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
      restrict hYK (germ φ))
    (hfXY : LashofLocalGermRestriction.restrict inter_subset_left
        (LashofRegularGerms.germ fOld) =
      LashofLocalGermRestriction.restrict inter_subset_right fY)
    (hHXY : restrict inter_subset_left (germ hOld) = restrict inter_subset_right HY) :
    IntervalRepresentativeComparison fOld
      (restrictRepresentative (union_subset hAK hYK) φ) hOld := by
  obtain ⟨f,⟨hfA,hfY⟩,_⟩ := LashofRegularClosedGluing.exists_unique_union_germ
    hA hY (LashofRegularGerms.germ fOld) fY hfXY
  obtain ⟨H,⟨hHA,hHY⟩,_⟩ := LashofFormalClosedGluing.exists_unique_union_germ
    hA hY (germ hOld) HY hHXY
  have hH₀ : reparam H (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
      regularDifferential (E := E) f := by
    apply LashofFormalSeparatedGerms.union_germ_ext
    · rw [restrict_reparam,hHA,← regularDifferential_restrict,hfA]
      exact h₀
    · rw [restrict_reparam,hHY,← regularDifferential_restrict,hfY]
      exact hY₀
  have hH₁ : reparam H (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
      restrict (union_subset hAK hYK) (germ φ) := by
    apply LashofFormalSeparatedGerms.union_germ_ext
    · rw [restrict_reparam,hHA,h₁]
      rfl
    · rw [restrict_reparam,hHY,hY₁]
      rfl
  obtain ⟨fr,rfl⟩ := LashofRegularGerms.exists_representative f
  obtain ⟨Hr,rfl⟩ := exists_representative H
  refine ⟨fr,Hr,(germ_eq_iff _ _).mp hH₀,(germ_eq_iff _ _).mp hH₁,?_⟩
  exact wholeOldRepresentativeAgreement_of_germ_eq subset_union_left
    fOld hOld fr Hr hfA hHA

#print axioms exists_closed_union_interval_representatives
end LashofOriginalShellAdjoining
