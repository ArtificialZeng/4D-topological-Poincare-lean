import Submission.P4D.Port436
import Submission.P4D.WholeDomainNaturality
import Submission.P4D.NormalizedExtensionPoint
import Submission.P4D.FormalGermKan
import Submission.P4D.KanHomotopyJoin

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual two-sided simplicial homotopy equivalence of formal germs over
an entire compact convex set and the original center germ. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory Opposite MonoidalCategory
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms
open LashofWholeDomainContraction (contractGerm contractGerm_reparam contractGerm_zero contractGerm_one)
open LashofWholeDomainContractionEndpoints (origin_subset)
open LashofPointSimplicialContraction (timeGraph timeGraph_natural timeGraph_ι₀ timeGraph_ι₁)
open LashofNormalizedFormalExtension (extensionMap)
open LashofRegularGermSSet (Parameter parameterMap)

namespace LashofFormalCompactConvexEquivalence
variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q]
  {K : Set E} (h0K : (0:E) ∈ K) (hK : IsCompact K) (hconv : Convex ℝ K)

/-- Actual simplicial cylinder, preserving every face and degeneracy. -/
def cylinderMap :
    LashofFormalGermSSet.formal (E := E) E Q K ⊗ Δ[1] ⟶
      LashofFormalGermSSet.formal (E := E) E Q K where
  app _ := ↾fun z => reparam (contractGerm h0K hK hconv z.1) (timeGraph z.2)
  naturality a _ f := by
    ext z
    rcases z with ⟨F,θ⟩
    change FormalGerm (E := E) (Parameter a.unop) E Q K at F
    change reparam (contractGerm h0K hK hconv (reparam F (parameterMap f.unop)))
        (timeGraph ((Δ[1]).map f θ)) =
      reparam (reparam (contractGerm h0K hK hconv F) (timeGraph θ)) (parameterMap f.unop)
    rw [contractGerm_reparam,reparam_comp,reparam_comp]
    exact congrArg (reparam (contractGerm h0K hK hconv F)) (timeGraph_natural f.unop θ)

/-- Homotopy on all original K, from identity to restriction then extension. -/
def contractionHomotopy :
    SSet.Homotopy (𝟙 (LashofFormalGermSSet.formal (E := E) E Q K))
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) (origin_subset h0K) ≫
        extensionMap (Q := Q) K) where
  h := cylinderMap h0K hK hconv
  h₀ := by
    ext n F
    change reparam (contractGerm h0K hK hconv F) (timeGraph ((SSet.ι₀.app n F).2)) = F
    rw [timeGraph_ι₀]
    exact contractGerm_zero h0K hK hconv F
  h₁ := by
    ext n F
    change reparam (contractGerm h0K hK hconv F) (timeGraph ((SSet.ι₁.app n F).2)) = _
    rw [timeGraph_ι₁]
    exact contractGerm_one h0K hK hconv F
  rel := by
    ext n x
    exact (show False from x.1.property).elim

include hK hconv in
/-- Genuine inverse data; compactness is spatial, not a parameter premise.
The inverse is the actual normalized extension already constructed. -/
theorem actual_restriction_homotopy_equivalence :
    ∃ r : LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) ⟶
        LashofFormalGermSSet.formal (E := E) E Q K,
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.restriction (E := E) (Q := Q) (origin_subset h0K) ≫ r)
        (𝟙 (LashofFormalGermSSet.formal (E := E) E Q K))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.restriction (E := E) (Q := Q) (origin_subset h0K))
        (𝟙 (LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E)))) := by
  refine ⟨extensionMap K,?_,?_⟩
  · exact ⟨LashofKanHomotopyJoin.join (SSet.RelativeMorphism.Homotopy.refl _)
      (contractionHomotopy h0K hK hconv)⟩
  · rw [LashofNormalizedFormalExtension.extension_restriction]
    exact ⟨LashofKanHomotopyJoin.join (SSet.RelativeMorphism.Homotopy.refl _)
      (LashofPointSimplicialContraction.contractionHomotopy (E := E) (Q := Q))⟩

/-- The entire closed unit disk, using the original formal-germ carriers.
No realization, inverse, filling or homotopy-equivalence hypothesis. -/
theorem actual_unitDisk_restriction_homotopy_equivalence [ProperSpace E] :
    ∃ r : LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E) ⟶
        LashofFormalGermSSet.formal (E := E) E Q (Metric.closedBall (0:E) 1),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.restriction (E := E) (Q := Q)
          (origin_subset (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))) ≫ r)
        (𝟙 (LashofFormalGermSSet.formal (E := E) E Q (Metric.closedBall (0:E) 1)))) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.restriction (E := E) (Q := Q)
          (origin_subset (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))))
        (𝟙 (LashofFormalGermSSet.formal (E := E) E Q ({0} : Set E)))) :=
  actual_restriction_homotopy_equivalence
    (Metric.mem_closedBall_self (by norm_num)) (isCompact_closedBall 0 1) (convex_closedBall 0 1)

#print axioms contractionHomotopy
#print axioms actual_restriction_homotopy_equivalence
#print axioms actual_unitDisk_restriction_homotopy_equivalence
end LashofFormalCompactConvexEquivalence
