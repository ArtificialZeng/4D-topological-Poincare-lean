import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ProperEquivalence
import Submission.P4D.Poincare4D.Freedman.Proper.ActualCoreRelative

noncomputable section

/-!
TARGET ACHIEVED IN THIS MODULE: the actual puncture of the original Hausdorff
topological homotopy four-sphere is proper-homotopy equivalent to Euclidean4.
Both maps and both inverse homotopies are exhibited with IsProperMap proofs;
properness of a homotopy means the entire closed time-cylinder map is proper.

The core relative equivalence is supplied by the proved actual chart collar
absorption and native mapping-cylinder HEP. No Euclidean recognition,
smoothing, proper h-cobordism or Poincare conclusion is claimed here.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperRecognition
open Set Metric Topology DifferentialGeometry.Topology
open ProperCoreExtension
open scoped ContinuousMap
universe u

/-- Under precisely the original homotopy-four-sphere manifold hypotheses,
any specified actual puncture has the proper homotopy type of Euclidean4.
All four properness assertions are explicit, including both full homotopies. -/
theorem exists_proper_homotopy_equivalence_puncture
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (F : C(({p}ᶜ : Set M), Euclidean4)) (G : C(Euclidean4, ({p}ᶜ : Set M))),
      IsProperMap F ∧ IsProperMap G ∧
      ∃ (H : (G.comp F).Homotopy (ContinuousMap.id ({p}ᶜ : Set M)))
        (K : (F.comp G).Homotopy (ContinuousMap.id Euclidean4)),
        IsProperMap H ∧ IsProperMap K := by
  obtain ⟨d, hd, hp, ⟨e⟩⟩ := CoreRelativeHomotopy.exists_actual_core_equivUnder h p
  subst p
  exact exists_proper_equivalence_of_relative_core h d hd e.toFun e.invFun
    e.map_toBase_apply e.map_fromBase_apply e.leftInv

end Poincare4D.ProperRecognition
