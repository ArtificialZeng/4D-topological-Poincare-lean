import PunctureCoreRetraction
import RetractionModelContractibility

/-! Contractibility of the puncture of the original homotopy four-sphere.
Every hypothesis is one of the benchmark hypotheses. The chart disk, its
boundary filling, and the whole-manifold retraction are constructed by the
imported proved lemmas. Euclidean recognition is a separate theorem. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D

open Set Metric DifferentialGeometry.Topology
open scoped ContinuousMap

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- The complement of any actual chart disk interior is contractible.
No CW structure, disk filling, or retraction is an additional premise. -/
theorem contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (d : Disk 4 → M) (hd : isChartDisk d) :
    ContractibleSpace (PunctureRadialCore.Core d) := by
  obtain ⟨r, hr⟩ := PunctureCoreRetraction.exists_chartDisk_core_retraction h d hd
  let s : C(PunctureRadialCore.Core d, M) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  apply RetractionModelContractibility.contractible_of_leftInverse_of_model_nullhomotopic
    s r hr h
  intro f
  exact PunctureRadialCore.sphereMap_nullhomotopic_compl_chartDisk h d hd 3 f

/-- Under exactly the original topological four-sphere benchmark assumptions,
removing any specified point yields a contractible space. -/
theorem contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) : ContractibleSpace ({p}ᶜ : Set M) := by
  obtain ⟨d, hd, hdp⟩ := exists_chartDisk_centered p
  exact PunctureRadialCore.contractible_compl_singleton_of_core p d hd hdp
    (contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4 h d hd)

end Poincare4D

#print axioms Poincare4D.contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4
#print axioms Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4
