import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.MappingCylinderRelative
import Submission.P4D.Poincare4D.Freedman.Proper.CoreCollarAbsorption
import Submission.P4D.Poincare4D.Freedman.Proper.CoreBoundaryMaps
import Submission.P4D.DifferentialGeometry.Topology.Homotopy.EquivUnder

noncomputable section

/-!
The original puncture's actual compact core is homotopy equivalent to D4
UNDER its complete chart sphere. Both inverse homotopies are relative to the
same sphere. The actual collar, both maps, and both homotopies are constructed
from the original hypotheses, with no relative-homotopy/collar certificate
as an additional premise. Proper extension to the whole puncture is separate.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CoreRelativeHomotopy
open Set Metric Topology DifferentialGeometry.Topology
open scoped ContinuousMap
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

theorem exists_actual_core_equivUnder (h : M ≃ₕ Sphere4) (p : M) :
    ∃ (d : Disk 4 → M) (hd : isChartDisk d), d (diskCenter 4) = p ∧
      Nonempty (Homotopy.HomotopyEquivUnder
        (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding)
        ProperCoreExtension.sphereInDisk) := by
  obtain ⟨d, hd, hp, e, he⟩ := CoreCollarAbsorption.exists_centered_absorption p
  obtain ⟨f, g, hf, hg⟩ := ProperCoreExtension.exists_core_boundary_maps h d hd
  let j := PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding
  let : ContractibleSpace (PunctureRadialCore.Core d) :=
    contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4 h d hd
  have hleft : (g.comp f).HomotopicRel (ContinuousMap.id (PunctureRadialCore.Core d))
      (range j) := homotopicRel_of_freeEnd_absorption j
        (ProperCoreExtension.isClosedEmbedding_sphereInCore d hd) e he
        (g.comp f) (ContinuousMap.id _) (by intro a; change g (f (j a)) = j a; rw [hf, hg])
  obtain ⟨L⟩ := hleft
  obtain ⟨R⟩ := ProperCoreExtension.disk_inverse_homotopicRel d hd f g hf hg
  refine ⟨d, hd, hp, ⟨{
    toFun := f
    invFun := g
    map_toBase := ?_
    map_fromBase := ?_
    leftInv := L
    rightInv := R }⟩⟩
  · apply ContinuousMap.ext
    intro a
    exact hf a
  · apply ContinuousMap.ext
    intro a
    exact hg a

end Poincare4D.CoreRelativeHomotopy
