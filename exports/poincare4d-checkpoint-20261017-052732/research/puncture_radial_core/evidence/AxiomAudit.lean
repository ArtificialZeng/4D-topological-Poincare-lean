import Poincare4D.GeneralPunctureHomotopy
import DifferentialGeometry.Topology.Homology.Punctures.ChartDiskRetract

/-! Use the reference's actual chart-disk annulus deformation, rather than
re-proving it. Positive-dimensional sphere-map nullity transports from the
puncture to the outside of the chart disk. This does not itself assert that
the core is contractible; it supplies the inputs for a separate retraction
and domination argument. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.PunctureRadialCore

open Set Metric DifferentialGeometry.Topology
open scoped ContinuousMap

universe u v w

abbrev Core {M : Type u} (d : Disk 4 → M) := (d '' diskInterior 4)ᶜ

/-- Nullity of the composite with the actual forward map of a homotopy
equivalence implies nullity of the original map, for any source. -/
theorem nullhomotopic_of_comp_homotopyEquiv
    {C : Type u} [TopologicalSpace C]
    {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    (e : X ≃ₕ Y) (f : C(C, X)) (hf : (e.toFun.comp f).Nullhomotopic) :
    f.Nullhomotopic := by
  obtain ⟨x, hx⟩ := hf.comp_right e.invFun
  have he : (e.invFun.comp (e.toFun.comp f)).Homotopic f := by
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
      e.left_inv.comp (ContinuousMap.Homotopic.refl f)
  exact ⟨x, he.symm.trans hx⟩

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

def chartDiskEquiv (d : Disk 4 → M) (hd : isChartDisk d) :
    Core d ≃ₕ ({d (diskCenter 4)}ᶜ : Set M) :=
  hd.isHomotopyEquivInclusion_compl_diskInterior.choose

theorem chartDiskEquiv_apply (d : Disk 4 → M) (hd : isChartDisk d) (x : Core d) :
    (chartDiskEquiv d hd x).val = x.val :=
  hd.isHomotopyEquivInclusion_compl_diskInterior.choose_spec x

/-- Every positive-dimensional sphere map into the actual outside of an
actual chart disk is null, under the original homotopy-four-sphere inputs. -/
theorem sphereMap_nullhomotopic_compl_chartDisk
    (h : M ≃ₕ Sphere4) (d : Disk 4 → M) (hd : isChartDisk d) (n : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Core d)) :
    f.Nullhomotopic := by
  apply nullhomotopic_of_comp_homotopyEquiv (chartDiskEquiv d hd) f
  exact GeneralPunctureHomotopy.sphereMap_nullhomotopic_compl_singleton_of_homotopyEquiv_sphere4
    h (d (diskCenter 4)) n ((chartDiskEquiv d hd).toFun.comp f)

/-- Pure transport through the actual radial equivalence. A contraction of
the core is to be proved separately, not assumed as a benchmark property. -/
theorem contractible_compl_center_of_core (d : Disk 4 → M) (hd : isChartDisk d)
    (hcore : ContractibleSpace (Core d)) :
    ContractibleSpace ({d (diskCenter 4)}ᶜ : Set M) := by
  let := hcore
  exact (chartDiskEquiv d hd).symm.contractibleSpace

theorem contractible_compl_singleton_of_core (p : M) (d : Disk 4 → M)
    (hd : isChartDisk d) (hdp : d (diskCenter 4) = p)
    (hcore : ContractibleSpace (Core d)) : ContractibleSpace ({p}ᶜ : Set M) := by
  subst p
  exact contractible_compl_center_of_core d hd hcore

end Poincare4D.PunctureRadialCore

#print axioms Poincare4D.PunctureRadialCore.Core
#print axioms Poincare4D.PunctureRadialCore.nullhomotopic_of_comp_homotopyEquiv
#print axioms Poincare4D.PunctureRadialCore.chartDiskEquiv
#print axioms Poincare4D.PunctureRadialCore.chartDiskEquiv_apply
#print axioms Poincare4D.PunctureRadialCore.sphereMap_nullhomotopic_compl_chartDisk
#print axioms Poincare4D.PunctureRadialCore.contractible_compl_center_of_core
#print axioms Poincare4D.PunctureRadialCore.contractible_compl_singleton_of_core
