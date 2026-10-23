import NativeBoundaryDataCore

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ActualNativeBoundaryDataAssembly
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation

/-- The actual real moving plane, parameterized by the complex source plane. -/
def standardMoving : C(Plane,FourSpace) :=
  ⟨fun z => ((z.re : Plane),(z.im : Plane)),by fun_prop⟩

/-- The original standard disk, with its literal zero normal coordinate. -/
def standardDisk : C(Plane,FourSpace) := ⟨fun z => (z,0),by fun_prop⟩

def standardBand : C(↥((univ : Set FourSpace)∪univ),FourSpace) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- Genuine inhabitants of the entire input contract, and the resulting actual
BoundaryData. This uses the real moving plane and unit stationary cylinder. -/
theorem standard_native_boundary_data_resident :
    ∃ D : BoundaryData stationaryModel standardMoving,
      (∀ z : Base D.η, D.disk z = (z.val,0)) ∧
      (∀ y, D.patch y = (⟨y.val 0,y.val 2⟩ : Plane)) := by
  have hclean (z : Plane) (hz : ‖z‖<1) (_hi : 0<z.im) :
      standardDisk z ∉ stationaryModel := by
    intro h
    have hs : Complex.normSq z=1 := h.1
    have hn := norm_nonneg z
    have he := Complex.sq_norm z
    nlinarith
  obtain ⟨D,hd,hp,_hr,_hm⟩ := nativeBoundaryDataAssemblyTarget_holds
    stationaryModel standardMoving (OpenPartialHomeomorph.refl Plane)
    (by intro t ht; trivial) univ univ isOpen_univ isOpen_univ
    (subset_univ _) (subset_univ _) standardBand standardDisk
    (by intro z hz; rfl) (by intro p; rfl) hclean univ isOpen_univ
    (subset_univ _) (by
      intro t u ht hp hc
      rfl)
  exact ⟨D,hd,hp⟩

#print axioms standard_native_boundary_data_resident
end Poincare4D.ActualNativeBoundaryDataAssembly
