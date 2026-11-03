import SourceReadLocalizer
import LocalReadIsomorphism

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoCoreRelativeRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- A square of the actual SAME induced pair maps; no local/global comparison
equation is supplied as an original premise. -/
theorem sourceRead_localization_square (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) :
    targetLocalization.comp (sourceCoreRelativeRead D hg)=
      (localSourceRead D hg).comp sourceLocalization := by
  unfold targetLocalization sourceCoreRelativeRead localSourceRead sourceLocalization
  rw [←integralRelativeHomologyMap_comp,←integralRelativeHomologyMap_comp]
  rfl

/-- The actual source2core read is an isomorphism of its genuine integral
relative homology groups, from the proved actual localizers and finite chart. -/
theorem sourceCoreRelativeRead_bijective (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) : Bijective (sourceCoreRelativeRead D hg) := by
  have hc : Bijective (targetLocalization.comp (sourceCoreRelativeRead D hg)) := by
    rw [sourceRead_localization_square]
    exact (localSourceRead_bijective D hg).comp sourceLocalization_bijective
  constructor
  · intro a b hab
    exact hc.injective (congrArg targetLocalization hab)
  · intro b
    obtain ⟨a,ha⟩ := hc.surjective (targetLocalization b)
    exact ⟨a,targetLocalization_bijective.injective ha⟩

end Poincare4D.ActualOriginalTwoCoreRelativeRead
#print axioms Poincare4D.ActualOriginalTwoCoreRelativeRead.sourceCoreRelativeRead_bijective
