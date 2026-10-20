import OriginalOrderedSlabCut
import ActualFullLevelSmoothStructure
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOrderedSlabCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ActualRegularMiddleLevelBoundary
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g g':CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b t:ℝ}

omit [ChartedSpace Euclidean4 P] in
/-- A REAL path crossing the cut gives an actual resident of the literal
full level. No unsupported global level nonemptiness is asserted. -/
theorem full_level_nonempty_of_joined_brackets
    (hg:Continuous g) {p q:CappedCylinder (U:Set P)}
    (hpt:g p<t) (htq:t<g q) (hjoined:Joined p q) : Nonempty (FullLevel U g t) := by
  let γ:=hjoined.somePath
  have hγ:Continuous (fun s:unitInterval=>g (γ s)):=hg.comp γ.continuous
  have ht:t∈Icc (g (γ 0)) (g (γ 1)) := by
    simpa only [γ.source,γ.target] using (show t∈Icc (g p) (g q) from ⟨hpt.le,htq.le⟩)
  obtain ⟨s,hs⟩:=intermediate_value_univ (0:unitInterval) (1:unitInterval) hγ ht
  exact ⟨⟨γ s,hs⟩⟩

/-- Actual original low/high critical residents remain the SAME W points
after sorting; exact critical/index and band transport make them genuinely
bracket the NEW cut. A real original path then inhabits the NEW full level. -/
theorem ordered_cut_resident_of_original_critical_brackets
    (D':OriginalMorseData U g' f₀ f₁) (hmod:ModifiedWithin g a b g')
    (hcrit:∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x)
    (hidx:∀x,IsCriticalPointAt nativeModel g x→morseIndex nativeModel g' x=morseIndex nativeModel g x)
    (hlow:∀x,g' x∈Ioo a b→IsCriticalPointAt nativeModel g' x→morseIndex nativeModel g' x≤2→g' x<t)
    (hhigh:∀x,g' x∈Ioo a b→IsCriticalPointAt nativeModel g' x→3≤morseIndex nativeModel g' x→t<g' x)
    {p q:CappedCylinder (U:Set P)} (hp:g p∈Ioo a b) (hq:g q∈Ioo a b)
    (hcp:IsCriticalPointAt nativeModel g p) (hcq:IsCriticalPointAt nativeModel g q)
    (hpi:morseIndex nativeModel g p≤2) (hqi:3≤morseIndex nativeModel g q)
    (hjoined:Joined p q) : Nonempty (FullLevel U g' t) := by
  apply full_level_nonempty_of_joined_brackets D'.smooth.continuous
    (hlow p (hmod.mapsTo hp) ((hcrit p).mpr hcp) (by rw [hidx p hcp];exact hpi))
    (hhigh q (hmod.mapsTo hq) ((hcrit q).mpr hcq) (by rw [hidx q hcq];exact hqi)) hjoined

end Poincare4D.ActualOrderedSlabCut
