import ShrunkActualMorseChart
import ActualNativeRegularGap
import ActualFullLevelSmoothStructure

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularMorseSphereLevels
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperCobordism
open CountableMorseSupplier ActualIsolatedCriticalValueGap NativeComparisonTransport
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {k : ℕ} {hk : k≤5} {c : ℝ}

/-- A single selected original chart and the PRODUCED true global gap.
No sphere regularity, smooth level atlas or regular-band product is an input
to its original-data producer below. -/
structure RegularSphereChart (D₀ : MorseChart 5 k hk c fiveModel g) where
  δ : ℝ
  positive : 0<δ
  chart : MorseChart 5 k hk c fiveModel g
  chart_eq : chart=gapChart D₀ positive
  regular : ∀t : ℝ, |t-c|<δ → t≠c →
    RegularAt (g:=g) (f₀:=fun x : P=>g (bottom (U:Set P) x))
      (f₁:=fun x : U=>g (top (U:Set P) x)) t

theorem exists_original_regular_sphere_chart
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
    (D : OriginalMorseData U g f₀ f₁) (D₀ : MorseChart 5 k hk c fiveModel g) :
    Nonempty (RegularSphereChart D₀) := by
  obtain ⟨δ,hδ,_,hgap⟩ := exists_original_native_punctured_gap D c
  exact ⟨⟨δ,hδ,gapChart D₀ hδ,rfl,hgap⟩⟩

variable {D₀ : MorseChart 5 k hk c fiveModel g}

theorem regularSphereChart_same_original (S : RegularSphereChart D₀) :
    S.chart.χ=D₀.χ ∧ S.chart.p=D₀.p := by
  rw [S.chart_eq]
  exact gapChart_same_chart D₀ S.positive

theorem regularSphereChart_levels (S : RegularSphereChart D₀) :
    c<c+(handleRadius S.chart)^2/2 ∧
    c+(handleRadius S.chart)^2/2<c+S.δ/2 ∧
    c-S.δ/2<c-handleHeight S.chart ∧ c-handleHeight S.chart<c := by
  have h := gapChart_sphere_levels D₀ S.positive
  have hhalf := gapChart_half_gap D₀ S.positive
  rw [←S.chart_eq] at h hhalf
  exact ⟨h.1,hhalf.1,hhalf.2,h.2.2.2⟩

/-- The true positive sphere value is globally regular for native g and
both literal physical-end restrictions; not just regular in its Morse chart. -/
theorem regularSphereChart_upper_regular (S : RegularSphereChart D₀) :
    RegularAt (g:=g) (f₀:=fun x : P=>g (bottom (U:Set P) x))
      (f₁:=fun x : U=>g (top (U:Set P) x)) (c+(handleRadius S.chart)^2/2) := by
  have h := regularSphereChart_levels S
  apply S.regular _ _ (ne_of_gt h.1)
  rw [abs_of_pos (sub_pos.mpr h.1)]
  linarith [S.positive]

theorem regularSphereChart_lower_regular (S : RegularSphereChart D₀) :
    RegularAt (g:=g) (f₀:=fun x : P=>g (bottom (U:Set P) x))
      (f₁:=fun x : U=>g (top (U:Set P) x)) (c-handleHeight S.chart) := by
  have h := regularSphereChart_levels S
  apply S.regular _ _ (ne_of_lt h.2.2.2)
  rw [abs_of_neg (sub_neg.mpr h.2.2.2)]
  linarith [S.positive]

/-- Actual full four-dimensional smooth manifolds at BOTH true sphere
levels, produced from original g and internally proved global regularity. -/
theorem exists_original_smooth_sphere_levels
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
    (D : OriginalMorseData U g f₀ f₁) (D₀ : MorseChart 5 k hk c fiveModel g) :
    ∃S : RegularSphereChart D₀,
      (∃cs : ChartedSpace (EuclideanHalfSpace 4)
          (FullLevel U g (c+(handleRadius S.chart)^2/2)),
        let _ := cs
        IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c+(handleRadius S.chart)^2/2))) ∧
      (∃cs : ChartedSpace (EuclideanHalfSpace 4)
          (FullLevel U g (c-handleHeight S.chart)),
        let _ := cs
        IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c-handleHeight S.chart))) := by
  obtain ⟨S⟩ := exists_original_regular_sphere_chart D D₀
  have hu := regularSphereChart_upper_regular S
  have hl := regularSphereChart_lower_regular S
  obtain ⟨csu,hmu,_,_⟩ := exists_actual_full_level_smooth_structure U g D.smooth _
    (fun w _ => hu.1 w.val w.property) hu.2.1 hu.2.2
  obtain ⟨csl,hml,_,_⟩ := exists_actual_full_level_smooth_structure U g D.smooth _
    (fun w _ => hl.1 w.val w.property) hl.2.1 hl.2.2
  exact ⟨S,⟨csu,hmu⟩,⟨csl,hml⟩⟩

end Poincare4D.RegularMorseSphereLevels
