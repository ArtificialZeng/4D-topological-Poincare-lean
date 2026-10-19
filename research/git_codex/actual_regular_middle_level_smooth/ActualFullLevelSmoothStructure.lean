import ActualInteriorSmoothChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelSmooth
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Every point of the SAME full original level has actual smooth chart
data. The three original regularity conditions are consumed at the point,
without assuming any desired chart, extension, rank or compatibility. -/
theorem exists_actual_full_level_smooth_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p)=c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)
    (w : FullLevel U g c) :
    Nonempty (AmbientSmoothLevelChart nativeModel (fun x => g x=c) (actualEnds U) w) := by
  rcases nativeModel.isInteriorPoint_or_isBoundaryPoint w.val with hi|hb
  · exact exists_actual_interior_smooth_level_chart U g hg c w hi (hrI w hi)
  · have he : actualEnds U w.val := by
      change w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P))
      rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hb
    rcases he with ⟨p,hp⟩|⟨p,hp⟩
    · have hc : g (bottom (U : Set P) p)=c := by rw [hp]; exact w.property
      obtain ⟨C⟩ := exists_actual_bottom_smooth_level_chart U g hg c p hc (hrB p hc)
      have hw : (⟨bottom (U : Set P) p,hc⟩ : FullLevel U g c)=w := Subtype.ext hp
      exact ⟨hw ▸ C⟩
    · have hc : g (top (U : Set P) p)=c := by rw [hp]; exact w.property
      obtain ⟨C⟩ := exists_actual_top_smooth_level_chart U g hg c p hc (hrT p hc)
      have hw : (⟨top (U : Set P) p,hc⟩ : FullLevel U g c)=w := Subtype.ext hp
      exact ⟨hw ▸ C⟩

variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)

/-- The choice retains ALL actual smooth evidence, unlike the prior
checkpoint's explicitly topological-only chart choice. -/
def fullLevelSmoothChartData (w : FullLevel U g c) :
    AmbientSmoothLevelChart nativeModel (fun x => g x=c) (actualEnds U) w :=
  Classical.choice (exists_actual_full_level_smooth_chart U g hg c hrI hrB hrT w)

@[reducible] def actualFullLevelSmoothChartedSpace :
    ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c) :=
  ambientSmoothLevelChartedSpace nativeModel (fun x => g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT)

theorem actualFullLevel_isManifold :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    IsManifold (𝓡∂ 4) ∞ (FullLevel U g c) :=
  ambientSmoothLevel_isManifold nativeModel (fun x => g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT)

theorem actualFullLevel_native_inclusion_smooth :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    ContMDiff (𝓡∂ 4) nativeModel ∞
      (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) :=
  ambientSmoothLevel_inclusion_smooth nativeModel (fun x => g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT)

theorem actualFullLevel_boundary_iff (w : FullLevel U g c) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    (𝓡∂ 4).IsBoundaryPoint w ↔
      w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P)) :=
  ambientSmoothLevel_boundary_iff nativeModel (fun x => g x=c) (actualEnds U)
    (fullLevelSmoothChartData U g hg c hrI hrB hrT) w

include hg hrI hrB hrT in
/-- Complete actual regular-level-with-boundary supplier on the ORIGINAL W.
All geometric chart inputs are constructed internally from the original
smooth function and original three-stratum regularity. -/
theorem exists_actual_full_level_smooth_structure :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c),
      let _ := cs
      IsManifold (𝓡∂ 4) ∞ (FullLevel U g c) ∧
      ContMDiff (𝓡∂ 4) nativeModel ∞
        (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) ∧
      ∀ w : FullLevel U g c, (𝓡∂ 4).IsBoundaryPoint w ↔
        w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
  refine ⟨actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT,?_⟩
  exact ⟨actualFullLevel_isManifold U g hg c hrI hrB hrT,
    actualFullLevel_native_inclusion_smooth U g hg c hrI hrB hrT,
    actualFullLevel_boundary_iff U g hg c hrI hrB hrT⟩

end Poincare4D.ActualRegularMiddleLevelSmooth
