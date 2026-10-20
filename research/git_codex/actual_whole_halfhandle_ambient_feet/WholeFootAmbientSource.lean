import ActualSmoothRetainedHalfhandle
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleAmbientFeet
open ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle
  ActualWholeHalfhandleNativeExtension NativeArcNormalLift NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart
  ActualClosedTailCompactRegion

abbrev FootParameters (r : ℝ) := Metric.closedBall (0 : Fin 3 → ℝ) r × unitInterval

def footAmbient {r : ℝ} (t : ℝ) (y : FootParameters r) : ArcEndParameters :=
  ((t, (y.1 : Fin 3 → ℝ)), halfClock y.2)

/-- Compactness extends source membership for the ENTIRE closed foot into a
uniform two-sided real time neighborhood, retaining roof and lateral labels. -/
theorem exists_uniform_foot_source
    {O : Set ArcEndParameters} (hO : IsOpen O) (r c : ℝ)
    (hfoot : ∀ y : FootParameters r, footAmbient c y ∈ O) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t - c| ≤ η → ∀ y : FootParameters r, footAmbient t y ∈ O := by
  let A : ℝ × FootParameters r → ArcEndParameters := fun z => footAmbient z.1 z.2
  have hA : Continuous A := by
    exact (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
      (halfClock_continuous.comp (continuous_snd.comp continuous_snd))
  let K : Set (ℝ × FootParameters r) := (fun y : FootParameters r => (c, y)) '' univ
  have hK : IsCompact K := isCompact_univ.image (continuous_const.prodMk continuous_id)
  have hKO : K ⊆ A ⁻¹' O := by
    rintro _ ⟨y, _, rfl⟩
    exact hfoot y
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open (hO.preimage hA) hKO
  let η : ℝ := min (δ / 2) (1 / 8)
  have hη : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hηδ : η ≤ δ := (min_le_left _ _).trans (half_le_self hδ.le)
  refine ⟨η, hη, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro t ht y
  change (t, y) ∈ A ⁻¹' O
  apply hthick
  exact Metric.mem_cthickening_of_dist_le (t, y) (c, y) δ K ⟨y, mem_univ _, rfl⟩
    (by simpa only [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg (t-c))]
      using ht.trans hηδ)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

theorem exists_ambient_foot_source (S : BottomSmoothRetainedHalfhandle R m C H)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t-c| ≤ η → ∀ y : FootParameters S.calibrated.base.radius,
        footAmbient t y ∈ S.chart.source := by
  apply exists_uniform_foot_source S.chart.open_source
  intro y
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  exact S.whole_source ((⟨c, hcI⟩, y.1), y.2)
end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

theorem exists_ambient_foot_source (S : TopSmoothRetainedHalfhandle R m C H)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t-c| ≤ η → ∀ y : FootParameters S.calibrated.base.radius,
        footAmbient t y ∈ S.chart.source := by
  apply exists_uniform_foot_source S.chart.open_source
  intro y
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  exact S.whole_source ((⟨c, hcI⟩, y.1), y.2)
end Top

end Poincare4D.ActualWholeHalfhandleAmbientFeet
