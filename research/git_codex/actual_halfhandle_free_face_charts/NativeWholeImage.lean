import PhysicalFootCornerAdapter
import ActualClosedCompactComponentDeletion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualHalfhandleFreeFaceCharts
open NativeArcNormalLift NativeSmoothEndCollar ActualWholeCalibratedHalfhandle
  ActualWholeHalfhandleNativeExtension ActualFootAdjoiningRegion
  ActualOpenHalfhandleFootPairChart ActualFootCornerPullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {r : ℝ}

theorem wholeAmbient_box (q : WholeHalfHandleDomain r) :
    (wholeAmbientParameters q).1.1∈Icc (0:ℝ) 1 ∧
    ‖(wholeAmbientParameters q).1.2‖≤r ∧ ((wholeAmbientParameters q).2:ℝ)≤1/2 := by
  refine ⟨q.1.1.property,?_,?_⟩
  · change ‖(q.1.2:Fin 3→ℝ)‖≤r
    simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.2.property
  · change (1/2:ℝ)*(q.2:ℝ)≤1/2
    nlinarith [q.2.property.2]

/-- Exact whole-image shape in the ORIGINAL selected native chart. -/
theorem native_whole_image_iff
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (F : WholeHalfHandleDomain r→X)
    (hwhole : ∀q : WholeHalfHandleDomain r,wholeAmbientParameters q∈old.source)
    (hmap : ∀q : WholeHalfHandleDomain r,old (wholeAmbientParameters q)=F q)
    (z : ArcEndParameters) (hz : z∈old.source) :
    old z∈range F ↔ z.1.1∈Icc (0:ℝ) 1 ∧ ‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2 := by
  constructor
  · rintro ⟨q,hq⟩
    have he : wholeAmbientParameters q=z := chart_source_injective old (hwhole q) hz
      ((hmap q).trans hq)
    simpa only [he] using wholeAmbient_box q
  · rintro ⟨ht,hn,hs⟩
    let q := wholeLabels z ht hn hs
    refine ⟨q,?_⟩
    rw [←hmap q,wholeAmbient_wholeLabels]

/-- Actual native source restricted to axial interior and the old retained
complement. Both restrictions are genuinely OPEN. -/
def freeNativeChart
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (A : Set X) (hA : IsClosed A) : OpenPartialHomeomorph ArcEndParameters X :=
  (restrictTarget old.toOpenPartialHomeomorph Aᶜ hA.isOpen_compl).restrOpen
    {z | 0<z.1.1 ∧ z.1.1<1}
    (by
      have hc : Continuous (fun z : ArcEndParameters=>z.1.1) := by fun_prop
      exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))

theorem freeNativeChart_source
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (A : Set X) (hA : IsClosed A) (z : ArcEndParameters) :
    z∈(freeNativeChart old A hA).source ↔
      (z∈old.source ∧ old z∉A) ∧ (0<z.1.1 ∧ z.1.1<1) := Iff.rfl

theorem freeNativeChart_whole_iff
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (A : Set X) (hA : IsClosed A) (F : WholeHalfHandleDomain r→X)
    (hwhole : ∀q : WholeHalfHandleDomain r,wholeAmbientParameters q∈old.source)
    (hmap : ∀q : WholeHalfHandleDomain r,old (wholeAmbientParameters q)=F q)
    (z : ArcEndParameters) (hz : z∈(freeNativeChart old A hA).source) :
    freeNativeChart old A hA z∈range F ↔ ‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2 := by
  have h := native_whole_image_iff old F hwhole hmap z hz.1.1
  exact h.trans (and_iff_right ⟨hz.2.1.le,hz.2.2.le⟩)

theorem freeNativeChart_not_retained
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (A : Set X) (hA : IsClosed A) (z : ArcEndParameters)
    (hz : z∈(freeNativeChart old A hA).source) : freeNativeChart old A hA z∉A := hz.1.2

end Poincare4D.ActualHalfhandleFreeFaceCharts
