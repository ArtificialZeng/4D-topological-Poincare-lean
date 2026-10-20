import StrictFootInterior
import FreeFaceChartConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualStrictHalfhandleInterior
open NativeArcNormalLift ActualWholeCalibratedHalfhandle
  ActualWholeHalfhandleNativeExtension ActualHalfhandleFreeFaceCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {r : ℝ}

/-- Consume the existing free-whole-neighborhood chart directly. The entire
open target lies in the SAME whole image, including at native clock zero. -/
theorem free_whole_mem_interior
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (F : WholeHalfHandleDomain r→X)
    (hsource : ∀ q : WholeHalfHandleDomain r, wholeAmbientParameters q∈old.source)
    (hmap : ∀ q, old (wholeAmbientParameters q)=F q)
    (q : WholeHalfHandleDomain r)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hn : ‖(q.1.2:Fin 3→ℝ)‖<r) (hs : (q.2:ℝ)<1) :
    F q∈interior (range F) := by
  have hz : wholeAmbientParameters q∈(freeNativeChart old ∅ isClosed_empty).source := by
    exact ⟨⟨hsource q,Set.notMem_empty _⟩,ht⟩
  have hs' : ((wholeAmbientParameters q).2:ℝ)<1/2 := by
    change (1/2:ℝ)*(q.2:ℝ)<1/2
    linarith
  obtain ⟨φ,hcenter,hφ⟩ := exists_free_whole_neighborhood isClosed_empty
    (native_whole_image_iff old F hsource hmap)
    (wholeAmbientParameters q) hz hn hs'
  have hsub : φ.target⊆range F := by
    intro x hx
    have hh := (hφ (φ.symm x) (φ.map_target hx)).2.1
    rwa [φ.right_inv hx] at hh
  rw [hmap] at hcenter
  exact interior_maximal hsub φ.open_target hcenter

end Poincare4D.ActualStrictHalfhandleInterior
