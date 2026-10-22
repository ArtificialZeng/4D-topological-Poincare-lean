import MonotoneConnectorTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorArc
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {O : Set (CappedCylinder (U:Set P))} {a b delta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}

theorem central_subset_enlarged (h : MonotoneArc g O a b delta gamma) :
    Icc a b⊆Icc (a-delta) (b+delta) := by
  intro t ht
  constructor <;> linarith [h.margin,ht.1,ht.2]

theorem central_mem_interior (h : MonotoneArc g O a b delta gamma)
    {t : ℝ} (ht : t∈Icc a b) : t∈interior (Icc (a-delta) (b+delta)) := by
  rw [interior_Icc]
  constructor <;> linarith [h.margin,ht.1,ht.2]

theorem arc_smoothAt (h : MonotoneArc g O a b delta gamma)
    {t : ℝ} (ht : t∈Icc a b) : ContMDiffAt 𝓘(ℝ,ℝ) nativeModel ∞ gamma t := by
  obtain ⟨J,hJ,hIJ,hs⟩ := h.smoothNear
  exact (hs t (hIJ (central_subset_enlarged h ht))).contMDiffAt
    (hJ.mem_nhds (hIJ (central_subset_enlarged h ht)))

theorem compact_trace (h : MonotoneArc g O a b delta gamma) :
    IsCompact (gamma '' Icc a b) :=
  isCompact_Icc.image_of_continuousOn (fun t ht=>(arc_smoothAt h ht).continuousAt.continuousWithinAt)

theorem height_injective (h : MonotoneArc g O a b delta gamma) :
    Set.InjOn gamma (Icc (a-delta) (b+delta)) := by
  intro s hs t ht he
  calc
    s=g (gamma s) := (h.height s hs).symm
    _=g (gamma t) := congrArg g he
    _=t := h.height t ht

theorem velocity_unit_rate (D₀ : OriginalMorseData U g f₀ f₁)
    (h : MonotoneArc g O a b delta gamma) {t : ℝ} (ht : t∈Icc a b) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) : ℝ)=1 := by
  have hg : MDifferentiableAt nativeModel 𝓘(ℝ,ℝ) g (gamma t) :=
    D₀.smooth.mdifferentiable (by simp) _
  have hc : MDifferentiableAt 𝓘(ℝ,ℝ) nativeModel gamma t :=
    (arc_smoothAt h ht).mdifferentiableAt (by simp)
  have he : (fun s=>g (gamma s))=ᶠ[𝓝 t] id := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (central_mem_interior h ht)] with s hs
    exact h.height s hs
  have hd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s=>g (gamma s)) t=
      ContinuousLinearMap.id ℝ ℝ := by
    rw [he.mfderiv_eq]
    exact mfderiv_id
  have hcomp := mfderiv_comp t hg hc
  have hp := congrArg (fun L=>L (1:ℝ)) hcomp
  simp only [Function.comp_def] at hp
  rw [hd] at hp
  exact hp.symm

#print axioms velocity_unit_rate
end Poincare4D.MonotoneConnectorArc
