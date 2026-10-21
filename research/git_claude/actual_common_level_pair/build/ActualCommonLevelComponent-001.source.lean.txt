import ActualCommonLevelPair
import ActualCommonLevelComponentTarget

/-!
# CL-W11-ACTUAL-COMMON-LEVEL: CP3

Proves `cp3Target` of `ActualCommonLevelComponentTarget` (frozen at `4cd75e9f9`) from CP2 and existing APIs:

* **Component environment.** `ComponentEnvironment U g m v₀` for the chosen resident `v₀ = bandBeltSphere … spherePoint3`
  comes from codex-3 `actualDETComponentTarget_holds`. The level regularity at `m` it needs is read off the SAME band
  `R`.
* **Belt lift.** The belt sphere lifts by `componentLift`, using connectedness of `S²` (`actualSphereTwo_connected`).
* **Attaching lift.** The attaching sphere lifts into the SAME `connectedComponent v₀` from an actual meeting
  `β₀ u = α₀ v`. Both spheres are connected, and the meeting point identifies their components. Nothing about
  component membership is assumed.
* **Corner chart.** `exists_actual_band_corner_chart` is applied to the zero parallel belt slice. That slice is the
  actual band belt sphere by the supplier's zero-section law (`zero_parallel_belt_eq`). The chart is re-centred at the
  actual meeting point (`cornerRecenter`). Chart injectivity on its source then shows that the two coordinate planes,
  which are the actual spheres, meet only at that point inside the chart (`corner_planes_meet_only_center`).

`[T2Space P]` and `[SecondCountableTopology P]` are explicit instance arguments; the supplier and the DET component API
require them.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCommonLevelPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open OriginalSmoothSphereTubes CountableMorseSupplier FramedSphereTransport RegularMorseSphereLevels
open ActualTransverseSphereCornerChart ActualDETLevelComponent TransverseSphereIntersections
open NormalTubeParallelTransversality

section Generic
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Transversality is a property of the maps; it transports along an equality of the first map. -/
theorem meetTransverseAt_congr_left [IsManifold (𝓡∂ 4) ∞ X] {e e' f : CellBoundary 3 → X} (he : e' = e)
    (u v : CellBoundary 3) (h : e u = f v) (ht : MeetTransverseAt e f u v h) :
    MeetTransverseAt e' f u v ((congrFun he u).trans h) := by
  subst he; exact ht

/-- The same corner chart, re-centred at an equal point. -/
def cornerRecenter {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O} {Q : Opens X}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q} {a : NormalBall r} {b : NormalBall s} {p q : X}
    (C : ActualCornerChart O T Q S a b p) (hpq : p = q) : ActualCornerChart O T Q S a b q :=
  { C with
    mem_source := hpq ▸ C.mem_source
    native_interior := hpq ▸ C.native_interior
    center_eq := hpq ▸ C.center_eq }

/-- Inside a corner chart, the two coordinate planes meet only at the centre. -/
theorem corner_planes_meet_only_center {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O} {Q : Opens X}
    {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q} {a : NormalBall r} {b : NormalBall s} {p : X}
    (C : ActualCornerChart O T Q S a b p) {x : X} (hx : x ∈ C.chart.source)
    (h1 : (C.chart x).1 = 0) (h2 : (C.chart x).2 = 0) : x = p := by
  apply C.chart.injOn hx C.mem_source
  rw [C.center_eq]
  exact Prod.ext h1 h2
end Generic

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

/-- The zero parallel slice of the band belt tube is the actual band belt sphere (supplier zero-section law). -/
theorem zero_parallel_belt_eq {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b : ℝ} {R : RegularBand U g a b} {c : ℝ}
    (D : MorseChart 5 2 two_le_five c fiveModel g) (hs : c+(handleRadius D)^2/2 ∈ Icc a b)
    (B : SmoothTransportFamily U g hg a b R) (t : ℝ) (ht : t ∈ Icc a b) :
    actualBandParallelBeltSphere D hs B t ht ⟨0, by simpa using beltNormalRadius_pos D⟩ =
      bandBeltSphere D hs B t ht :=
  bandBeltTube_zero_section D hs B t ht

variable [T2Space P] [SecondCountableTopology P]

/-- **CP3.** -/
theorem cp3Target_holds (f₀ : P→ℝ) (f₁ : U→ℝ) : cp3Target U g f₀ f₁ := by
  intro A c₂ c₃ D₂ D₃ G D₂' D₃' m
  obtain ⟨a, b, hs₂, hs₃, hm, ha, hb, hsub, -, -, -, R, B, hbelt, hatt, -, -, -, -⟩ :=
    cp2Target_holds f₀ f₁ A D₂ D₃ G
  let _ : ConnectedSpace (CellBoundary 3) := actualSphereTwo_connected
  let β₀ : C(CellBoundary 3, FullLevel U g m) :=
    ⟨bandBeltSphere D₂' hs₂ B m hm, (bandBeltSphere_closedEmbedding D₂' hs₂ B m hm).continuous⟩
  let α₀ : C(CellBoundary 3, FullLevel U g m) :=
    ⟨bandAttachingSphere D₃' hs₃ B m hm, (bandAttachingSphere_closedEmbedding D₃' hs₃ B m hm).continuous⟩
  refine ⟨a, b, hs₂, hs₃, hm, ha, hb, hsub, R, B, hbelt, hatt, ?_, ?_, ?_, ?_⟩
  · exact actualDETComponentTarget_holds P U g A.smooth m
      (fun w _ => R.native w.val (by rw [w.property]; exact hm))
      (fun p hp => R.bottom p (by rw [hp]; exact hm))
      (fun p hp => R.top p (by rw [hp]; exact hm)) _
  · exact ⟨componentLift β₀ spherePoint3,
      componentLift_isClosedEmbedding β₀ spherePoint3 (bandBeltSphere_closedEmbedding D₂' hs₂ B m hm),
      fun _ => rfl⟩
  · intro u v h
    have hcomp : ∀ w, α₀ w ∈ connectedComponent (β₀ spherePoint3) := by
      intro w
      have h1 : α₀ w ∈ connectedComponent (α₀ v) := map_mem_image_component α₀ v w
      have hy : β₀ u ∈ connectedComponent (β₀ spherePoint3) := map_mem_image_component β₀ spherePoint3 u
      have h2 : connectedComponent (α₀ v) = connectedComponent (β₀ spherePoint3) := by
        rw [show α₀ v = β₀ u from h.symm]
        exact (connectedComponent_eq hy).symm
      rw [h2] at h1
      exact h1
    refine ⟨⟨fun w => ⟨α₀ w, hcomp w⟩, α₀.continuous.subtype_mk _⟩, ?_, fun _ => rfl⟩
    exact Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal
      (bandAttachingSphere_closedEmbedding D₃' hs₃ B m hm)
  · intro _ _ O₂ O₃ T₂ T₃ z₂ z₃ u v h htrans
    have hzero := zero_parallel_belt_eq D₂' hs₂ B m hm
    have key := exists_actual_band_corner_chart (R := R) (hg := A.smooth) D₂' hs₂ D₃' hs₃ B m hm
      ⟨0, by simpa using beltNormalRadius_pos D₂'⟩ u v
    dsimp only at key
    obtain ⟨C, hC1, hC2⟩ := key ((congrFun hzero u).trans h) (meetTransverseAt_congr_left hzero u v h htrans)
    let C' := cornerRecenter C (congrFun hzero u)
    have hC1' : ∀ x ∈ C'.chart.source, (C'.chart x).1 = 0 ↔ x ∈ range (bandBeltSphere D₂' hs₂ B m hm) := by
      intro x hx
      have hrange : range (actualBandParallelBeltSphere D₂' hs₂ B m hm ⟨0, by simpa using beltNormalRadius_pos D₂'⟩) =
          range (bandBeltSphere D₂' hs₂ B m hm) := by rw [hzero]
      rw [← hrange]
      exact hC1 x hx
    refine ⟨C', hC1', hC2, ?_⟩
    intro x hx
    constructor
    · rintro ⟨hb', ha'⟩
      exact corner_planes_meet_only_center C' hx ((hC1' x hx).2 hb') ((hC2 x hx).2 ha')
    · rintro rfl
      exact ⟨⟨u, rfl⟩, ⟨v, h.symm⟩⟩

end Poincare4D.ActualCommonLevelPair

#print axioms Poincare4D.ActualCommonLevelPair.cp3Target_holds
