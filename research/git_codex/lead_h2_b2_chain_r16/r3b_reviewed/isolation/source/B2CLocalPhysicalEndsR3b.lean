import B2CSideEndTangencyR3b
import B2CIntrinsicOrderingR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

local notation "Ends" => range (bottom (U : Set P)) ∪ range (top (U : Set P))

def physicalNormalSpeedR3b (D : BoundaryData Z) (x : W U) : ℝ :=
  mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x (toNativeField D.Vref x)

/-- Reference physical-end data on the actual carrier. The only exterior
condition is a field germ across the active physical frontier. -/
structure B2CLocalPhysicalEndsR3b (A : AdmissibleInputR3 D) : Prop where
  marked : Ends ∩ Z.carrier ⊆ D.N
  lower_regular : ∀ x : P, bottom (U : Set P) x ∈ Z.carrier →
    D.base (bottom (U : Set P) x) ∈ Ioo A.δ (1-A.δ) →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : P => D.base (bottom (U : Set P) y)) x
  upper_regular : ∀ x : U, top (U : Set P) x ∈ Z.carrier →
    D.base (top (U : Set P) x) ∈ Ioo A.δ (1-A.δ) →
    ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun y : U => D.base (top (U : Set P) y)) x
  exterior_germ : ∀ x ∈ Ends ∩ frontier Z.carrier,
    D.base x ∈ Ioo A.δ (1-A.δ) →
    ∀ᶠ y in 𝓝 x, y ∈ Ends → y ∉ Z.carrier → physicalNormalSpeedR3b D y = 0

private theorem ends_eq_boundary : Ends = nativeModel.boundary (W U) :=
  (CappedBoundary.boundary_eq_ends (E := Euclidean4) U).symm

private theorem ref_tangent_on_marked_carrier {A : AdmissibleInputR3 D}
    (H : B2CLocalPhysicalEndsR3b A) {x : W U} (he : x ∈ Ends) (hZ : x ∈ Z.carrier)
    (hm : D.base x ∈ Ioo A.δ (1-A.δ)) : physicalNormalSpeedR3b D x = 0 := by
  have hN : x ∈ closure D.N := subset_closure (H.marked ⟨he,hZ⟩)
  have hs : x ∈ A.low ∪ A.high ∪ A.side := A.partition ▸ ⟨hN,hZ⟩
  rcases hs with (hl | hh) | hs
  · exact (not_le_of_gt hm.1 (A.low_height x hl)).elim
  · exact (not_le_of_gt hm.2 (A.high_height x hh)).elim
  · exact side_normal_speed_zeroR3b A hs
      ⟨A.δ_pos.trans hm.1,hm.2.trans (by linarith [A.δ_pos])⟩ he

private theorem state_reference_on_ends {A : AdmissibleInputR3 D}
    (H : B2CLocalPhysicalEndsR3b A) (S : MorseState D) (x : W U) (he : x ∈ Ends) :
    S.f x = D.base x := by
  by_cases hZ : x ∈ Z.carrier
  · exact S.fixed (H.marked ⟨he,hZ⟩)
  · obtain ⟨K,hK,hf⟩ := S.support
    exact hf (fun hx => hZ (interior_subset (hK.2 hx).1))

/-- Tangency along the interior physical overlap comes from the side fibers.
Reference regularity transfers on each whole physical face by literal equality. -/
def intrinsicEnds_of_local_referenceR3b {A : AdmissibleInputR3 D}
    (H : B2CLocalPhysicalEndsR3b A) : B2CIntrinsicEndSupplyR3b A := by
  intro S p q J
  let E : Set (W U) := {x | x ∈ Ends → physicalNormalSpeedR3b D x = 0}
  have band_mid {x : W U} (hx : S.val.f x ∈ Icc J.a J.b) :
      S.val.f x ∈ Ioo A.δ (1-A.δ) := ⟨J.a_in.trans_le hx.1,hx.2.trans_lt J.b_in⟩
  refine ⟨?_,?_,interior E,isOpen_interior,?_,?_⟩
  · intro x hx
    have hEq : (fun y : P => S.val.f (bottom (U : Set P) y)) =
        (fun y : P => D.base (bottom (U : Set P) y)) :=
      funext (fun y => state_reference_on_ends H S.val _ (Or.inl (mem_range_self y)))
    rw [hEq]
    apply H.lower_regular x hx.1
    rw [← state_reference_on_ends H S.val _ (Or.inl (mem_range_self x))]
    exact band_mid hx.2
  · intro x hx
    have hEq : (fun y : U => S.val.f (top (U : Set P) y)) =
        (fun y : U => D.base (top (U : Set P) y)) :=
      funext (fun y => state_reference_on_ends H S.val _ (Or.inr (mem_range_self y)))
    rw [hEq]
    apply H.upper_regular x hx.1
    rw [← state_reference_on_ends H S.val _ (Or.inr (mem_range_self x))]
    exact band_mid hx.2
  · intro x hx
    change x ∈ interior E
    rw [mem_interior_iff_mem_nhds]
    have hm : D.base x ∈ Ioo A.δ (1-A.δ) :=
      b2c_band_height_eq_closed S.val hx.2 ▸ band_mid hx.1.2
    have hMid : ∀ᶠ y in 𝓝 x, D.base y ∈ Ioo A.δ (1-A.δ) :=
      D.smooth.continuous.continuousAt (Ioo_mem_nhds hm.1 hm.2)
    by_cases he : x ∈ Ends
    · by_cases hi : x ∈ interior Z.carrier
      · have hZ : ∀ᶠ y in 𝓝 x, y ∈ Z.carrier := mem_interior_iff_mem_nhds.mp hi
        filter_upwards [hMid,hZ] with y hy hz hye
        exact ref_tangent_on_marked_carrier H hye hz hy
      · have hFront : x ∈ frontier Z.carrier := ⟨subset_closure hx.1.1,hi⟩
        filter_upwards [hMid,H.exterior_germ x ⟨he,hFront⟩ hm] with y hy hext hye
        by_cases hzy : y ∈ Z.carrier
        · exact ref_tangent_on_marked_carrier H hye hzy hy
        · exact hext hye hzy
    · have hi : x ∈ nativeModel.interior (W U) := by
        apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
        change x ∉ nativeModel.boundary (W U)
        rwa [← ends_eq_boundary]
      filter_upwards [(nativeModel.isOpen_interior (n := ∞) (by simp)).mem_nhds hi] with y hy hye
      have hbound : y ∈ nativeModel.boundary (W U) :=
        (ends_eq_boundary (U := U)) ▸ hye
      exact ((nativeModel.isInteriorPoint_iff_not_isBoundaryPoint y).mp hy hbound).elim
  · intro x hx he
    exact (interior_subset hx) he

end Poincare4D.B2S.StandaloneR3b
