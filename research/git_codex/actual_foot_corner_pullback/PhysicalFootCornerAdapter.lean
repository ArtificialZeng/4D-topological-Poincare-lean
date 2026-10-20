import ActualFootCornerPullback
import ActualNativeHalfhandlePhysicalFaces

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootCornerPullback
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  NativeArcNormalLift NativeSmoothEndCollar ActualOpenHalfhandleFootPairChart
  ActualFootAdjoiningRegion ActualFootCornerStraightening ActualActiveSlotCoordinates
  ActualNativeHalfhandlePhysicalFaces

/-- Genuine open TARGET restriction, using the same map and actual inverse. -/
def restrictTarget {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph Y X) (V : Set X) (hV : IsOpen V) :
    OpenPartialHomeomorph Y X := (φ.symm.restrOpen V hV).symm

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- Literal original-W physical-face adapter for the ALREADY CONSTRUCTED
coherent physical record. No such clock law is inferred for arbitrary opaqueS.
The new tail face and physical face form two independent topological faces. -/
theorem exists_physical_corner_charts
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.smooth.chart (retainedSet R m) S.smooth.calibrated.base.radius c,
      ∀ z₀∈B.chart.source,
        (‖z₀.1.2‖≤S.smooth.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ((∃ i : Fin 3,z₀.1.2 i=S.smooth.calibrated.base.radius ∨
          z₀.1.2 i= -S.smooth.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ∀ hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive S.smooth.calibrated.base.radius z₀ hzero
          ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters S.smooth.calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧
            ∀ y∈φ.source,
              (φ y∈adjoiningUnion (retainedSet R m) (range S.smooth.calibrated.map) ↔ y.val.1.1≤0) ∧
              (φ y∈range (bottom (U:Set P)) ↔
                y.val.2 (inactiveClock S.smooth.calibrated.base.radius z₀ hroof)=0) ∧
              φ y∉range (top (U:Set P)) := by
  obtain ⟨B,_hwhole,hcharts⟩ := ActualFootCornerPullback.Bottom.exists_actual_corner_charts
    S.smooth hd0 hd1 c hc
  refine ⟨B,?_⟩
  intro z₀ hz₀ hbox hcorner hzero
  obtain ⟨φ,hcenter,hdomain,hnative⟩ := (hcharts z₀ hz₀ hbox hcorner).2 hzero
  let φ' := restrictTarget φ B.chart.target B.chart.open_target
  refine ⟨φ',⟨hcenter,B.chart.map_source hz₀⟩,?_⟩
  intro y hy
  have hyold : y∈φ.source := hy.1
  have hyB : φ y∈B.chart.target := hy.2
  have hp : B.chart.symm (φ y)∈B.chart.source := B.chart.map_target hyB
  have hfaces := ActualNativeHalfhandlePhysicalFaces.Bottom.faces_on_pair
    (ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_pos S.smooth.calibrated)
    (ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_lt_one S.smooth.calibrated)
    S.clock B (B.chart.symm (φ y)) hp
  have hinv : B.chart.toPartialEquiv (B.chart.symm.toPartialEquiv (φ y)) = φ y :=
    B.chart.right_inv hyB
  rw [hinv] at hfaces
  exact ⟨hdomain y hyold,hfaces.1.trans (hnative y hyold),hfaces.2⟩

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- Literal original-W physical-face adapter for the ALREADY CONSTRUCTED
coherent physical record. No such clock law is inferred for arbitrary opaqueS.
The new tail face and physical face form two independent topological faces. -/
theorem exists_physical_corner_charts
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.smooth.chart (retainedSet R m) S.smooth.calibrated.base.radius c,
      ∀ z₀∈B.chart.source,
        (‖z₀.1.2‖≤S.smooth.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ((∃ i : Fin 3,z₀.1.2 i=S.smooth.calibrated.base.radius ∨
          z₀.1.2 i= -S.smooth.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ∀ hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive S.smooth.calibrated.base.radius z₀ hzero
          ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters S.smooth.calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧
            ∀ y∈φ.source,
              (φ y∈adjoiningUnion (retainedSet R m) (range S.smooth.calibrated.map) ↔ y.val.1.1≤0) ∧
              (φ y∈range (top (U:Set P)) ↔
                y.val.2 (inactiveClock S.smooth.calibrated.base.radius z₀ hroof)=0) ∧
              φ y∉range (bottom (U:Set P)) := by
  obtain ⟨B,_hwhole,hcharts⟩ := ActualFootCornerPullback.Top.exists_actual_corner_charts
    S.smooth hd0 hd1 c hc
  refine ⟨B,?_⟩
  intro z₀ hz₀ hbox hcorner hzero
  obtain ⟨φ,hcenter,hdomain,hnative⟩ := (hcharts z₀ hz₀ hbox hcorner).2 hzero
  let φ' := restrictTarget φ B.chart.target B.chart.open_target
  refine ⟨φ',⟨hcenter,B.chart.map_source hz₀⟩,?_⟩
  intro y hy
  have hyold : y∈φ.source := hy.1
  have hyB : φ y∈B.chart.target := hy.2
  have hp : B.chart.symm (φ y)∈B.chart.source := B.chart.map_target hyB
  have hfaces := ActualNativeHalfhandlePhysicalFaces.Top.faces_on_pair
    (ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_pos S.smooth.calibrated)
    (ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_lt_one S.smooth.calibrated)
    S.clock B (B.chart.symm (φ y)) hp
  have hinv : B.chart.toPartialEquiv (B.chart.symm.toPartialEquiv (φ y)) = φ y :=
    B.chart.right_inv hyB
  rw [hinv] at hfaces
  exact ⟨hdomain y hyold,hfaces.1.trans (hnative y hyold),hfaces.2⟩

end Top

end Poincare4D.ActualFootCornerPullback
