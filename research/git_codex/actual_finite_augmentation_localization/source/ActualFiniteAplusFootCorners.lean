import ActualFiniteIsolatedCharts
import ActualFootCornerPullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualFiniteAugmentationLocalization
open ActualRelativeHalfhandlePairQuotient
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


open NativeArcNormalLift ActualOpenHalfhandleFootPairChart ActualFootAdjoiningRegion
  ActualFootCornerStraightening ActualActiveSlotCoordinates ActualFootCornerPullback

/-- Actual SAME-bottom foot corner suppliers upgraded to the ENTIRE finite
Aplus. The selected B/whole labels are never replaced; wholeBox is a real
geometric point condition, not an Aplus or isolation certificate. -/
theorem exists_bottom_finite_Aplus_corner_charts (i : Ib)
    (hd0 : deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart (F.Sb i).chart (retainedSet R m) (F.Sb i).calibrated.base.radius c,
      (∀ z∈B.chart.source,B.chart z∈range (F.Sb i).calibrated.map ↔ wholeBox (F.Sb i).calibrated.base.radius c z) ∧
      ∀ z₀∈B.chart.source, wholeBox (F.Sb i).calibrated.base.radius c z₀ →
        ((∃n : Fin 3,z₀.1.2 n=(F.Sb i).calibrated.base.radius ∨ z₀.1.2 n= -(F.Sb i).calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ((0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) →
          ∃ φ : OpenPartialHomeomorph (CornerParameters (F.Sb i).calibrated.base.radius z₀) (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧ ∀y∈φ.source,φ y∈enlarged F ↔ y.1.1≤0) ∧
        (∀hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive (F.Sb i).calibrated.base.radius z₀ hzero
          ∃φ : OpenPartialHomeomorph (BoundaryCornerParameters (F.Sb i).calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧ ∀y∈φ.source,
              (φ y∈enlarged F ↔ y.val.1.1≤0) ∧
              ((B.chart.symm (φ y)).2=0 ↔ y.val.2 (inactiveClock (F.Sb i).calibrated.base.radius z₀ hroof)=0)) := by
  obtain ⟨B,hwhole,hcorners⟩ := ActualFootCornerPullback.Bottom.exists_actual_corner_charts
    (F.Sb i) hd0 hd1 c hc
  refine ⟨B,hwhole,?_⟩
  intro z₀ hz₀ hw hcorner
  have hown : B.chart z₀∈handleRange F (Sum.inl i) := (hwhole z₀ hz₀).mpr hw
  obtain ⟨hint,hzero⟩ := hcorners z₀ hz₀ hw.2 hcorner
  constructor
  · intro hclock
    obtain ⟨φ,hcenter,hφ⟩ := hint hclock
    refine ⟨isolatedChart F (Sum.inl i) φ,
      isolatedChart_keeps_own F (Sum.inl i) φ hown hcenter,?_⟩
    intro y hy
    exact (enlarged_iff_selected F (Sum.inl i) hy.2).trans (hφ y hy.1)
  · intro hz
    obtain ⟨φ,hcenter,hφ,hnative⟩ := hzero hz
    refine ⟨isolatedChart F (Sum.inl i) φ,
      isolatedChart_keeps_own F (Sum.inl i) φ hown hcenter,?_⟩
    intro y hy
    exact ⟨(enlarged_iff_selected F (Sum.inl i) hy.2).trans (hφ y hy.1),hnative y hy.1⟩

/-- Actual SAME-top foot corner suppliers upgraded to the ENTIRE finite
Aplus. The selected B/whole labels are never replaced; wholeBox is a real
geometric point condition, not an Aplus or isolation certificate. -/
theorem exists_top_finite_Aplus_corner_charts (j : Jt)
    (hd0 : deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.top_function ((Tt j).center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart (F.St j).chart (retainedSet R m) (F.St j).calibrated.base.radius c,
      (∀ z∈B.chart.source,B.chart z∈range (F.St j).calibrated.map ↔ wholeBox (F.St j).calibrated.base.radius c z) ∧
      ∀ z₀∈B.chart.source, wholeBox (F.St j).calibrated.base.radius c z₀ →
        ((∃n : Fin 3,z₀.1.2 n=(F.St j).calibrated.base.radius ∨ z₀.1.2 n= -(F.St j).calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ((0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) →
          ∃ φ : OpenPartialHomeomorph (CornerParameters (F.St j).calibrated.base.radius z₀) (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧ ∀y∈φ.source,φ y∈enlarged F ↔ y.1.1≤0) ∧
        (∀hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive (F.St j).calibrated.base.radius z₀ hzero
          ∃φ : OpenPartialHomeomorph (BoundaryCornerParameters (F.St j).calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧ ∀y∈φ.source,
              (φ y∈enlarged F ↔ y.val.1.1≤0) ∧
              ((B.chart.symm (φ y)).2=0 ↔ y.val.2 (inactiveClock (F.St j).calibrated.base.radius z₀ hroof)=0)) := by
  obtain ⟨B,hwhole,hcorners⟩ := ActualFootCornerPullback.Top.exists_actual_corner_charts
    (F.St j) hd0 hd1 c hc
  refine ⟨B,hwhole,?_⟩
  intro z₀ hz₀ hw hcorner
  have hown : B.chart z₀∈handleRange F (Sum.inr j) := (hwhole z₀ hz₀).mpr hw
  obtain ⟨hint,hzero⟩ := hcorners z₀ hz₀ hw.2 hcorner
  constructor
  · intro hclock
    obtain ⟨φ,hcenter,hφ⟩ := hint hclock
    refine ⟨isolatedChart F (Sum.inr j) φ,
      isolatedChart_keeps_own F (Sum.inr j) φ hown hcenter,?_⟩
    intro y hy
    exact (enlarged_iff_selected F (Sum.inr j) hy.2).trans (hφ y hy.1)
  · intro hz
    obtain ⟨φ,hcenter,hφ,hnative⟩ := hzero hz
    refine ⟨isolatedChart F (Sum.inr j) φ,
      isolatedChart_keeps_own F (Sum.inr j) φ hown hcenter,?_⟩
    intro y hy
    exact ⟨(enlarged_iff_selected F (Sum.inr j) hy.2).trans (hφ y hy.1),hnative y hy.1⟩

end Poincare4D.ActualFiniteAugmentationLocalization
