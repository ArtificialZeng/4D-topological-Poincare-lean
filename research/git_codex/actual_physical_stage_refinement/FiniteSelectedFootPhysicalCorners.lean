import FinitePhysicalLocalCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualPhysicalStageRefinement
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualClosedTailCompactRegion ActualSmoothRetainedHalfhandle
  ActualWholeHalfhandleTailAdjunction ActualFiniteSmoothRetainedHalfhandles
  ActualNativeHalfhandlePhysicalFaces NativeArcNormalLift ActualOpenHalfhandleFootPairChart
  ActualFinitePhysicalHalfhandleFamily ActualFootCornerStraightening ActualActiveSlotCoordinates
  ActualFootAdjoiningRegion ActualFootCornerPullback ActualHalfhandleFreeFaceCharts
  ActualWholeHalfhandleNativeExtension

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}
variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt] {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
  {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
  {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
    {x | ProperCobordism.bottom (U:Set P) x ∈ retainedSet R m}}
  {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (ProperCobordism.bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
  {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
  {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
    {x | ProperCobordism.top (U:Set P) x ∈ retainedSet R m}}
  {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (ProperCobordism.top (U:Set P))}


variable {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}
omit [Fintype Ib] [Fintype Jt]


/-- Physical two-face corner consumer for the ACTUAL selected wholefoot B.
The same B, Q member and whole-image choice are kept throughout. -/
theorem bottomWholeFoot_physical_corner (Q : FinitePhysicalRetainedFamily F)
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (i : Ib) (c : ℝ) (hc : c=0 ∨ c=1) (z₀ : ArcEndParameters)
    (hz₀ : z₀∈(bottomWholeFoot Q hdb0 hdb1 i c hc).chart.source)
    (hbox : ‖z₀.1.2‖≤(Q.bottom i).physical.smooth.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2)
    (hcorner : (∃n : Fin 3,z₀.1.2 n=(Q.bottom i).physical.smooth.calibrated.base.radius ∨
      z₀.1.2 n= -(Q.bottom i).physical.smooth.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2)
    (hzero : z₀.2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive (Q.bottom i).physical.smooth.calibrated.base.radius z₀ hzero
    ∃φ : OpenPartialHomeomorph (BoundaryCornerParameters (Q.bottom i).physical.smooth.calibrated.base.radius z₀ hroof)
      (CappedCylinder (U:Set P)),
      (bottomWholeFoot Q hdb0 hdb1 i c hc).chart z₀∈φ.target ∧ ∀y∈φ.source,
        (φ y∈adjoiningUnion (retainedSet R m) (range (Q.bottom i).physical.smooth.calibrated.map) ↔ y.val.1.1≤0) ∧
        (φ y∈range (bottom (U:Set P)) ↔
          y.val.2 (inactiveClock (Q.bottom i).physical.smooth.calibrated.base.radius z₀ hroof)=0) ∧
        φ y∉range (top (U:Set P)) := by
  let B := bottomWholeFoot Q hdb0 hdb1 i c hc
  obtain ⟨φ,hcenter,hdomain,hnative⟩ :=
    ((bottomWholeFoot_spec Q hdb0 hdb1 i c hc).2 z₀ hz₀ hbox hcorner).2 hzero
  let φ' := restrictTarget φ B.chart.target B.chart.open_target
  refine ⟨φ',⟨hcenter,B.chart.map_source hz₀⟩,?_⟩
  intro y hy
  have hyB : φ y∈B.chart.target := hy.2
  have hp : B.chart.symm (φ y)∈B.chart.source := B.chart.map_target hyB
  have hf := bottomWholeFoot_physical Q hdb0 hdb1 i c hc (B.chart.symm (φ y)) hp
  have hi : B.chart.toPartialEquiv (B.chart.symm.toPartialEquiv (φ y))=φ y :=
    B.chart.right_inv hyB
  rw [hi] at hf
  exact ⟨hdomain y hy.1,hf.1.trans (hnative y hy.1),hf.2⟩

/-- Physical two-face corner consumer for the ACTUAL selected wholefoot B.
The same B, Q member and whole-image choice are kept throughout. -/
theorem topWholeFoot_physical_corner (Q : FinitePhysicalRetainedFamily F)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1)
    (j : Jt) (c : ℝ) (hc : c=0 ∨ c=1) (z₀ : ArcEndParameters)
    (hz₀ : z₀∈(topWholeFoot Q hdt0 hdt1 j c hc).chart.source)
    (hbox : ‖z₀.1.2‖≤(Q.top j).physical.smooth.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2)
    (hcorner : (∃n : Fin 3,z₀.1.2 n=(Q.top j).physical.smooth.calibrated.base.radius ∨
      z₀.1.2 n= -(Q.top j).physical.smooth.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2)
    (hzero : z₀.2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive (Q.top j).physical.smooth.calibrated.base.radius z₀ hzero
    ∃φ : OpenPartialHomeomorph (BoundaryCornerParameters (Q.top j).physical.smooth.calibrated.base.radius z₀ hroof)
      (CappedCylinder (U:Set P)),
      (topWholeFoot Q hdt0 hdt1 j c hc).chart z₀∈φ.target ∧ ∀y∈φ.source,
        (φ y∈adjoiningUnion (retainedSet R m) (range (Q.top j).physical.smooth.calibrated.map) ↔ y.val.1.1≤0) ∧
        (φ y∈range (top (U:Set P)) ↔
          y.val.2 (inactiveClock (Q.top j).physical.smooth.calibrated.base.radius z₀ hroof)=0) ∧
        φ y∉range (bottom (U:Set P)) := by
  let B := topWholeFoot Q hdt0 hdt1 j c hc
  obtain ⟨φ,hcenter,hdomain,hnative⟩ :=
    ((topWholeFoot_spec Q hdt0 hdt1 j c hc).2 z₀ hz₀ hbox hcorner).2 hzero
  let φ' := restrictTarget φ B.chart.target B.chart.open_target
  refine ⟨φ',⟨hcenter,B.chart.map_source hz₀⟩,?_⟩
  intro y hy
  have hyB : φ y∈B.chart.target := hy.2
  have hp : B.chart.symm (φ y)∈B.chart.source := B.chart.map_target hyB
  have hf := topWholeFoot_physical Q hdt0 hdt1 j c hc (B.chart.symm (φ y)) hp
  have hi : B.chart.toPartialEquiv (B.chart.symm.toPartialEquiv (φ y))=φ y :=
    B.chart.right_inv hyB
  rw [hi] at hf
  exact ⟨hdomain y hy.1,hf.1.trans (hnative y hy.1),hf.2⟩

end Poincare4D.ActualPhysicalStageRefinement
