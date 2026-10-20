import ActualFinitePhysicalHalfhandleFamily
import ActualFreeFaceCharts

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

/-- A concrete whole-image foot chart selected for the SAME chosen refined
member. Signed derivatives are original scalar data, not pair certificates. -/
def bottomWholeFoot (Q : FinitePhysicalRetainedFamily F)
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (i : Ib) (c : ℝ) (hc : c=0 ∨ c=1) :
    OpenFootPairChart (Q.bottom i).physical.smooth.chart (retainedSet R m)
      (Q.bottom i).physical.smooth.calibrated.base.radius c :=
  Classical.choose (ActualFootCornerPullback.Bottom.exists_actual_corner_charts
    (Q.bottom i).physical.smooth (hdb0 i) (hdb1 i) c hc)

/-- The exact wholeimage and local corner facts concern THAT selected chart,
not a second foot witness. The return proof type is inferred without erasure. -/
theorem bottomWholeFoot_spec (Q : FinitePhysicalRetainedFamily F)
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (i : Ib) (c : ℝ) (hc : c=0 ∨ c=1) :
      (∀ z∈(bottomWholeFoot Q hdb0 hdb1 i c hc).chart.source,(bottomWholeFoot Q hdb0 hdb1 i c hc).chart z∈range (Q.bottom i).physical.smooth.calibrated.map ↔ wholeBox (Q.bottom i).physical.smooth.calibrated.base.radius c z) ∧
      ∀ z₀∈(bottomWholeFoot Q hdb0 hdb1 i c hc).chart.source,
        (‖z₀.1.2‖≤(Q.bottom i).physical.smooth.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ((∃ n : Fin 3,z₀.1.2 n=(Q.bottom i).physical.smooth.calibrated.base.radius ∨
          z₀.1.2 n= -(Q.bottom i).physical.smooth.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ((0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) →
          ∃ φ : OpenPartialHomeomorph (CornerParameters (Q.bottom i).physical.smooth.calibrated.base.radius z₀)
              (CappedCylinder (U:Set P)),
            (bottomWholeFoot Q hdb0 hdb1 i c hc).chart z₀∈φ.target ∧
              ∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range (Q.bottom i).physical.smooth.calibrated.map) ↔ y.1.1≤0) ∧
        (∀ hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive (Q.bottom i).physical.smooth.calibrated.base.radius z₀ hzero
          ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters (Q.bottom i).physical.smooth.calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            (bottomWholeFoot Q hdb0 hdb1 i c hc).chart z₀∈φ.target ∧
            (∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range (Q.bottom i).physical.smooth.calibrated.map) ↔ y.val.1.1≤0) ∧
            ∀ y∈φ.source,((bottomWholeFoot Q hdb0 hdb1 i c hc).chart.symm (φ y)).2=0 ↔
              y.val.2 (inactiveClock (Q.bottom i).physical.smooth.calibrated.base.radius z₀ hroof)=0) :=
  Classical.choose_spec (ActualFootCornerPullback.Bottom.exists_actual_corner_charts
    (Q.bottom i).physical.smooth (hdb0 i) (hdb1 i) c hc)

def topWholeFoot (Q : FinitePhysicalRetainedFamily F)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1)
    (j : Jt) (c : ℝ) (hc : c=0 ∨ c=1) :
    OpenFootPairChart (Q.top j).physical.smooth.chart (retainedSet R m)
      (Q.top j).physical.smooth.calibrated.base.radius c :=
  Classical.choose (ActualFootCornerPullback.Top.exists_actual_corner_charts
    (Q.top j).physical.smooth (hdt0 j) (hdt1 j) c hc)

theorem topWholeFoot_spec (Q : FinitePhysicalRetainedFamily F)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1)
    (j : Jt) (c : ℝ) (hc : c=0 ∨ c=1) :
      (∀ z∈(topWholeFoot Q hdt0 hdt1 j c hc).chart.source,(topWholeFoot Q hdt0 hdt1 j c hc).chart z∈range (Q.top j).physical.smooth.calibrated.map ↔ wholeBox (Q.top j).physical.smooth.calibrated.base.radius c z) ∧
      ∀ z₀∈(topWholeFoot Q hdt0 hdt1 j c hc).chart.source,
        (‖z₀.1.2‖≤(Q.top j).physical.smooth.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ((∃ n : Fin 3,z₀.1.2 n=(Q.top j).physical.smooth.calibrated.base.radius ∨
          z₀.1.2 n= -(Q.top j).physical.smooth.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ((0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) →
          ∃ φ : OpenPartialHomeomorph (CornerParameters (Q.top j).physical.smooth.calibrated.base.radius z₀)
              (CappedCylinder (U:Set P)),
            (topWholeFoot Q hdt0 hdt1 j c hc).chart z₀∈φ.target ∧
              ∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range (Q.top j).physical.smooth.calibrated.map) ↔ y.1.1≤0) ∧
        (∀ hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive (Q.top j).physical.smooth.calibrated.base.radius z₀ hzero
          ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters (Q.top j).physical.smooth.calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            (topWholeFoot Q hdt0 hdt1 j c hc).chart z₀∈φ.target ∧
            (∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range (Q.top j).physical.smooth.calibrated.map) ↔ y.val.1.1≤0) ∧
            ∀ y∈φ.source,((topWholeFoot Q hdt0 hdt1 j c hc).chart.symm (φ y)).2=0 ↔
              y.val.2 (inactiveClock (Q.top j).physical.smooth.calibrated.base.radius z₀ hroof)=0) :=
  Classical.choose_spec (ActualFootCornerPullback.Top.exists_actual_corner_charts
    (Q.top j).physical.smooth (hdt0 j) (hdt1 j) c hc)

/-- The already selected wholeimage foot chart has literal original W-face
laws over its ENTIRE source. The actual Q member is kept unchanged. -/
theorem bottomWholeFoot_physical (Q : FinitePhysicalRetainedFamily F)
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (i : Ib) (c : ℝ) (hc : c=0 ∨ c=1) (z : ArcEndParameters)
    (hz : z∈(bottomWholeFoot Q hdb0 hdb1 i c hc).chart.source) :
    ((bottomWholeFoot Q hdb0 hdb1 i c hc).chart z∈range (bottom (U:Set P)) ↔z.2=0) ∧
    (bottomWholeFoot Q hdb0 hdb1 i c hc).chart z∉range (top (U:Set P)) :=
  ActualNativeHalfhandlePhysicalFaces.Bottom.faces_on_pair
    (ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_pos (Q.bottom i).physical.smooth.calibrated)
    (ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_lt_one (Q.bottom i).physical.smooth.calibrated)
    (Q.bottom i).physical.clock (bottomWholeFoot Q hdb0 hdb1 i c hc) z hz

theorem topWholeFoot_physical (Q : FinitePhysicalRetainedFamily F)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1)
    (j : Jt) (c : ℝ) (hc : c=0 ∨ c=1) (z : ArcEndParameters)
    (hz : z∈(topWholeFoot Q hdt0 hdt1 j c hc).chart.source) :
    ((topWholeFoot Q hdt0 hdt1 j c hc).chart z∈range (top (U:Set P)) ↔z.2=0) ∧
    (topWholeFoot Q hdt0 hdt1 j c hc).chart z∉range (bottom (U:Set P)) :=
  ActualNativeHalfhandlePhysicalFaces.Top.faces_on_pair
    (ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_pos (Q.top j).physical.smooth.calibrated)
    (ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_lt_one (Q.top j).physical.smooth.calibrated)
    (Q.top j).physical.clock (topWholeFoot Q hdt0 hdt1 j c hc) z hz

/-- Every local free-face API is specialized to the very SAME physical member
of Q. These are actual existential chart proofs, with geometric point inputs. -/
theorem bottomFreeInteriorCharts (Q : FinitePhysicalRetainedFamily F) (i : Ib) :
  ∀ (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.bottom i).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.bottom i).physical.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (_hs : 0<((wholeAmbientParameters q).2:ℝ)),
    ∃a : Active (Q.bottom i).physical.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (FreeFaceParameters (Q.bottom i).physical.smooth.calibrated.base.radius (wholeAmbientParameters q))
      (CappedCylinder (U:Set P)),
      (Q.bottom i).physical.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range (Q.bottom i).physical.smooth.calibrated.map ↔ y.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧ φ y∉range (top (U:Set P)) :=
  ActualHalfhandleFreeFaceCharts.Bottom.exists_free_interior_chart (Q.bottom i).physical

theorem topFreeInteriorCharts (Q : FinitePhysicalRetainedFamily F) (j : Jt) :
  ∀ (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.top j).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.top j).physical.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (_hs : 0<((wholeAmbientParameters q).2:ℝ)),
    ∃a : Active (Q.top j).physical.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (FreeFaceParameters (Q.top j).physical.smooth.calibrated.base.radius (wholeAmbientParameters q))
      (CappedCylinder (U:Set P)),
      (Q.top j).physical.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range (Q.top j).physical.smooth.calibrated.map ↔ y.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧ φ y∉range (bottom (U:Set P)) :=
  ActualHalfhandleFreeFaceCharts.Top.exists_free_interior_chart (Q.top j).physical

theorem bottomFreeZeroCharts (Q : FinitePhysicalRetainedFamily F) (i : Ib) :
  ∀ (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.bottom i).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.bottom i).physical.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hzero : (wholeAmbientParameters q).2=0),
    let hroof := ActiveFoot.physical_zero_roof_inactive (Q.bottom i).physical.smooth.calibrated.base.radius
      (wholeAmbientParameters q) hzero
    ∃a : Active (Q.bottom i).physical.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (BoundaryFreeFaceParameters (Q.bottom i).physical.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)
      (CappedCylinder (U:Set P)),
      (Q.bottom i).physical.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range (Q.bottom i).physical.smooth.calibrated.map ↔ y.val.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧
        (φ y∈range (bottom (U:Set P)) ↔
          y.val.2.2 (inactiveClock (Q.bottom i).physical.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)=0) ∧
        φ y∉range (top (U:Set P)) :=
  ActualHalfhandleFreeFaceCharts.Bottom.exists_free_zero_corner_chart (Q.bottom i).physical

theorem topFreeZeroCharts (Q : FinitePhysicalRetainedFamily F) (j : Jt) :
  ∀ (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.top j).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.top j).physical.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hzero : (wholeAmbientParameters q).2=0),
    let hroof := ActiveFoot.physical_zero_roof_inactive (Q.top j).physical.smooth.calibrated.base.radius
      (wholeAmbientParameters q) hzero
    ∃a : Active (Q.top j).physical.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (BoundaryFreeFaceParameters (Q.top j).physical.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)
      (CappedCylinder (U:Set P)),
      (Q.top j).physical.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range (Q.top j).physical.smooth.calibrated.map ↔ y.val.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧
        (φ y∈range (top (U:Set P)) ↔
          y.val.2.2 (inactiveClock (Q.top j).physical.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)=0) ∧
        φ y∉range (bottom (U:Set P)) :=
  ActualHalfhandleFreeFaceCharts.Top.exists_free_zero_corner_chart (Q.top j).physical

theorem bottomFreeWholeNeighborhood (Q : FinitePhysicalRetainedFamily F) (i : Ib) :
  ∀ (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hn : ‖(wholeAmbientParameters q).1.2‖<(Q.bottom i).physical.smooth.calibrated.base.radius)
    (_hs : ((wholeAmbientParameters q).2:ℝ)<1/2),
    ∃φ : OpenPartialHomeomorph ArcEndParameters (CappedCylinder (U:Set P)),
      (Q.bottom i).physical.smooth.calibrated.map q∈φ.target ∧ ∀z∈φ.source,
        φ z∈range (Q.bottom i).physical.smooth.calibrated.map ∧ φ z∉retainedSet R m ∧
        (φ z∈range (bottom (U:Set P)) ↔ z.2=0) ∧
        φ z∉range (top (U:Set P)) :=
  ActualHalfhandleFreeFaceCharts.Bottom.exists_free_whole_neighborhood_chart (Q.bottom i).physical

theorem topFreeWholeNeighborhood (Q : FinitePhysicalRetainedFamily F) (j : Jt) :
  ∀ (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hn : ‖(wholeAmbientParameters q).1.2‖<(Q.top j).physical.smooth.calibrated.base.radius)
    (_hs : ((wholeAmbientParameters q).2:ℝ)<1/2),
    ∃φ : OpenPartialHomeomorph ArcEndParameters (CappedCylinder (U:Set P)),
      (Q.top j).physical.smooth.calibrated.map q∈φ.target ∧ ∀z∈φ.source,
        φ z∈range (Q.top j).physical.smooth.calibrated.map ∧ φ z∉retainedSet R m ∧
        (φ z∈range (top (U:Set P)) ↔ z.2=0) ∧
        φ z∉range (bottom (U:Set P)) :=
  ActualHalfhandleFreeFaceCharts.Top.exists_free_whole_neighborhood_chart (Q.top j).physical

end Poincare4D.ActualPhysicalStageRefinement
