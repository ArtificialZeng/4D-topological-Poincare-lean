import FiniteSelectedFootPhysicalCorners
import OriginalStageDerivativeSigns
import OriginalStageFamilyBinding

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualPhysicalStageRefinement
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse
  ActualWholeCalibratedHalfhandle ActualWholeHalfhandleTailAdjunction
  ActualFiniteSmoothRetainedHalfhandles ActualFinitePhysicalHalfhandleFamily
  ActualPhysicalForestConnectivity ActualFiniteBoundaryComponentSelection
  ActualOpenHalfhandleFootPairChart NativeArcNormalLift
  ActualFootAdjoiningRegion ActualFootCornerStraightening ActualActiveSlotCoordinates
  ActualFootCornerPullback ActualHalfhandleFreeFaceCharts ActualWholeHalfhandleNativeExtension

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {low mid deep : ℕ} {hmd : mid≤deep}

/-- Internal physical refinement of the EXACT old D-stage family. The old G
is only the source witness; the actual new members are the proven shrink. -/
def physicalRefinement (D : FiniteStageGeometry R low mid deep hmd) :
    FinitePhysicalRetainedFamily (stageFamily D) :=
  Classical.choice (exists_finite_physical_refinement (stageFamily D))

/-- The new family is defined on exactly the coherent members of that Q. -/
def physicalFamily (D : FiniteStageGeometry R low mid deep hmd) :=
  (physicalRefinement D).family

/-- Actual downstream enlarged tail. This is a NEW set; only its inclusion
in D.Aplus and its exact two physical traces are proved. -/
def Aphys (D : FiniteStageGeometry R low mid deep hmd) : Set (CappedCylinder (U:Set P)) :=
  Aplus R mid (fun i=>((physicalFamily D).Sb i).calibrated)
    (fun j=>((physicalFamily D).St j).calibrated)

theorem Aphys_closed (D : FiniteStageGeometry R low mid deep hmd) : IsClosed (Aphys D) :=
  (physicalFamily D).isClosed

theorem middle_subset_Aphys (D : FiniteStageGeometry R low mid deep hmd) :
    retainedSet R mid⊆Aphys D := (physicalFamily D).old_subset

theorem deep_subset_Aphys (D : FiniteStageGeometry R low mid deep hmd) :
    retainedSet R deep⊆Aphys D :=
  (original_retained_stage_antitone R hmd).trans (middle_subset_Aphys D)

theorem Aphys_subset_original (D : FiniteStageGeometry R low mid deep hmd) :
    Aphys D⊆D.Aplus := by
  rw [←stageFamily_Aplus D]
  exact (physicalRefinement D).Aplus_subset

theorem Aphys_subset_lower (D : FiniteStageGeometry R low mid deep hmd) (hlo : low≤mid) :
    Aphys D⊆retainedSet R low := (Aphys_subset_original D).trans (D.Aplus_subset_lower hlo)

theorem Aphys_bottom_trace (D : FiniteStageGeometry R low mid deep hmd) :
    bottom (U:Set P) ⁻¹' Aphys D=bottom (U:Set P) ⁻¹' D.Aplus := by
  rw [←stageFamily_Aplus D]
  exact (physicalRefinement D).bottom_trace_eq_old

theorem Aphys_top_trace (D : FiniteStageGeometry R low mid deep hmd) :
    top (U:Set P) ⁻¹' Aphys D=top (U:Set P) ⁻¹' D.Aplus := by
  rw [←stageFamily_Aplus D]
  exact (physicalRefinement D).top_trace_eq_old

/-- ALL original deep bottom points keep the exact old JoinedIn relation,
by equality of literal physical traces, not by reversing wholeimage inclusion. -/
theorem Aphys_bottom_uniform_connectivity (D : FiniteStageGeometry R low mid deep hmd)
    (x y : physicalTrace R (bottom (U:Set P)) deep)
    (hxy : physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk x)=
      physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk y)) :
    JoinedIn (bottom (U:Set P) ⁻¹' Aphys D) x.val y.val := by
  rw [Aphys_bottom_trace D]
  exact D.bottom_uniform_connectivity x y hxy

theorem Aphys_top_uniform_connectivity (D : FiniteStageGeometry R low mid deep hmd)
    (x y : physicalTrace R (top (U:Set P)) deep)
    (hxy : physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk x)=
      physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk y)) :
    JoinedIn (top (U:Set P) ⁻¹' Aphys D) x.val y.val := by
  rw [Aphys_top_trace D]
  exact D.top_uniform_connectivity x y hxy

theorem physical_bottom_base_eq (D : FiniteStageGeometry R low mid deep hmd) (i : BottomIndex D) :
    ((physicalFamily D).Sb i).calibrated.base=(D.bottom_geometry.G i).calibrated.base :=
  (physicalRefinement D).bottom_base_eq i

theorem physical_top_base_eq (D : FiniteStageGeometry R low mid deep hmd) (j : TopIndex D) :
    ((physicalFamily D).St j).calibrated.base=(D.top_geometry.G j).calibrated.base :=
  (physicalRefinement D).top_base_eq j

/-- Actual selected foot chart of the new Q. Original R and C.pieces supply
both derivative signs internally; no new scalar/sign certificate is input. -/
def stageBottomFoot (D : FiniteStageGeometry R low mid deep hmd)
    (i : BottomIndex D) (c : ℝ) (hc : c=0 ∨ c=1) :=
  bottomWholeFoot (physicalRefinement D)
    (fun x=>(bottomStageDerivativeSigns D x).1)
    (fun x=>(bottomStageDerivativeSigns D x).2) i c hc

def stageTopFoot (D : FiniteStageGeometry R low mid deep hmd)
    (j : TopIndex D) (c : ℝ) (hc : c=0 ∨ c=1) :=
  topWholeFoot (physicalRefinement D)
    (fun x=>(topStageDerivativeSigns D x).1)
    (fun x=>(topStageDerivativeSigns D x).2) j c hc

theorem stageBottomFoot_whole (D : FiniteStageGeometry R low mid deep hmd)
    (i : BottomIndex D) (c : ℝ) (hc : c=0 ∨ c=1) :
    ∀z∈(stageBottomFoot D i c hc).chart.source,
      (stageBottomFoot D i c hc).chart z∈range ((physicalFamily D).Sb i).calibrated.map ↔
        wholeBox ((physicalFamily D).Sb i).calibrated.base.radius c z :=
  (bottomWholeFoot_spec (physicalRefinement D)
    (fun x=>(bottomStageDerivativeSigns D x).1)
    (fun x=>(bottomStageDerivativeSigns D x).2) i c hc).1

theorem stageTopFoot_whole (D : FiniteStageGeometry R low mid deep hmd)
    (j : TopIndex D) (c : ℝ) (hc : c=0 ∨ c=1) :
    ∀z∈(stageTopFoot D j c hc).chart.source,
      (stageTopFoot D j c hc).chart z∈range ((physicalFamily D).St j).calibrated.map ↔
        wholeBox ((physicalFamily D).St j).calibrated.base.radius c z :=
  (topWholeFoot_spec (physicalRefinement D)
    (fun x=>(topStageDerivativeSigns D x).1)
    (fun x=>(topStageDerivativeSigns D x).2) j c hc).1

theorem stageBottomFoot_physical (D : FiniteStageGeometry R low mid deep hmd)
    (i : BottomIndex D) (c : ℝ) (hc : c=0 ∨ c=1) (z : ArcEndParameters)
    (hz : z∈(stageBottomFoot D i c hc).chart.source) :
    ((stageBottomFoot D i c hc).chart z∈range (bottom (U:Set P)) ↔z.2=0) ∧
      (stageBottomFoot D i c hc).chart z∉range (top (U:Set P)) :=
  bottomWholeFoot_physical (physicalRefinement D)
    (fun x=>(bottomStageDerivativeSigns D x).1)
    (fun x=>(bottomStageDerivativeSigns D x).2) i c hc z hz

theorem stageTopFoot_physical (D : FiniteStageGeometry R low mid deep hmd)
    (j : TopIndex D) (c : ℝ) (hc : c=0 ∨ c=1) (z : ArcEndParameters)
    (hz : z∈(stageTopFoot D j c hc).chart.source) :
    ((stageTopFoot D j c hc).chart z∈range (top (U:Set P)) ↔z.2=0) ∧
      (stageTopFoot D j c hc).chart z∉range (bottom (U:Set P)) :=
  topWholeFoot_physical (physicalRefinement D)
    (fun x=>(topStageDerivativeSigns D x).1)
    (fun x=>(topStageDerivativeSigns D x).2) j c hc z hz



/-- At the SAME selected bottom wholefoot B, the active physical corner chart
straightens the actual adjoining union and the literal W boundary together. -/
theorem stageBottomFoot_physical_corner (D : FiniteStageGeometry R low mid deep hmd)
    (i : BottomIndex D) (c : ℝ) (hc : c=0 ∨ c=1) (z₀ : ArcEndParameters)
    (hz₀ : z₀∈(stageBottomFoot D i c hc).chart.source)
    (hbox : ‖z₀.1.2‖≤((physicalFamily D).Sb i).calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2)
    (hcorner : (∃n : Fin 3,z₀.1.2 n=((physicalFamily D).Sb i).calibrated.base.radius ∨
      z₀.1.2 n= -((physicalFamily D).Sb i).calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2)
    (hzero : z₀.2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive ((physicalFamily D).Sb i).calibrated.base.radius z₀ hzero
    ∃φ : OpenPartialHomeomorph (BoundaryCornerParameters ((physicalFamily D).Sb i).calibrated.base.radius z₀ hroof)
      (CappedCylinder (U:Set P)),
      (stageBottomFoot D i c hc).chart z₀∈φ.target ∧ ∀y∈φ.source,
        (φ y∈adjoiningUnion (retainedSet R mid) (range ((physicalFamily D).Sb i).calibrated.map) ↔ y.val.1.1≤0) ∧
        (φ y∈range (bottom (U:Set P)) ↔
          y.val.2 (inactiveClock ((physicalFamily D).Sb i).calibrated.base.radius z₀ hroof)=0) ∧
        φ y∉range (top (U:Set P)) :=
  bottomWholeFoot_physical_corner (physicalRefinement D)
    (fun x=>(bottomStageDerivativeSigns D x).1)
    (fun x=>(bottomStageDerivativeSigns D x).2) i c hc z₀ hz₀ hbox hcorner hzero

/-- The corresponding SAME-chart physical corner at the top U-valued end. -/
theorem stageTopFoot_physical_corner (D : FiniteStageGeometry R low mid deep hmd)
    (j : TopIndex D) (c : ℝ) (hc : c=0 ∨ c=1) (z₀ : ArcEndParameters)
    (hz₀ : z₀∈(stageTopFoot D j c hc).chart.source)
    (hbox : ‖z₀.1.2‖≤((physicalFamily D).St j).calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2)
    (hcorner : (∃n : Fin 3,z₀.1.2 n=((physicalFamily D).St j).calibrated.base.radius ∨
      z₀.1.2 n= -((physicalFamily D).St j).calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2)
    (hzero : z₀.2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive ((physicalFamily D).St j).calibrated.base.radius z₀ hzero
    ∃φ : OpenPartialHomeomorph (BoundaryCornerParameters ((physicalFamily D).St j).calibrated.base.radius z₀ hroof)
      (CappedCylinder (U:Set P)),
      (stageTopFoot D j c hc).chart z₀∈φ.target ∧ ∀y∈φ.source,
        (φ y∈adjoiningUnion (retainedSet R mid) (range ((physicalFamily D).St j).calibrated.map) ↔ y.val.1.1≤0) ∧
        (φ y∈range (top (U:Set P)) ↔
          y.val.2 (inactiveClock ((physicalFamily D).St j).calibrated.base.radius z₀ hroof)=0) ∧
        φ y∉range (bottom (U:Set P)) :=
  topWholeFoot_physical_corner (physicalRefinement D)
    (fun x=>(topStageDerivativeSigns D x).1)
    (fun x=>(topStageDerivativeSigns D x).2) j c hc z₀ hz₀ hbox hcorner hzero

/-- The precise old-stage relation control survives on the actual refined
carrier. The two carriers are not identified: only inclusion and both exact
physical boundary traces are part of this contract. -/
def PhysicalStageControl (D : FiniteStageGeometry R low mid deep hmd) : Prop :=
  IsClosed (Aphys D) ∧
  retainedSet R mid⊆Aphys D ∧
  retainedSet R deep⊆Aphys D ∧
  Aphys D⊆D.Aplus ∧
  Aphys D⊆retainedSet R low ∧
  bottom (U:Set P) ⁻¹' Aphys D=bottom (U:Set P) ⁻¹' D.Aplus ∧
  top (U:Set P) ⁻¹' Aphys D=top (U:Set P) ⁻¹' D.Aplus ∧
  (∀ x y : physicalTrace R (bottom (U:Set P)) deep,
    physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk x)=
      physicalComponentToW R (bottom (U:Set P)) deep (ConnectedComponents.mk y) →
    JoinedIn (bottom (U:Set P) ⁻¹' Aphys D) x.val y.val) ∧
  (∀ x y : physicalTrace R (top (U:Set P)) deep,
    physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk x)=
      physicalComponentToW R (top (U:Set P)) deep (ConnectedComponents.mk y) →
    JoinedIn (top (U:Set P) ⁻¹' Aphys D) x.val y.val)

theorem physical_stage_control (D : FiniteStageGeometry R low mid deep hmd)
    (hlo : low≤mid) : PhysicalStageControl D :=
  ⟨Aphys_closed D,middle_subset_Aphys D,deep_subset_Aphys D,Aphys_subset_original D,
    Aphys_subset_lower D hlo,Aphys_bottom_trace D,Aphys_top_trace D,
    Aphys_bottom_uniform_connectivity D,Aphys_top_uniform_connectivity D⟩

/-- From the SAME original R alone, retain the original protected j/k and
finite D witnesses, and refine those very families to actual physical members.
The original D-control AND new physical control both hold. No free sign,
coherence, corner or desired connectivity premise is introduced. This is not
relative handle exchange, global pi0 isomorphism, DET or a product theorem. -/
theorem exists_original_physical_stage_refinement (R : OriginalRealization U) :
    ∃ j k : ℕ→ℕ, j 0=0 ∧ StrictMono j ∧ (∀m : ℕ,∃n : ℕ,m<j n) ∧
      ∃hjk : ∀n : ℕ,j n<k n ∧ k n<j (n+1),
      ∀n : ℕ,∃D : FiniteStageGeometry R (j n) (k n) (j (n+1)) (hjk n).2.le,
        FiniteStageControl R D ∧ PhysicalStageControl D := by
  obtain ⟨j,k,hj0,hjmono,hjcofinal,hjk,hsupply⟩ := exists_original_finite_pi0_augmentation R
  refine ⟨j,k,hj0,hjmono,hjcofinal,hjk,?_⟩
  intro n
  obtain ⟨D,hD⟩ := hsupply n
  exact ⟨D,hD,physical_stage_control D (hjk n).1.le⟩



/-- Existing geometric free-face chart specialized to the SAME actual D refinement. -/
theorem stageBottomFreeInteriorCharts (D : FiniteStageGeometry R low mid deep hmd) (i : BottomIndex D) :
  ∀ (q : WholeHalfHandleDomain ((physicalFamily D).Sb i).calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=((physicalFamily D).Sb i).calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -((physicalFamily D).Sb i).calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (_hs : 0<((wholeAmbientParameters q).2:ℝ)),
    ∃a : Active ((physicalFamily D).Sb i).calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (FreeFaceParameters ((physicalFamily D).Sb i).calibrated.base.radius (wholeAmbientParameters q))
      (CappedCylinder (U:Set P)),
      ((physicalFamily D).Sb i).calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range ((physicalFamily D).Sb i).calibrated.map ↔ y.2.1 a≤0) ∧
        φ y∉retainedSet R mid ∧ φ y∉range (top (U:Set P)) :=
  bottomFreeInteriorCharts (physicalRefinement D) i

/-- Existing geometric free-face chart specialized to the SAME actual D refinement. -/
theorem stageTopFreeInteriorCharts (D : FiniteStageGeometry R low mid deep hmd) (j : TopIndex D) :
  ∀ (q : WholeHalfHandleDomain ((physicalFamily D).St j).calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=((physicalFamily D).St j).calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -((physicalFamily D).St j).calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (_hs : 0<((wholeAmbientParameters q).2:ℝ)),
    ∃a : Active ((physicalFamily D).St j).calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (FreeFaceParameters ((physicalFamily D).St j).calibrated.base.radius (wholeAmbientParameters q))
      (CappedCylinder (U:Set P)),
      ((physicalFamily D).St j).calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range ((physicalFamily D).St j).calibrated.map ↔ y.2.1 a≤0) ∧
        φ y∉retainedSet R mid ∧ φ y∉range (bottom (U:Set P)) :=
  topFreeInteriorCharts (physicalRefinement D) j

/-- Existing geometric free-face chart specialized to the SAME actual D refinement. -/
theorem stageBottomFreeZeroCharts (D : FiniteStageGeometry R low mid deep hmd) (i : BottomIndex D) :
  ∀ (q : WholeHalfHandleDomain ((physicalFamily D).Sb i).calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=((physicalFamily D).Sb i).calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -((physicalFamily D).Sb i).calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hzero : (wholeAmbientParameters q).2=0),
    let hroof := ActiveFoot.physical_zero_roof_inactive ((physicalFamily D).Sb i).calibrated.base.radius
      (wholeAmbientParameters q) hzero
    ∃a : Active ((physicalFamily D).Sb i).calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (BoundaryFreeFaceParameters ((physicalFamily D).Sb i).calibrated.base.radius (wholeAmbientParameters q) hroof)
      (CappedCylinder (U:Set P)),
      ((physicalFamily D).Sb i).calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range ((physicalFamily D).Sb i).calibrated.map ↔ y.val.2.1 a≤0) ∧
        φ y∉retainedSet R mid ∧
        (φ y∈range (bottom (U:Set P)) ↔
          y.val.2.2 (inactiveClock ((physicalFamily D).Sb i).calibrated.base.radius (wholeAmbientParameters q) hroof)=0) ∧
        φ y∉range (top (U:Set P)) :=
  bottomFreeZeroCharts (physicalRefinement D) i

/-- Existing geometric free-face chart specialized to the SAME actual D refinement. -/
theorem stageTopFreeZeroCharts (D : FiniteStageGeometry R low mid deep hmd) (j : TopIndex D) :
  ∀ (q : WholeHalfHandleDomain ((physicalFamily D).St j).calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=((physicalFamily D).St j).calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -((physicalFamily D).St j).calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hzero : (wholeAmbientParameters q).2=0),
    let hroof := ActiveFoot.physical_zero_roof_inactive ((physicalFamily D).St j).calibrated.base.radius
      (wholeAmbientParameters q) hzero
    ∃a : Active ((physicalFamily D).St j).calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (BoundaryFreeFaceParameters ((physicalFamily D).St j).calibrated.base.radius (wholeAmbientParameters q) hroof)
      (CappedCylinder (U:Set P)),
      ((physicalFamily D).St j).calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range ((physicalFamily D).St j).calibrated.map ↔ y.val.2.1 a≤0) ∧
        φ y∉retainedSet R mid ∧
        (φ y∈range (top (U:Set P)) ↔
          y.val.2.2 (inactiveClock ((physicalFamily D).St j).calibrated.base.radius (wholeAmbientParameters q) hroof)=0) ∧
        φ y∉range (bottom (U:Set P)) :=
  topFreeZeroCharts (physicalRefinement D) j

/-- Existing geometric free-face chart specialized to the SAME actual D refinement. -/
theorem stageBottomFreeWholeNeighborhood (D : FiniteStageGeometry R low mid deep hmd) (i : BottomIndex D) :
  ∀ (q : WholeHalfHandleDomain ((physicalFamily D).Sb i).calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hn : ‖(wholeAmbientParameters q).1.2‖<((physicalFamily D).Sb i).calibrated.base.radius)
    (_hs : ((wholeAmbientParameters q).2:ℝ)<1/2),
    ∃φ : OpenPartialHomeomorph ArcEndParameters (CappedCylinder (U:Set P)),
      ((physicalFamily D).Sb i).calibrated.map q∈φ.target ∧ ∀z∈φ.source,
        φ z∈range ((physicalFamily D).Sb i).calibrated.map ∧ φ z∉retainedSet R mid ∧
        (φ z∈range (bottom (U:Set P)) ↔ z.2=0) ∧
        φ z∉range (top (U:Set P)) :=
  bottomFreeWholeNeighborhood (physicalRefinement D) i

/-- Existing geometric free-face chart specialized to the SAME actual D refinement. -/
theorem stageTopFreeWholeNeighborhood (D : FiniteStageGeometry R low mid deep hmd) (j : TopIndex D) :
  ∀ (q : WholeHalfHandleDomain ((physicalFamily D).St j).calibrated.base.radius)
    (_ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (_hn : ‖(wholeAmbientParameters q).1.2‖<((physicalFamily D).St j).calibrated.base.radius)
    (_hs : ((wholeAmbientParameters q).2:ℝ)<1/2),
    ∃φ : OpenPartialHomeomorph ArcEndParameters (CappedCylinder (U:Set P)),
      ((physicalFamily D).St j).calibrated.map q∈φ.target ∧ ∀z∈φ.source,
        φ z∈range ((physicalFamily D).St j).calibrated.map ∧ φ z∉retainedSet R mid ∧
        (φ z∈range (top (U:Set P)) ↔ z.2=0) ∧
        φ z∉range (bottom (U:Set P)) :=
  topFreeWholeNeighborhood (physicalRefinement D) j

end Poincare4D.ActualPhysicalStageRefinement
