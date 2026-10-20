import ActualUnmodifiedFixedFrontier
import FiniteSelectedFootPhysicalCorners
import OriginalStageDerivativeSigns
import OriginalStageFamilyBinding
import ActualFiniteIsolatedCharts
import FixedCornerChartConsumers
import FiniteStrictHalfhandleInterior
import ActualUnmodifiedFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualFullPhysicalFrontierAtlas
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

variable {F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht}


open ActualFinitePhysicalHalfhandleFamily ActualPhysicalStageRefinement
  ActualFiniteAugmentationLocalization ActualCornerModelFixedCoordinates
  ActualFootCornerPullback ActualHalfhandleFreeFaceCharts ActualNativeHalfhandlePhysicalFaces
  NativeArcNormalLift ActualActiveSlotCoordinates ActualFootCornerStraightening
  ActualFootAdjoiningRegion ActualStrictHalfhandleInterior ActualFrontierClassification

variable (Q : FinitePhysicalRetainedFamily F)

open ActualUnchangedPhysicalFrontier

/-- Exhaustive actual physical-interior frontier coverage. No old-only,
strict-foot, normal-edge, roof or multi-active corner stratum is omitted. -/
theorem all_real_frontier_charts
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1) :
    ∀x∈frontier (actualA Q),x∉range (bottom (U:Set P)) → x∉range (top (U:Set P)) →
      RealChartAt (actualA Q) x := by
  intro x hx hxB hxT
  by_cases hfree : x∉finiteWholeObstacle Q.family
  · exact unchanged_real_chart Q x hx hfree hxB hxT
  · have hxW : x∈finiteWholeObstacle Q.family := not_not.mp hfree
    obtain ⟨s,hs⟩ := mem_iUnion.mp hxW
    cases s with
    | inl i =>
      obtain ⟨q,rfl⟩ := hs
      exact bottom_whole_real_chart Q i hdb0 hdb1 q hx hxB hxT
    | inr j =>
      obtain ⟨q,rfl⟩ := hs
      exact top_whole_real_chart Q j hdt0 hdt1 q hx hxB hxT

/-- Exhaustive literal-bottom frontier coverage, with the true coherent
physical clock cut on the whole source and opposite-end exclusion. -/
theorem all_bottom_frontier_charts
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1) :
    ∀x∈frontier (actualA Q),x∈range (bottom (U:Set P)) →
      BoundaryChartAt (actualA Q) (range (bottom (U:Set P))) (range (top (U:Set P))) x := by
  intro x hx hxB
  by_cases hfree : x∉finiteWholeObstacle Q.family
  · obtain ⟨p,hp⟩ := hxB
    subst x
    exact unchanged_bottom_chart Q p hx hfree
  · have hxW : x∈finiteWholeObstacle Q.family := not_not.mp hfree
    obtain ⟨s,hs⟩ := mem_iUnion.mp hxW
    cases s with
    | inl i =>
      obtain ⟨q,rfl⟩ := hs
      exact bottom_whole_boundary_chart Q i hdb0 hdb1 q hx hxB
    | inr j =>
      obtain ⟨q,rfl⟩ := hs
      exact False.elim ((Q.top j).physical.smooth.calibrated.not_bottom q hxB)

/-- Exhaustive genuine U-valued-top frontier coverage of the SAME Q.Aplus. -/
theorem all_top_frontier_charts
    (hdb0 : ∀i,deriv (fun t=>R.bottom_function ((Tb i).center t)) 0<0)
    (hdb1 : ∀i,0<deriv (fun t=>R.bottom_function ((Tb i).center t)) 1)
    (hdt0 : ∀j,deriv (fun t=>R.top_function ((Tt j).center t)) 0<0)
    (hdt1 : ∀j,0<deriv (fun t=>R.top_function ((Tt j).center t)) 1) :
    ∀x∈frontier (actualA Q),x∈range (top (U:Set P)) →
      BoundaryChartAt (actualA Q) (range (top (U:Set P))) (range (bottom (U:Set P))) x := by
  intro x hx hxT
  by_cases hfree : x∉finiteWholeObstacle Q.family
  · obtain ⟨p,hp⟩ := hxT
    subst x
    exact unchanged_top_chart Q p hx hfree
  · have hxW : x∈finiteWholeObstacle Q.family := not_not.mp hfree
    obtain ⟨s,hs⟩ := mem_iUnion.mp hxW
    cases s with
    | inl i =>
      obtain ⟨q,rfl⟩ := hs
      exact False.elim ((Q.bottom i).physical.smooth.calibrated.not_top q hxT)
    | inr j =>
      obtain ⟨q,rfl⟩ := hs
      exact top_whole_boundary_chart Q j hdt0 hdt1 q hx hxT

end Poincare4D.ActualFullPhysicalFrontierAtlas
