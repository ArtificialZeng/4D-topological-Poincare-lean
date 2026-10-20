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

/-- The NEW physical carrier of THIS already selected Q, not D.Aplus. -/
abbrev actualA := Aplus R m (fun i=>(Q.family.Sb i).calibrated) (fun j=>(Q.family.St j).calibrated)

abbrev RealChartAt (A : Set (CappedCylinder (U:Set P))) (x : CappedCylinder (U:Set P)) :=
  ∃φ : OpenPartialHomeomorph FixedRealModel (CappedCylinder (U:Set P)),
    x∈φ.target ∧ ∀y∈φ.source,(φ y∈A ↔ y.1≤0) ∧
      φ y∉range (bottom (U:Set P)) ∧ φ y∉range (top (U:Set P))

abbrev BoundaryChartAt (A own opposite : Set (CappedCylinder (U:Set P)))
    (x : CappedCylinder (U:Set P)) :=
  ∃φ : OpenPartialHomeomorph FixedBoundaryModel (CappedCylinder (U:Set P)),
    x∈φ.target ∧ ∀y∈φ.source,(φ y∈A ↔ y.1.1≤0) ∧
      (φ y∈own ↔ (y.2:ℝ)=0) ∧ φ y∉opposite

/-- The two literal physical ends are genuinely closed by their actual
clock-coordinate equations, without an arbitrary end-collar assumption. -/
theorem physical_ends_closed :
    IsClosed (range (bottom (U:Set P))) ∧ IsClosed (range (top (U:Set P))) := by
  constructor
  · have he : range (bottom (U:Set P))={x : CappedCylinder (U:Set P) | (x.val.2:ℝ)=0} :=
      Set.ext (fun x=>mem_bottom_iff_clock_zero x)
    rw [he]
    exact isClosed_eq (by fun_prop) continuous_const
  · have he : range (top (U:Set P))={x : CappedCylinder (U:Set P) | (x.val.2:ℝ)=1} :=
      Set.ext (fun x=>mem_top_iff_clock_one x)
    rw [he]
    exact isClosed_eq (by fun_prop) continuous_const

/-- A fixed R5 halfspace chart at a nonphysical point is really restricted
to exclude both closed physical ends; the actual cut formula is retained. -/
theorem avoid_ends_real_chart (A : Set (CappedCylinder (U:Set P)))
    (x : CappedCylinder (U:Set P))
    (hxB : x∉range (bottom (U:Set P))) (hxT : x∉range (top (U:Set P)))
    (φ : OpenPartialHomeomorph FixedRealModel (CappedCylinder (U:Set P)))
    (hxφ : x∈φ.target) (hcut : ∀y∈φ.source,φ y∈A ↔ y.1≤0) : RealChartAt A x := by
  let V := (range (bottom (U:Set P))∪range (top (U:Set P)))ᶜ
  have hV : IsOpen V := (physical_ends_closed.1.union physical_ends_closed.2).isOpen_compl
  let ψ := restrictTarget φ V hV
  refine ⟨ψ,⟨hxφ,fun h=>h.elim hxB hxT⟩,?_⟩
  intro y hy
  exact ⟨hcut y hy.1,fun h=>hy.2 (Or.inl h),fun h=>hy.2 (Or.inr h)⟩

/-- First actual branch: a coherent original bottom FREE interior chart is
promoted to full Q.Aplus, reindexed to fixed R5, and made physically interior. -/
theorem bottom_free_real_chart (i : Ib)
    (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.bottom i).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.bottom i).physical.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hs : 0<((wholeAmbientParameters q).2:ℝ))
    (hxB : (Q.bottom i).physical.smooth.calibrated.map q∉range (bottom (U:Set P)))
    (hxT : (Q.bottom i).physical.smooth.calibrated.map q∉range (top (U:Set P))) :
    RealChartAt (actualA Q) ((Q.bottom i).physical.smooth.calibrated.map q) := by
  obtain ⟨a,φ,hxφ,hφ⟩ := bottomFreeInteriorCharts Q i q ht hb hs
  let ψ := isolatedChart Q.family (Sum.inl i) φ
  have hxψ : (Q.bottom i).physical.smooth.calibrated.map q∈ψ.target :=
    isolatedChart_keeps_own Q.family (Sum.inl i) φ (mem_range_self q) hxφ
  have hψ : ∀y∈ψ.source,ψ y∈actualA Q ↔ y.2.1 a≤0 := by
    intro y hy
    exact (enlarged_iff_selected_of_not_old Q.family (Sum.inl i) hy.2 (hφ y hy.1).2.1).trans
      (hφ y hy.1).1
  let ξ := fixedFreeFaceChart _ (Q.bottom i).physical.smooth.calibrated.base.radius_pos _ a ψ
  have hh := fixedFreeFaceChart_cut _ (Q.bottom i).physical.smooth.calibrated.base.radius_pos _ a ψ
    (actualA Q) hψ
  apply avoid_ends_real_chart (actualA Q) _ hxB hxT ξ
  · rw [hh.1]
    exact hxψ
  · exact hh.2

end Poincare4D.ActualFullPhysicalFrontierAtlas
