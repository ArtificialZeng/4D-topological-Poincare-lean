import ActualAtlasChartTools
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

/-- Sup-norm boundary really has a signed active original normal slot. -/
theorem normal_boundary_signed {r : ℝ} (hr : 0<r) (v : Fin 3→ℝ) (hv : ‖v‖=r) :
    ∃i,v i=r ∨ v i= -r := by
  by_contra h
  have hlt : ‖v‖<r := (pi_norm_lt_iff hr).mpr (by
    intro i
    have hi : |v i|≤r := by simpa [Real.norm_eq_abs,hv] using norm_le_pi_norm v i
    have hn : v i≠r := fun he=>h ⟨i,Or.inl he⟩
    have hp : v i≠ -r := fun he=>h ⟨i,Or.inr he⟩
    rw [Real.norm_eq_abs]
    exact abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hi).1 hp.symm,
      lt_of_le_of_ne (abs_le.mp hi).2 hn⟩)
  exact (ne_of_lt hlt) hv

/-- Existing single old-union/whole corner chart to true finite fixed R5. -/
theorem isolate_corner_real (s : Sum Ib Jt) (r : ℝ) (hr : 0<r)
    (z₀ : ArcEndParameters) (x : CappedCylinder (U:Set P))
    (hx : x∈handleRange Q.family s)
    (hxB : x∉range (bottom (U:Set P))) (hxT : x∉range (top (U:Set P)))
    (φ : OpenPartialHomeomorph (CornerParameters r z₀) (CappedCylinder (U:Set P)))
    (hcenter : x∈φ.target)
    (hφ : ∀y∈φ.source,(φ y∈retainedSet R m ∨ φ y∈handleRange Q.family s) ↔ y.1.1≤0) :
    RealChartAt (actualA Q) x := by
  let ψ := isolatedChart Q.family s φ
  have hxψ : x∈ψ.target := isolatedChart_keeps_own Q.family s φ hx hcenter
  have hψ : ∀y∈ψ.source,ψ y∈actualA Q ↔ y.1.1≤0 := by
    intro y hy
    exact (enlarged_iff_selected Q.family s hy.2).trans (hφ y hy.1)
  let ξ := fixedCornerChart r hr z₀ ψ
  have hh := fixedCornerChart_cut r hr z₀ ψ (actualA Q) hψ
  apply avoid_ends_real_chart (actualA Q) x hxB hxT ξ
  · rw [hh.1]
    exact hxψ
  · exact hh.2

/-- Physical corner chart promoted to full finite Aplus and fixed boundary
model, preserving its genuinely proved physical ownface and opposite end. -/
theorem isolate_corner_boundary (s : Sum Ib Jt) (r : ℝ) (hr : 0<r)
    (z₀ : ArcEndParameters) (hroof : none∉ActiveFoot.active r z₀)
    (own opposite : Set (CappedCylinder (U:Set P))) (x : CappedCylinder (U:Set P))
    (hx : x∈handleRange Q.family s)
    (φ : OpenPartialHomeomorph (BoundaryCornerParameters r z₀ hroof) (CappedCylinder (U:Set P)))
    (hcenter : x∈φ.target)
    (hφ : ∀y∈φ.source,
      ((φ y∈retainedSet R m ∨ φ y∈handleRange Q.family s) ↔ y.val.1.1≤0) ∧
      (φ y∈own ↔ y.val.2 (inactiveClock r z₀ hroof)=0) ∧ φ y∉opposite) :
    BoundaryChartAt (actualA Q) own opposite x := by
  let ψ := isolatedChart Q.family s φ
  have hxψ : x∈ψ.target := isolatedChart_keeps_own Q.family s φ hx hcenter
  have hψ : ∀y∈ψ.source,ψ y∈actualA Q ↔ y.val.1.1≤0 := by
    intro y hy
    exact (enlarged_iff_selected Q.family s hy.2).trans (hφ y hy.1).1
  have hp : ∀y∈ψ.source,ψ y∈own ↔ y.val.2 (inactiveClock r z₀ hroof)=0 :=
    fun y hy=>(hφ y hy.1).2.1
  let ξ := fixedBoundaryCornerChart r hr z₀ hroof ψ
  have hh := fixedBoundaryCornerChart_laws r hr z₀ hroof ψ (actualA Q) own hψ hp
  refine ⟨ξ,?_,?_⟩
  · rw [hh.1]
    exact hxψ
  · intro y hy
    have hz := (changeSource_source (boundaryCornerToFixed r hr z₀ hroof) ψ y).mp hy
    exact ⟨(hh.2 y hy).1,(hh.2 y hy).2,(hφ _ hz.1).2.2⟩

/-- Free physical corner: no old points are present, and both distinct cut
and true physical clock survive finite isolation and fixed reindexing. -/
theorem isolate_free_boundary (s : Sum Ib Jt) (r : ℝ) (hr : 0<r)
    (z₀ : ArcEndParameters) (a : Active r z₀) (hroof : none∉ActiveFoot.active r z₀)
    (own opposite : Set (CappedCylinder (U:Set P))) (x : CappedCylinder (U:Set P))
    (hx : x∈handleRange Q.family s)
    (φ : OpenPartialHomeomorph (BoundaryFreeFaceParameters r z₀ hroof) (CappedCylinder (U:Set P)))
    (hcenter : x∈φ.target)
    (hφ : ∀y∈φ.source,(φ y∈handleRange Q.family s ↔ y.val.2.1 a≤0) ∧
      φ y∉retainedSet R m ∧
      (φ y∈own ↔ y.val.2.2 (inactiveClock r z₀ hroof)=0) ∧ φ y∉opposite) :
    BoundaryChartAt (actualA Q) own opposite x := by
  let ψ := isolatedChart Q.family s φ
  have hxψ : x∈ψ.target := isolatedChart_keeps_own Q.family s φ hx hcenter
  have hψ : ∀y∈ψ.source,ψ y∈actualA Q ↔ y.val.2.1 a≤0 := by
    intro y hy
    exact (enlarged_iff_selected_of_not_old Q.family s hy.2 (hφ y hy.1).2.1).trans (hφ y hy.1).1
  have hp : ∀y∈ψ.source,ψ y∈own ↔ y.val.2.2 (inactiveClock r z₀ hroof)=0 :=
    fun y hy=>(hφ y hy.1).2.2.1
  let ξ := fixedBoundaryFreeFaceChart r hr z₀ a hroof ψ
  have hh := fixedBoundaryFreeFaceChart_laws r hr z₀ a hroof ψ (actualA Q) own hψ hp
  refine ⟨ξ,?_,?_⟩
  · rw [hh.1]
    exact hxψ
  · intro y hy
    have hz := (changeSource_source (boundaryFreeFaceToFixed r hr z₀ a hroof) ψ y).mp hy
    exact ⟨(hh.2 y hy).1,(hh.2 y hy).2,(hφ _ hz.1).2.2.2⟩

theorem top_free_real_chart (j : Jt)
    (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hb : (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.top j).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.top j).physical.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hs : 0<((wholeAmbientParameters q).2:ℝ))
    (hxB : (Q.top j).physical.smooth.calibrated.map q∉range (bottom (U:Set P)))
    (hxT : (Q.top j).physical.smooth.calibrated.map q∉range (top (U:Set P))) :
    RealChartAt (actualA Q) ((Q.top j).physical.smooth.calibrated.map q) := by
  obtain ⟨a,φ,hxφ,hφ⟩ := topFreeInteriorCharts Q j q ht hb hs
  let ψ := isolatedChart Q.family (Sum.inr j) φ
  have hxψ : (Q.top j).physical.smooth.calibrated.map q∈ψ.target :=
    isolatedChart_keeps_own Q.family (Sum.inr j) φ (mem_range_self q) hxφ
  have hψ : ∀y∈ψ.source,ψ y∈actualA Q ↔ y.2.1 a≤0 := by
    intro y hy
    exact (enlarged_iff_selected_of_not_old Q.family (Sum.inr j) hy.2 (hφ y hy.1).2.1).trans
      (hφ y hy.1).1
  let ξ := fixedFreeFaceChart _ (Q.top j).physical.smooth.calibrated.base.radius_pos _ a ψ
  have hh := fixedFreeFaceChart_cut _ (Q.top j).physical.smooth.calibrated.base.radius_pos _ a ψ
    (actualA Q) hψ
  apply avoid_ends_real_chart (actualA Q) _ hxB hxT ξ
  · rw [hh.1]
    exact hxψ
  · exact hh.2


end Poincare4D.ActualFullPhysicalFrontierAtlas
