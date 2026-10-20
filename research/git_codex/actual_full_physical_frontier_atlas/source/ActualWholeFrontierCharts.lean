import ActualAtlasLocalConsumers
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

/-- Exhaustive actual normal-side/roof alternative at a bottom whole
frontier point; strict feet and strict interior were genuinely ruled out. -/
theorem bottom_whole_frontier_boundary (i : Ib)
    (hd0 : ∀k,deriv (fun t=>R.bottom_function ((Tb k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.bottom_function ((Tb k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius) (hf : (Q.bottom i).physical.smooth.calibrated.map q∈frontier (actualA Q)) :
    (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.bottom i).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.bottom i).physical.smooth.calibrated.base.radius) ∨ ((wholeAmbientParameters q).2:ℝ)=1/2 := by
  rcases bottom_frontier_normal_or_roof R Q.family i (hd0 i) (hd1 i) q hf with hn | hs
  · exact Or.inl (normal_boundary_signed (Q.bottom i).physical.smooth.calibrated.base.radius_pos _ hn)
  · right
    change (1/2:ℝ)*(q.2:ℝ)=1/2
    rw [hs]
    ring

/-- ALL physically interior frontier points in this actual bottom whole
image receive full finite-Aplus fixed R5 charts. -/
theorem bottom_whole_real_chart (i : Ib)
    (hd0 : ∀k,deriv (fun t=>R.bottom_function ((Tb k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.bottom_function ((Tb k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius) (hf : (Q.bottom i).physical.smooth.calibrated.map q∈frontier (actualA Q))
    (hxB : (Q.bottom i).physical.smooth.calibrated.map q∉range (bottom (U:Set P)))
    (hxT : (Q.bottom i).physical.smooth.calibrated.map q∉range (top (U:Set P))) :
    RealChartAt (actualA Q) ((Q.bottom i).physical.smooth.calibrated.map q) := by
  have hb := bottom_whole_frontier_boundary Q i hd0 hd1 q hf
  have hs0 : (q.2:ℝ)≠0 := fun he=>hxB
    (((Q.bottom i).physical.smooth.calibrated.mem_bottom_iff q).mpr he)
  have hs : 0<((wholeAmbientParameters q).2:ℝ) := by
    change 0<(1/2:ℝ)*(q.2:ℝ)
    have hp : 0<(q.2:ℝ) := lt_of_le_of_ne q.2.property.1 hs0.symm
    positivity
  by_cases hfoot : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1
  · let B := bottomWholeFoot Q hd0 hd1 i (q.1.1:ℝ) hfoot
    let z₀ := wholeAmbientParameters q
    have hz₀ : z₀∈B.chart.source := (B.whole_foot (q.1.2,q.2)).1
    have he : B.chart z₀=(Q.bottom i).physical.smooth.calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans ((Q.bottom i).physical.smooth.restriction q)
    have hbox := (wholeAmbient_box q).2
    have hclock : 0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1 := ⟨hs,by linarith [hbox.2]⟩
    obtain ⟨φ,hcenter,hφ⟩ :=
      ((bottomWholeFoot_spec Q hd0 hd1 i (q.1.1:ℝ) hfoot).2 z₀ hz₀ hbox hb).1 hclock
    exact isolate_corner_real Q (Sum.inl i) _ (Q.bottom i).physical.smooth.calibrated.base.radius_pos z₀ _
      (mem_range_self q) hxB hxT φ (he ▸ hcenter) hφ
  · have h0 : (q.1.1:ℝ)≠0 := fun h=>hfoot (Or.inl h)
    have h1 : (q.1.1:ℝ)≠1 := fun h=>hfoot (Or.inr h)
    have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 :=
      ⟨lt_of_le_of_ne q.1.1.property.1 h0.symm,lt_of_le_of_ne q.1.1.property.2 h1⟩
    exact bottom_free_real_chart Q i q ht hb hs hxB hxT

/-- ALL frontier points of this actual bottom branch on its literal physical
end receive true two-face fixed R4×[0,∞) charts, retaining coherent Q. -/
theorem bottom_whole_boundary_chart (i : Ib)
    (hd0 : ∀k,deriv (fun t=>R.bottom_function ((Tb k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.bottom_function ((Tb k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.bottom i).physical.smooth.calibrated.base.radius) (hf : (Q.bottom i).physical.smooth.calibrated.map q∈frontier (actualA Q))
    (hx : (Q.bottom i).physical.smooth.calibrated.map q∈range (bottom (U:Set P))) :
    BoundaryChartAt (actualA Q) (range (bottom (U:Set P))) (range (top (U:Set P)))
      ((Q.bottom i).physical.smooth.calibrated.map q) := by
  have hb := bottom_whole_frontier_boundary Q i hd0 hd1 q hf
  have hqzero : (q.2:ℝ)=0 := ((Q.bottom i).physical.smooth.calibrated.mem_bottom_iff q).mp hx
  have hzero : (wholeAmbientParameters q).2=0 := by
    apply Subtype.ext
    change (1/2:ℝ)*(q.2:ℝ)=0
    rw [hqzero]
    ring
  by_cases hfoot : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1
  · let B := bottomWholeFoot Q hd0 hd1 i (q.1.1:ℝ) hfoot
    let z₀ := wholeAmbientParameters q
    have hz₀ : z₀∈B.chart.source := (B.whole_foot (q.1.2,q.2)).1
    have he : B.chart z₀=(Q.bottom i).physical.smooth.calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans ((Q.bottom i).physical.smooth.restriction q)
    obtain ⟨φ,hcenter,hφ⟩ := bottomWholeFoot_physical_corner Q hd0 hd1 i
      (q.1.1:ℝ) hfoot z₀ hz₀ (wholeAmbient_box q).2 hb hzero
    exact isolate_corner_boundary Q (Sum.inl i) _ (Q.bottom i).physical.smooth.calibrated.base.radius_pos z₀ _
      _ _ _ (mem_range_self q) φ (he ▸ hcenter) hφ
  · have h0 : (q.1.1:ℝ)≠0 := fun h=>hfoot (Or.inl h)
    have h1 : (q.1.1:ℝ)≠1 := fun h=>hfoot (Or.inr h)
    have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 :=
      ⟨lt_of_le_of_ne q.1.1.property.1 h0.symm,lt_of_le_of_ne q.1.1.property.2 h1⟩
    obtain ⟨a,φ,hcenter,hφ⟩ := bottomFreeZeroCharts Q i q ht hb hzero
    exact isolate_free_boundary Q (Sum.inl i) _ (Q.bottom i).physical.smooth.calibrated.base.radius_pos _ a _
      _ _ _ (mem_range_self q) φ hcenter hφ

/-- Exhaustive actual normal-side/roof alternative at a top whole
frontier point; strict feet and strict interior were genuinely ruled out. -/
theorem top_whole_frontier_boundary (j : Jt)
    (hd0 : ∀k,deriv (fun t=>R.top_function ((Tt k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.top_function ((Tt k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius) (hf : (Q.top j).physical.smooth.calibrated.map q∈frontier (actualA Q)) :
    (∃n : Fin 3,(wholeAmbientParameters q).1.2 n=(Q.top j).physical.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 n= -(Q.top j).physical.smooth.calibrated.base.radius) ∨ ((wholeAmbientParameters q).2:ℝ)=1/2 := by
  rcases top_frontier_normal_or_roof R Q.family j (hd0 j) (hd1 j) q hf with hn | hs
  · exact Or.inl (normal_boundary_signed (Q.top j).physical.smooth.calibrated.base.radius_pos _ hn)
  · right
    change (1/2:ℝ)*(q.2:ℝ)=1/2
    rw [hs]
    ring

/-- ALL physically interior frontier points in this actual top whole
image receive full finite-Aplus fixed R5 charts. -/
theorem top_whole_real_chart (j : Jt)
    (hd0 : ∀k,deriv (fun t=>R.top_function ((Tt k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.top_function ((Tt k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius) (hf : (Q.top j).physical.smooth.calibrated.map q∈frontier (actualA Q))
    (hxB : (Q.top j).physical.smooth.calibrated.map q∉range (bottom (U:Set P)))
    (hxT : (Q.top j).physical.smooth.calibrated.map q∉range (top (U:Set P))) :
    RealChartAt (actualA Q) ((Q.top j).physical.smooth.calibrated.map q) := by
  have hb := top_whole_frontier_boundary Q j hd0 hd1 q hf
  have hs0 : (q.2:ℝ)≠0 := fun he=>hxT
    (((Q.top j).physical.smooth.calibrated.mem_top_iff q).mpr he)
  have hs : 0<((wholeAmbientParameters q).2:ℝ) := by
    change 0<(1/2:ℝ)*(q.2:ℝ)
    have hp : 0<(q.2:ℝ) := lt_of_le_of_ne q.2.property.1 hs0.symm
    positivity
  by_cases hfoot : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1
  · let B := topWholeFoot Q hd0 hd1 j (q.1.1:ℝ) hfoot
    let z₀ := wholeAmbientParameters q
    have hz₀ : z₀∈B.chart.source := (B.whole_foot (q.1.2,q.2)).1
    have he : B.chart z₀=(Q.top j).physical.smooth.calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans ((Q.top j).physical.smooth.restriction q)
    have hbox := (wholeAmbient_box q).2
    have hclock : 0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1 := ⟨hs,by linarith [hbox.2]⟩
    obtain ⟨φ,hcenter,hφ⟩ :=
      ((topWholeFoot_spec Q hd0 hd1 j (q.1.1:ℝ) hfoot).2 z₀ hz₀ hbox hb).1 hclock
    exact isolate_corner_real Q (Sum.inr j) _ (Q.top j).physical.smooth.calibrated.base.radius_pos z₀ _
      (mem_range_self q) hxB hxT φ (he ▸ hcenter) hφ
  · have h0 : (q.1.1:ℝ)≠0 := fun h=>hfoot (Or.inl h)
    have h1 : (q.1.1:ℝ)≠1 := fun h=>hfoot (Or.inr h)
    have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 :=
      ⟨lt_of_le_of_ne q.1.1.property.1 h0.symm,lt_of_le_of_ne q.1.1.property.2 h1⟩
    exact top_free_real_chart Q j q ht hb hs hxB hxT

/-- ALL frontier points of this actual top branch on its literal physical
end receive true two-face fixed R4×[0,∞) charts, retaining coherent Q. -/
theorem top_whole_boundary_chart (j : Jt)
    (hd0 : ∀k,deriv (fun t=>R.top_function ((Tt k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.top_function ((Tt k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.top j).physical.smooth.calibrated.base.radius) (hf : (Q.top j).physical.smooth.calibrated.map q∈frontier (actualA Q))
    (hx : (Q.top j).physical.smooth.calibrated.map q∈range (top (U:Set P))) :
    BoundaryChartAt (actualA Q) (range (top (U:Set P))) (range (bottom (U:Set P)))
      ((Q.top j).physical.smooth.calibrated.map q) := by
  have hb := top_whole_frontier_boundary Q j hd0 hd1 q hf
  have hqzero : (q.2:ℝ)=0 := ((Q.top j).physical.smooth.calibrated.mem_top_iff q).mp hx
  have hzero : (wholeAmbientParameters q).2=0 := by
    apply Subtype.ext
    change (1/2:ℝ)*(q.2:ℝ)=0
    rw [hqzero]
    ring
  by_cases hfoot : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1
  · let B := topWholeFoot Q hd0 hd1 j (q.1.1:ℝ) hfoot
    let z₀ := wholeAmbientParameters q
    have hz₀ : z₀∈B.chart.source := (B.whole_foot (q.1.2,q.2)).1
    have he : B.chart z₀=(Q.top j).physical.smooth.calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans ((Q.top j).physical.smooth.restriction q)
    obtain ⟨φ,hcenter,hφ⟩ := topWholeFoot_physical_corner Q hd0 hd1 j
      (q.1.1:ℝ) hfoot z₀ hz₀ (wholeAmbient_box q).2 hb hzero
    exact isolate_corner_boundary Q (Sum.inr j) _ (Q.top j).physical.smooth.calibrated.base.radius_pos z₀ _
      _ _ _ (mem_range_self q) φ (he ▸ hcenter) hφ
  · have h0 : (q.1.1:ℝ)≠0 := fun h=>hfoot (Or.inl h)
    have h1 : (q.1.1:ℝ)≠1 := fun h=>hfoot (Or.inr h)
    have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 :=
      ⟨lt_of_le_of_ne q.1.1.property.1 h0.symm,lt_of_le_of_ne q.1.1.property.2 h1⟩
    obtain ⟨a,φ,hcenter,hφ⟩ := topFreeZeroCharts Q j q ht hb hzero
    exact isolate_free_boundary Q (Sum.inr j) _ (Q.top j).physical.smooth.calibrated.base.radius_pos _ a _
      _ _ _ (mem_range_self q) φ hcenter hφ

end Poincare4D.ActualFullPhysicalFrontierAtlas
