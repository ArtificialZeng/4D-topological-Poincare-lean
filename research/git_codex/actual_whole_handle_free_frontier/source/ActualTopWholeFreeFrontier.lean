import WholeFreeFrontierEscape

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHandleFreeFrontier
open ActualRelativeHalfhandlePairQuotient ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualWholeHalfhandleTailAdjunction ActualFiniteSmoothRetainedHalfhandles
  ActualFiniteAugmentationLocalization ActualFullPhysicalFrontierAtlas
  ActualWholeHalfhandleNativeExtension ActualClosedCompactComponentDeletion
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

/-- The reverse direction on ANY coherent actual finite physical family.
The old retained set and all other whole images are excluded by the actual
selected foot/free charts and genuine finite isolation, not by assumptions. -/
theorem top_normal_or_roof_mem_frontier (i : Jt)
    (hd0 : ∀k,deriv (fun t=>R.top_function ((Tt k).center t)) 0<0)
    (hd1 : ∀k,0<deriv (fun t=>R.top_function ((Tt k).center t)) 1)
    (q : WholeHalfHandleDomain (Q.top i).physical.smooth.calibrated.base.radius)
    (hb : ‖(q.1.2:Fin 3→ℝ)‖=(Q.top i).physical.smooth.calibrated.base.radius ∨ (q.2:ℝ)=1) :
    (Q.top i).physical.smooth.calibrated.map q∈frontier (actualA Q) := by
  let S := (Q.top i).physical.smooth
  let z := wholeAmbientParameters q
  have haxis : z.1.1∈Icc (0:ℝ) 1 := q.1.1.property
  have hb' : ‖z.1.2‖=S.calibrated.base.radius ∨ (z.2:ℝ)=1/2 := by
    rcases hb with hn | hs
    · exact Or.inl hn
    · right; change (1/2:ℝ)*(q.2:ℝ)=1/2; rw [hs]; ring
  have hown : S.calibrated.map q∈handleRange Q.family (Sum.inr i) := mem_range_self q
  have hm : S.calibrated.map q∈actualA Q :=
    top_range_subset_Aplus R m _ _ i hown
  by_cases hfoot : (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1
  · let c : ℝ := (q.1.1:ℝ)
    let B := topWholeFoot Q hd0 hd1 i c hfoot
    let φ := isolatedChart Q.family (Sum.inr i) B.chart.toOpenPartialHomeomorph
    have hzB : z∈B.chart.source := (B.whole_foot (q.1.2,q.2)).1
    have he : B.chart z=S.calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans (S.restriction q)
    have hz : z∈φ.source := ⟨hzB,by
      change B.chart z∈isolation Q.family (Sum.inr i)
      rw [he]
      exact own_subset_isolation Q.family (Sum.inr i) hown⟩
    have hmφ : φ z∈actualA Q := by change B.chart z∈actualA Q; rw [he]; exact hm
    rw [←he]
    apply frontier_of_box_control φ (actualA Q) S.calibrated.base.radius
      S.calibrated.base.radius_pos z hz hmφ haxis hb'
    intro y hy hmem
    rcases (enlarged_iff_selected Q.family (Sum.inr i) hy.2).mp hmem with ho | hk
    · have hh := (B.retained_iff y hy.1).mp ho
      by_cases hc : c=0
      · exact Or.inl (by simpa only [hc,ite_true] using hh)
      · exact Or.inr (Or.inl (by simpa only [hc,ite_false] using hh))
    · exact Or.inr (Or.inr (((topWholeFoot_spec Q hd0 hd1 i c hfoot).1 y hy.1).mp hk).2)
  · have ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1 := by
      constructor
      · exact lt_of_le_of_ne q.1.1.property.1 (fun h=>hfoot (Or.inl h.symm))
      · exact lt_of_le_of_ne q.1.1.property.2 (fun h=>hfoot (Or.inr h))
    let ψ := freeNativeChart S.chart (retainedSet R m) (original_retention_topology R m).1
    let φ := isolatedChart Q.family (Sum.inr i) ψ
    have hzψ : z∈ψ.source := ActualHalfhandleFreeFaceCharts.Top.free_point_source (Q.top i).physical q ht
    have he : ψ z=S.calibrated.map q := S.restriction q
    have hz : z∈φ.source := ⟨hzψ,by
      change ψ z∈isolation Q.family (Sum.inr i)
      rw [he]
      exact own_subset_isolation Q.family (Sum.inr i) hown⟩
    have hmφ : φ z∈actualA Q := by change ψ z∈actualA Q; rw [he]; exact hm
    rw [←he]
    apply frontier_of_box_control φ (actualA Q) S.calibrated.base.radius
      S.calibrated.base.radius_pos z hz hmφ haxis hb'
    intro y hy hmem
    rcases (enlarged_iff_selected Q.family (Sum.inr i) hy.2).mp hmem with ho | hk
    · exact False.elim ((freeNativeChart_not_retained S.chart (retainedSet R m)
        (original_retention_topology R m).1 y hy.1) ho)
    · exact Or.inr (Or.inr ((freeNativeChart_whole_iff S.chart (retainedSet R m)
        (original_retention_topology R m).1 S.calibrated.map S.whole_source S.restriction y hy.1).mp hk))

end Poincare4D.ActualWholeHandleFreeFrontier
