import FreeFaceChartConsumer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualHalfhandleFreeFaceCharts
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  NativeArcNormalLift NativeSmoothEndCollar ActualNativeHalfhandlePhysicalFaces
  ActualFootCornerStraightening ActualActiveSlotCoordinates ActualFootCornerPullback
  ActualWholeHalfhandleNativeExtension ActualClosedCompactComponentDeletion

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

/-- The literal coherent physical record identifies its own native0 face
and excludes the opposite physical end on the whole native chart. -/
theorem native_faces (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (z : ArcEndParameters) :
    (S.smooth.chart z∈range (bottom (U:Set P)) ↔ z.2=0) ∧
      S.smooth.chart z∉range (top (U:Set P)) := by
  have hp := ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_pos S.smooth.calibrated
  have hl := ActualNativeHalfhandlePhysicalFaces.Bottom.clock_coefficient_lt_one S.smooth.calibrated
  constructor
  · rw [mem_bottom_iff_clock_zero,S.clock]
    constructor
    · intro h
      apply Subtype.ext
      change (z.2:ℝ)=0
      nlinarith
    · intro h
      rw [h]
      norm_num
  · rw [mem_top_iff_clock_one,S.clock]
    have hm : (2*S.smooth.calibrated.parameters.width)*(z.2:ℝ)≤
        2*S.smooth.calibrated.parameters.width := by
      nlinarith [z.2.property.2]
    intro he
    linarith

theorem free_point_source (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1) :
    wholeAmbientParameters q∈(freeNativeChart S.smooth.chart (retainedSet R m)
      (original_retention_topology R m).1).source := by
  refine ⟨⟨S.smooth.whole_source q,?_⟩,ht⟩
  change S.smooth.chart (wholeAmbientParameters q)∉retainedSet R m
  rw [S.smooth.restriction,S.smooth.retained]
  exact fun h=>h.elim (fun h=>ne_of_gt ht.1 h) (fun h=>ne_of_lt ht.2 h)

/-- At genuine normalcube/roof free boundary points with native clock
interior, the actual whole halfhandle is one topological closed halfspace.
Its original retained set is absent and the opposite W-face is excluded. -/
theorem exists_free_interior_chart
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hb : (∃i : Fin 3,(wholeAmbientParameters q).1.2 i=S.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 i= -S.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hs : 0<((wholeAmbientParameters q).2:ℝ)) :
    ∃a : Active S.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (FreeFaceParameters S.smooth.calibrated.base.radius (wholeAmbientParameters q))
      (CappedCylinder (U:Set P)),
      S.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range S.smooth.calibrated.map ↔ y.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧ φ y∉range (top (U:Set P)) := by
  let z := wholeAmbientParameters q
  have hbox := (wholeAmbient_box q).2
  have ha := ActiveFoot.active_nonempty_of_normal_or_roof S.smooth.calibrated.base.radius z hb
  let : Nonempty (Active S.smooth.calibrated.base.radius z) := ⟨⟨ha.choose,ha.choose_spec⟩⟩
  have hs1 : (z.2:ℝ)<1 := by linarith [hbox.2]
  obtain ⟨φ,hcenter,hφ⟩ := exists_free_interior_halfspace_chart
    S.smooth.calibrated.base.radius_pos (original_retention_topology R m).1
    (native_whole_image_iff S.smooth.chart S.smooth.calibrated.map S.smooth.whole_source S.smooth.restriction)
    z (free_point_source S q ht) hbox ha ⟨hs,hs1⟩
  let φ' := restrictTarget φ S.smooth.chart.target S.smooth.chart.open_target
  refine ⟨reference S.smooth.calibrated.base.radius z,φ',?_,?_⟩
  · rw [←S.smooth.restriction q]
    exact ⟨hcenter,S.smooth.chart.map_source (S.smooth.whole_source q)⟩
  · intro y hy
    have hf := native_faces S (S.smooth.chart.symm (φ y))
    have hi : S.smooth.chart.toPartialEquiv (S.smooth.chart.symm.toPartialEquiv (φ y))=φ y :=
      S.smooth.chart.right_inv hy.2
    rw [hi] at hf
    exact ⟨(hφ y hy.1).1,(hφ y hy.1).2,hf.2⟩

/-- At nativephysical0 the unchanged inactive clock is the literal original
physical face; the convex wholeimage boundary is a second independent face. -/
theorem exists_free_zero_corner_chart
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hb : (∃i : Fin 3,(wholeAmbientParameters q).1.2 i=S.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 i= -S.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hzero : (wholeAmbientParameters q).2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive S.smooth.calibrated.base.radius
      (wholeAmbientParameters q) hzero
    ∃a : Active S.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (BoundaryFreeFaceParameters S.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)
      (CappedCylinder (U:Set P)),
      S.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range S.smooth.calibrated.map ↔ y.val.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧
        (φ y∈range (bottom (U:Set P)) ↔
          y.val.2.2 (inactiveClock S.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)=0) ∧
        φ y∉range (top (U:Set P)) := by
  let z := wholeAmbientParameters q
  have hbox := (wholeAmbient_box q).2
  have ha := ActiveFoot.active_nonempty_of_normal_or_roof S.smooth.calibrated.base.radius z hb
  let : Nonempty (Active S.smooth.calibrated.base.radius z) := ⟨⟨ha.choose,ha.choose_spec⟩⟩
  obtain ⟨φ,hcenter,hφ⟩ := ActualHalfhandleFreeFaceCharts.exists_free_zero_corner_chart
    S.smooth.calibrated.base.radius_pos (original_retention_topology R m).1
    (native_whole_image_iff S.smooth.chart S.smooth.calibrated.map S.smooth.whole_source S.smooth.restriction)
    z (free_point_source S q ht) hbox ha hzero
  let φ' := restrictTarget φ S.smooth.chart.target S.smooth.chart.open_target
  refine ⟨reference S.smooth.calibrated.base.radius z,φ',?_,?_⟩
  · rw [←S.smooth.restriction q]
    exact ⟨hcenter,S.smooth.chart.map_source (S.smooth.whole_source q)⟩
  · intro y hy
    have hf := native_faces S (S.smooth.chart.symm (φ y))
    have hi : S.smooth.chart.toPartialEquiv (S.smooth.chart.symm.toPartialEquiv (φ y))=φ y :=
      S.smooth.chart.right_inv hy.2
    rw [hi] at hf
    exact ⟨(hφ y hy.1).1,(hφ y hy.1).2.1,hf.1.trans (hφ y hy.1).2.2,hf.2⟩

/-- Strict normal/roof interior produces a genuine whole-image neighborhood;
no active nonempty condition is imposed, including at physicalclock0. -/
theorem exists_free_whole_neighborhood_chart
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hn : ‖(wholeAmbientParameters q).1.2‖<S.smooth.calibrated.base.radius)
    (hs : ((wholeAmbientParameters q).2:ℝ)<1/2) :
    ∃φ : OpenPartialHomeomorph ArcEndParameters (CappedCylinder (U:Set P)),
      S.smooth.calibrated.map q∈φ.target ∧ ∀z∈φ.source,
        φ z∈range S.smooth.calibrated.map ∧ φ z∉retainedSet R m ∧
        (φ z∈range (bottom (U:Set P)) ↔ z.2=0) ∧
        φ z∉range (top (U:Set P)) := by
  obtain ⟨φ,hcenter,hφ⟩ := exists_free_whole_neighborhood
    (original_retention_topology R m).1
    (native_whole_image_iff S.smooth.chart S.smooth.calibrated.map S.smooth.whole_source S.smooth.restriction)
    (wholeAmbientParameters q) (free_point_source S q ht) hn hs
  refine ⟨φ,by rwa [S.smooth.restriction] at hcenter,?_⟩
  intro z hz
  obtain ⟨he,hmem,hn⟩ := hφ z hz
  rw [he]
  exact ⟨by rwa [he] at hmem,by rwa [he] at hn,native_faces S z⟩

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The literal coherent physical record identifies its own native0 face
and excludes the opposite physical end on the whole native chart. -/
theorem native_faces (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (z : ArcEndParameters) :
    (S.smooth.chart z∈range (top (U:Set P)) ↔ z.2=0) ∧
      S.smooth.chart z∉range (bottom (U:Set P)) := by
  have hp := ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_pos S.smooth.calibrated
  have hl := ActualNativeHalfhandlePhysicalFaces.Top.clock_coefficient_lt_one S.smooth.calibrated
  constructor
  · rw [mem_top_iff_clock_one,S.clock]
    constructor
    · intro h
      apply Subtype.ext
      change (z.2:ℝ)=0
      nlinarith
    · intro h
      rw [h]
      norm_num
  · rw [mem_bottom_iff_clock_zero,S.clock]
    have hm : (2*S.smooth.calibrated.parameters.width)*(z.2:ℝ)≤
        2*S.smooth.calibrated.parameters.width := by
      nlinarith [z.2.property.2]
    intro he
    linarith

theorem free_point_source (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1) :
    wholeAmbientParameters q∈(freeNativeChart S.smooth.chart (retainedSet R m)
      (original_retention_topology R m).1).source := by
  refine ⟨⟨S.smooth.whole_source q,?_⟩,ht⟩
  change S.smooth.chart (wholeAmbientParameters q)∉retainedSet R m
  rw [S.smooth.restriction,S.smooth.retained]
  exact fun h=>h.elim (fun h=>ne_of_gt ht.1 h) (fun h=>ne_of_lt ht.2 h)

/-- At genuine normalcube/roof free boundary points with native clock
interior, the actual whole halfhandle is one topological closed halfspace.
Its original retained set is absent and the opposite W-face is excluded. -/
theorem exists_free_interior_chart
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hb : (∃i : Fin 3,(wholeAmbientParameters q).1.2 i=S.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 i= -S.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hs : 0<((wholeAmbientParameters q).2:ℝ)) :
    ∃a : Active S.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (FreeFaceParameters S.smooth.calibrated.base.radius (wholeAmbientParameters q))
      (CappedCylinder (U:Set P)),
      S.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range S.smooth.calibrated.map ↔ y.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧ φ y∉range (bottom (U:Set P)) := by
  let z := wholeAmbientParameters q
  have hbox := (wholeAmbient_box q).2
  have ha := ActiveFoot.active_nonempty_of_normal_or_roof S.smooth.calibrated.base.radius z hb
  let : Nonempty (Active S.smooth.calibrated.base.radius z) := ⟨⟨ha.choose,ha.choose_spec⟩⟩
  have hs1 : (z.2:ℝ)<1 := by linarith [hbox.2]
  obtain ⟨φ,hcenter,hφ⟩ := exists_free_interior_halfspace_chart
    S.smooth.calibrated.base.radius_pos (original_retention_topology R m).1
    (native_whole_image_iff S.smooth.chart S.smooth.calibrated.map S.smooth.whole_source S.smooth.restriction)
    z (free_point_source S q ht) hbox ha ⟨hs,hs1⟩
  let φ' := restrictTarget φ S.smooth.chart.target S.smooth.chart.open_target
  refine ⟨reference S.smooth.calibrated.base.radius z,φ',?_,?_⟩
  · rw [←S.smooth.restriction q]
    exact ⟨hcenter,S.smooth.chart.map_source (S.smooth.whole_source q)⟩
  · intro y hy
    have hf := native_faces S (S.smooth.chart.symm (φ y))
    have hi : S.smooth.chart.toPartialEquiv (S.smooth.chart.symm.toPartialEquiv (φ y))=φ y :=
      S.smooth.chart.right_inv hy.2
    rw [hi] at hf
    exact ⟨(hφ y hy.1).1,(hφ y hy.1).2,hf.2⟩

/-- At nativephysical0 the unchanged inactive clock is the literal original
physical face; the convex wholeimage boundary is a second independent face. -/
theorem exists_free_zero_corner_chart
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hb : (∃i : Fin 3,(wholeAmbientParameters q).1.2 i=S.smooth.calibrated.base.radius ∨
      (wholeAmbientParameters q).1.2 i= -S.smooth.calibrated.base.radius) ∨
      ((wholeAmbientParameters q).2:ℝ)=1/2)
    (hzero : (wholeAmbientParameters q).2=0) :
    let hroof := ActiveFoot.physical_zero_roof_inactive S.smooth.calibrated.base.radius
      (wholeAmbientParameters q) hzero
    ∃a : Active S.smooth.calibrated.base.radius (wholeAmbientParameters q),
    ∃φ : OpenPartialHomeomorph
      (BoundaryFreeFaceParameters S.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)
      (CappedCylinder (U:Set P)),
      S.smooth.calibrated.map q∈φ.target ∧ ∀y∈φ.source,
        (φ y∈range S.smooth.calibrated.map ↔ y.val.2.1 a≤0) ∧
        φ y∉retainedSet R m ∧
        (φ y∈range (top (U:Set P)) ↔
          y.val.2.2 (inactiveClock S.smooth.calibrated.base.radius (wholeAmbientParameters q) hroof)=0) ∧
        φ y∉range (bottom (U:Set P)) := by
  let z := wholeAmbientParameters q
  have hbox := (wholeAmbient_box q).2
  have ha := ActiveFoot.active_nonempty_of_normal_or_roof S.smooth.calibrated.base.radius z hb
  let : Nonempty (Active S.smooth.calibrated.base.radius z) := ⟨⟨ha.choose,ha.choose_spec⟩⟩
  obtain ⟨φ,hcenter,hφ⟩ := ActualHalfhandleFreeFaceCharts.exists_free_zero_corner_chart
    S.smooth.calibrated.base.radius_pos (original_retention_topology R m).1
    (native_whole_image_iff S.smooth.chart S.smooth.calibrated.map S.smooth.whole_source S.smooth.restriction)
    z (free_point_source S q ht) hbox ha hzero
  let φ' := restrictTarget φ S.smooth.chart.target S.smooth.chart.open_target
  refine ⟨reference S.smooth.calibrated.base.radius z,φ',?_,?_⟩
  · rw [←S.smooth.restriction q]
    exact ⟨hcenter,S.smooth.chart.map_source (S.smooth.whole_source q)⟩
  · intro y hy
    have hf := native_faces S (S.smooth.chart.symm (φ y))
    have hi : S.smooth.chart.toPartialEquiv (S.smooth.chart.symm.toPartialEquiv (φ y))=φ y :=
      S.smooth.chart.right_inv hy.2
    rw [hi] at hf
    exact ⟨(hφ y hy.1).1,(hφ y hy.1).2.1,hf.1.trans (hφ y hy.1).2.2,hf.2⟩

/-- Strict normal/roof interior produces a genuine whole-image neighborhood;
no active nonempty condition is imposed, including at physicalclock0. -/
theorem exists_free_whole_neighborhood_chart
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (q : WholeHalfHandleDomain S.smooth.calibrated.base.radius)
    (ht : 0<(q.1.1:ℝ) ∧ (q.1.1:ℝ)<1)
    (hn : ‖(wholeAmbientParameters q).1.2‖<S.smooth.calibrated.base.radius)
    (hs : ((wholeAmbientParameters q).2:ℝ)<1/2) :
    ∃φ : OpenPartialHomeomorph ArcEndParameters (CappedCylinder (U:Set P)),
      S.smooth.calibrated.map q∈φ.target ∧ ∀z∈φ.source,
        φ z∈range S.smooth.calibrated.map ∧ φ z∉retainedSet R m ∧
        (φ z∈range (top (U:Set P)) ↔ z.2=0) ∧
        φ z∉range (bottom (U:Set P)) := by
  obtain ⟨φ,hcenter,hφ⟩ := exists_free_whole_neighborhood
    (original_retention_topology R m).1
    (native_whole_image_iff S.smooth.chart S.smooth.calibrated.map S.smooth.whole_source S.smooth.restriction)
    (wholeAmbientParameters q) (free_point_source S q ht) hn hs
  refine ⟨φ,by rwa [S.smooth.restriction] at hcenter,?_⟩
  intro z hz
  obtain ⟨he,hmem,hn⟩ := hφ z hz
  rw [he]
  exact ⟨by rwa [he] at hmem,by rwa [he] at hn,native_faces S z⟩

end Top

end Poincare4D.ActualHalfhandleFreeFaceCharts
