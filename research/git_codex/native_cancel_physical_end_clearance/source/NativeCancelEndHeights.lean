import NativeCancelPhysicalEnds

/-! Frozen raw physical-end agreement for the SAME supplied cancellation flow
on the original capped W. Existing support clearance is not a new premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- Actual physical-end points in the original height strip avoid every
Morse chart ball by native invariance-of-domain interiority. -/
theorem physical_end_mem_unitRegion {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (hxg : g x∈Icc a b) : x∈D.unitRegion := by
  have hb : nativeModel.IsBoundaryPoint x := by
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    simpa only [nativeModel,CappedBoundary.boundary_eq_ends] using hx
  refine ⟨hxg,fun r hr hm=>?_⟩
  have hi := NormalChartInterior.morseNormalChart_ball_interior (D.chart r hr)
    (D.smallBall_subset_image_ball r hr hm)
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hb

section ActualHeights
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  (k : NativeCancelFieldAssembly.Parameters D F hp hq)
  (Φ : Flow ℝ (CappedCylinder (U:Set P)))
  (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field)

/-- The actual new cancellation field has unit negative g-rate on the
literal physical ends throughout the closed original strip. -/
theorem dfV_eq_neg_one_on_physical_ends {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (hxg : g x∈Icc a b) : dfV fiveModel g k.field x = -1 := by
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) g x) (k.field x) = -1
  rw [k.field_eq_old_on_ends hx]
  exact D.dfV_eq_neg_one_of_mem_unitRegion (physical_end_mem_unitRegion D hx hxg)

include k hcurve

/-- If the endpoints of a forward end trajectory lie in the strip, then
the entire old/new trajectory does too and its height is literally g(x)-t.
The intermediate stay and unit-speed properties are PROVED. -/
theorem given_flow_height_exact_on_physical_end {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P))) {t : ℝ} (ht : 0≤t)
    (hxg : g x∈Icc a b) (htg : g (Φ t x)∈Icc a b) :
    g (Φ t x)=g x-t := by
  have htF : g (F.flow t x)∈Icc a b := by
    rw [←given_flow_eq_old_on_physical_ends k Φ hcurve hx t]
    exact htg
  have hstay : ∀ s∈Icc 0 t,F.flow s x∈D.unitRegion := by
    intro s hs
    have hsEnd : F.flow s x∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
      rcases hx with hx|hx
      · exact Or.inl ((F.ends x s).1.mpr hx)
      · exact Or.inr ((F.ends x s).2.mpr hx)
    have hl := F.f_flow_antitone k.hg x hs.2
    have hu := F.f_flow_antitone k.hg x hs.1
    simp only [F.initial] at hu
    exact physical_end_mem_unitRegion D hsEnd ⟨htF.1.trans hl,hu.trans hxg.2⟩
  rw [given_flow_eq_old_on_physical_ends k Φ hcurve hx t]
  exact F.f_flow_eq_sub k.hg hstay t ⟨ht,le_rfl⟩

/-- The actual lower hitting time on either physical end is the original
height difference. The hit is a premise of this numerical uniqueness lemma,
not a new premise of the raw agreement target. -/
theorem bottom_hit_time_on_physical_end {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (hxg : g x∈Icc a b) {t : ℝ} (ht : 0≤t) (hbottom : g (Φ t x)=a) :
    t=g x-a := by
  have htband : g (Φ t x)∈Icc a b := by
    rw [hbottom]
    exact ⟨le_rfl,hxg.1.trans hxg.2⟩
  have H := given_flow_height_exact_on_physical_end k Φ hcurve hx ht hxg htband
  linarith

/-- Likewise the actual backward upper hitting time equals b-g(x).
Its rebased forward end segment and all intermediate strip membership are
proved using the same supplied Φ and old F. -/
theorem top_hit_time_on_physical_end {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P)))
    (hxg : g x∈Icc a b) {t : ℝ} (ht : 0≤t) (htop : g (Φ (-t) x)=b) :
    t=b-g x := by
  have hy : Φ (-t) x∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
    rw [given_flow_eq_old_on_physical_ends k Φ hcurve hx (-t)]
    rcases hx with hx|hx
    · exact Or.inl ((F.ends x (-t)).1.mpr hx)
    · exact Or.inr ((F.ends x (-t)).2.mpr hx)
  have hcancel : Φ t (Φ (-t) x)=x := by
    rw [←Φ.map_add,add_neg_cancel,Φ.map_zero_apply]
  have hstart : g (Φ (-t) x)∈Icc a b := by
    rw [htop]
    exact ⟨hxg.1.trans hxg.2,le_rfl⟩
  have hend : g (Φ t (Φ (-t) x))∈Icc a b := by rw [hcancel];exact hxg
  have H := given_flow_height_exact_on_physical_end k Φ hcurve hy ht hstart hend
  rw [hcancel,htop] at H
  linarith

end ActualHeights
#print axioms given_flow_height_exact_on_physical_end
#print axioms bottom_hit_time_on_physical_end
#print axioms top_hit_time_on_physical_end
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
