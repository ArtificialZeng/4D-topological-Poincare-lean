import NativeCancelInteriorBadSetTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  (k : NativeCancelFieldAssembly.Parameters D F hp hq)

/-- Enlarge the actual carrier by the TWO literal old closed-small balls. -/
def badSet : Set (CappedCylinder (U:Set P)) :=
  (k.carrier∪D.closedSmallBall p hp)∪D.closedSmallBall q hq

omit [T2Space P] in
/-- Every actual point in the middle's closed height slab is in the original
strip by its existing hreg. Thus original strip compactness suffices, even
without separately assuming numerical ordering of the displayed slab endpoints. -/
theorem isCompact_middle_heightSlab :
    IsCompact (g ⁻¹' Icc (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2)) := by
  apply (NativeCompactGradientSlab.isCompact_heightSlab D k.hg le_rfl le_rfl).of_isClosed_subset
    (isClosed_Icc.preimage k.hg.continuous)
  intro x hx
  have hband : g x∈Ioo (k.middle.c₁-k.middle.η) (k.middle.c₂+k.middle.η) :=
    ⟨by linarith [hx.1,k.middle.hη],by linarith [hx.2,k.middle.hη]⟩
  exact Ioo_subset_Icc_self (k.middle.hreg hband).1

theorem isCompact_badSet : IsCompact (badSet k) :=
  ((k.isCompact_carrier (isCompact_middle_heightSlab k)).union
    (D.isCompact_closedSmallBall p hp)).union (D.isCompact_closedSmallBall q hq)

theorem isClosed_badSet : IsClosed (badSet k) := (isCompact_badSet k).isClosed

theorem badSet_interior {x : CappedCylinder (U:Set P)} (hx : x∈badSet k) :
    nativeModel.IsInteriorPoint x := by
  rcases hx with (hc|hpball)|hqball
  · exact k.carrier_interior hc
  · exact NormalChartInterior.morseNormalChart_ball_interior (D.chart p hp)
      (D.closedSmallBall_subset_image_ball p hp hpball)
  · exact NormalChartInterior.morseNormalChart_ball_interior (D.chart q hq)
      (D.closedSmallBall_subset_image_ball q hq hqball)

omit [T2Space P] in
theorem carrier_subset_badSet : k.carrier⊆badSet k := fun _ hx=>Or.inl (Or.inl hx)

omit [T2Space P] in
theorem closedSmallBall_subset_badSet (r : CappedCylinder (U:Set P))
    (hr : r∈({p,q}:Finset (CappedCylinder (U:Set P)))) : D.closedSmallBall r hr⊆badSet k := by
  intro x hx
  rcases Finset.mem_insert.mp hr with he | he
  · subst r
    exact Or.inl (Or.inr hx)
  · have heq : r=q := Finset.mem_singleton.mp he
    subst r
    exact Or.inr hx

omit [T2Space P] in
theorem smallBall_subset_badSet (r : CappedCylinder (U:Set P))
    (hr : r∈({p,q}:Finset (CappedCylinder (U:Set P)))) : D.smallBall r hr⊆badSet k :=
  (D.smallBall_subset_closedSmallBall r hr).trans (closedSmallBall_subset_badSet k r hr)

theorem badSet_disjoint_ends :
    Disjoint (badSet k) (range (bottom (U:Set P))∪range (top (U:Set P))) := by
  apply disjoint_left.mpr
  intro x hxA hxEnd
  have hb : nativeModel.IsBoundaryPoint x := by
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    simpa only [nativeModel,CappedBoundary.boundary_eq_ends] using hxEnd
  exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (badSet_interior k hxA) hb

theorem dfV_eq_neg_one_of_notMem_badSet {x : CappedCylinder (U:Set P)}
    (hxg : g x∈Icc a b) (hxA : x∉badSet k) : dfV fiveModel g k.field x = -1 := by
  have hc : x∉k.carrier := fun hx=>hxA (carrier_subset_badSet k hx)
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) g x) (k.field x) = -1
  rw [k.field_eq_old_of_notMem hc]
  apply D.dfV_eq_neg_one_of_mem_unitRegion
  refine ⟨hxg,?_⟩
  intro r hr hx
  exact hxA (smallBall_subset_badSet k r hr hx)

/-- Exact frozen producer: no orbit, clearance or compactness certificate
is supplied by the caller. -/
theorem nativeCancelInteriorBadSetTarget_holds :
    nativeCancelInteriorBadSetTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq k
  exact ⟨badSet k,isCompact_badSet k,isClosed_badSet k,
    fun _ hx=>badSet_interior k hx,carrier_subset_badSet k,
    closedSmallBall_subset_badSet k,badSet_disjoint_ends k,
    fun _ hxg hxA=>dfV_eq_neg_one_of_notMem_badSet k hxg hxA⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelInteriorBadSet
