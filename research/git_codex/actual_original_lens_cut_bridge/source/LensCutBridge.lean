import LensCutBridgeTarget
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalLensCutBridge
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualPlumbingCutPresentation ActualRealizedPlumbingCut
open ActualOriginalLensRoundRooms WholeWhitneyCollar ActualWhitneyCircle
open ActualCollarImmersionBridge ActualWholeWhitneyBoundarySection
open ActualCutRadiusStrictBridge

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual disjoint positive source rooms force distinct literal centers.
No new general-position or successful center placement is assumed. -/
theorem original_center_injective {d : ℂ → X} {S : Set ℂ}
    {P : IsolatedDoublePointPacket d S} (G : CompatiblePlumbingData d S P) :
    Function.Injective (center (P:=P)) := by
  intro l k he
  by_contra hn
  have hh := Set.disjoint_left.mp (actual_source_disjoint G hn)
  have hl : center l ∈ closedBall (center l) G.delta := by
    simp only [Metric.mem_closedBall, dist_self]; exact G.delta_pos.le
  have hk : center l ∈ closedBall (center k) G.delta := by
    rw [he]; simp only [Metric.mem_closedBall, dist_self]; exact G.delta_pos.le
  exact hh hl hk

/-- Every original center lies in the actual lens interior. -/
theorem original_center_interior {d : ℂ → X} {S : Set ℂ}
    {P : IsolatedDoublePointPacket d S} (G : CompatiblePlumbingData d S P)
    (l : Label P) : center l ∈ interior S := by
  have ha : CutRadius G (G.delta/2) := ⟨half_pos G.delta_pos,half_lt_self G.delta_pos⟩
  apply source_interior_radius G ha l
  simpa only [dist_self] using (half_pos G.delta_pos).le

/-- This is conditional on the named C4 geometry theorem, explicitly; it
constructs the cut only AFTER its genuine common round-room radius is chosen. -/
theorem originalLensCutBridgeTarget_holds : originalLensCutBridgeTarget := by
  intro hL X _ _ _ _ d P G n κ rmax hrmax
  let labelEquiv : Label P ≃ FiniteKinkPorts.Label n := κ.prodCongr (Equiv.refl Bool)
  let p : FiniteKinkPorts.Label n → ℂ := fun l => center (labelEquiv.symm l)
  have hp : Function.Injective p :=
    (original_center_injective G).comp labelEquiv.symm.injective
  have hpi : ∀ l, p l ∈ interior complexLens :=
    fun l => original_center_interior G (labelEquiv.symm l)
  obtain ⟨a,hapos,habound,hrooms,h,hdisj,hl,hu,hformula⟩ := hL n p hp hpi G.delta G.delta_pos
  have ha : CutRadius G a := ⟨hapos,lt_of_lt_of_le habound (min_le_left _ _)⟩
  have hcompact : IsCompact complexLens := compact_coordinate_preimage isCompact_lens
  obtain ⟨r,hr,hrr,hhalf,hconf,hlocal,houtside,hod,hld,hreal⟩ :=
    strictCutAtRadiusTarget_holds X d complexLens hcompact P G a ha rmax hrmax
  refine ⟨a,ha,r,hr,hrr,hhalf,lt_of_lt_of_le habound (min_le_right _ _),h,hl,hu,?_,hreal⟩
  intro i side u hnorm
  have he : p (κ i,side) = center (i,side) := by simp [p,labelEquiv]
  have hh := hformula (κ i,side) u hnorm
  have hsource :
      (⟨p (κ i,side)+u, interior_subset (hrooms (κ i,side)
        (by simpa [Metric.mem_closedBall,dist_eq_norm] using hnorm))⟩ : complexLens) =
      ⟨center (i,side)+u, interior_subset (source_interior_radius G ha (i,side)
        (by simpa [Metric.mem_closedBall,dist_eq_norm] using hnorm))⟩ := by
    apply Subtype.ext
    exact congrArg (fun z => z+u) he
  rw [hsource] at hh
  exact hh

#print axioms originalLensCutBridgeTarget_holds
end Poincare4D.ActualOriginalLensCutBridge
