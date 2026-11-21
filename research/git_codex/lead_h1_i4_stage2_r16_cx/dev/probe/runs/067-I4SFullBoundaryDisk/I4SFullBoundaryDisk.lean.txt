import I4SRelativeFilling
import I4SSiteKill
import I4CArchCore
import I5XCollarFreeHomotopy
import H1I2R3Connected

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C I5X
open Poincare4D.CircleHomologyWinding.HurewiczCompat
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem loop_class_cast {T : Type*} [TopologicalSpace T] {x y : T}
    (h : y = x) (g : Path x x) :
    integralLoopHomologyClass (g.cast h h) = integralLoopHomologyClass g := by
  subst y
  rw [Path.cast_rfl_rfl]

/-- For a deep R23 tail, the minus side supplies paths between all its points.
Each frontier component joins it through a corner point. -/
theorem full_minus_boundary_pathConnected (R : OriginalRealization U) (n h : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hDeep : originalTail R h ⊆ X)
    (hInv : InvUpTo 3 n X) (hMeets : FrontierComponentsMeetSide U (minusSide n) X)
    (p : tailMinusSide n X) : PathConnectedSpace (minusBoundary n X) := by
  let A := minusBoundary n X
  let S := tailMinusSide n X
  let s := minusSide n
  let base := sideInMinus n X p
  have hj := H1I2.neat_all_joined R N (hInv.1 (by decide)) h hDeep
  have hEnd : EndComponents (sideSet U s) X := by
    have h2 := hInv.2.1 (by decide)
    cases s
    · exact h2.1
    · exact h2.2
  have hS (q : S) : Joined (sideInMinus n X q) base :=
    (hEnd.2 q p (hj q.val p.val)).map (sideInMinus n X).continuous
  have hReach (v : A) : Joined v base := by
    rcases v.property with hv | ⟨_, hv⟩
    · let x : frontier X := ⟨v.val.val,hv⟩
      obtain ⟨y,hy,hyX,hyS⟩ := hMeets x.val x.property
      rw [connectedComponentIn_eq_image x.property] at hy
      obtain ⟨yF,hyF,rfl⟩ := hy
      let : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
      have hxy : Joined x yF :=
        (connectedComponent_eq_iff_joined _ _).mp (connectedComponent_eq hyF)
      let i : C(frontier X,A) :=
        ⟨fun w => ⟨⟨w.val,(neat_isClosed N).frontier_subset w.property⟩,Or.inl w.property⟩,
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      let q : S := ⟨⟨yF.val,hyX⟩,hyS⟩
      exact (hxy.map i.continuous).trans (hS q)
    · exact hS ⟨v.val,hv⟩
  exact ⟨⟨base⟩, fun x y => (hReach x).trans (hReach y).symm⟩

/-- On a connected full minus boundary every relative class has a continuous
disk representative allowing side portions of the attaching boundary.
This uses only degree-one Hurewicz and gives a global disk in the tail. -/
theorem relative_class_has_full_boundary_disk (R : OriginalRealization U) (n : ℕ)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactCompl X))
    [PathConnectedSpace (minusBoundary n X)] (hInv : InvUpTo 3 n X)
    (p : tailMinusSide n X) (a : integralRelativeHomology 2 (minusBoundary n X)) :
    ∃ f : C(UnitDisk,X), ∃ hf : MapsTo f unitDiskBoundary (minusBoundary n X),
      ∃ c : integralRelativeHomology 2 unitDiskBoundary, integralRelativeHomologyMap 2 f hf c = a := by
  obtain ⟨γ,hγ,⟨H⟩⟩ := minusBoundary_class_has_relative_null_loop R n N hK hInv p a
  let A := minusBoundary n X
  let i : C(A,X) := singularSubspaceInclusion A
  obtain ⟨g,hg⟩ := path_factors_through_collarTurn γ
  obtain ⟨J,_⟩ := free_circle_homotopy_of_based H (i.comp g) (fun t =>
    congrArg i (hg t))
  let E : C(CollarCircle,CollarSphere) := ⟨collarCircleToSphere,collarCircleToSphere.continuous⟩
  let E' : C(CollarSphere,CollarCircle) :=
    ⟨collarCircleToSphere.symm,collarCircleToSphere.symm.continuous⟩
  let gS := g.comp E'
  obtain ⟨f,hfS⟩ := fill_collar_sphere_of_homotopy (J.compContinuousMap E')
  let hf : MapsTo f unitDiskBoundary A := fun z hz => by
    have h := hfS ⟨z.val,hz⟩
    change f z = i (gS ⟨z.val,hz⟩) at h
    rw [h]
    exact (gS ⟨z.val,hz⟩).property
  let b : C(CollarSphere,unitDiskBoundary) :=
    ⟨fun z => ⟨sphereIntoDisk z,z.property⟩,sphereIntoDisk.continuous.subtype_mk _⟩
  let turn := collarTurnLoop.map E.continuous
  obtain ⟨c,hc⟩ := arch_exists_relative_h2_disk_class (integralLoopHomologyClass turn)
  have hc' : integralRelativeConnecting 1 unitDiskBoundary c =
      integralSingularHomologyMap 1 b (integralLoopHomologyClass turn) := hc
  have hRes : (singularPairRestriction f hf).comp b = gS := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change f (sphereIntoDisk z) = i (gS z)
    exact hfS z
  have hcon := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) c
  simp only [LinearMap.comp_apply] at hcon
  change integralSingularHomologyMap 1 (singularPairRestriction f hf)
      (integralRelativeConnecting 1 unitDiskBoundary c) =
    integralRelativeConnecting 1 A (integralRelativeHomologyMap 2 f hf c) at hcon
  rw [hc'] at hcon
  have h1 := LinearMap.congr_fun
    (integralSingularHomologyMap_comp 1 b (singularPairRestriction f hf))
    (integralLoopHomologyClass turn)
  simp only [LinearMap.comp_apply] at h1
  rw [hRes,integralLoopHomologyClass_map] at h1
  have hloop : (turn.map gS.continuous).cast
      (show sideInMinus n X p = gS (E (collarTurn 0)) from
        (congrArg g (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans
          ((hg 0).trans γ.source) |>.symm)
      (show sideInMinus n X p = gS (E (collarTurn 0)) from
        (congrArg g (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans
          ((hg 0).trans γ.source) |>.symm) = γ := by
    apply Path.ext
    funext t
    change g (collarCircleToSphere.symm (collarCircleToSphere (collarTurn t))) = γ t
    rw [collarCircleToSphere.symm_apply_apply]
    exact hg t
  have hLoopClass : integralLoopHomologyClass (turn.map gS.continuous) =
      integralLoopHomologyClass γ := by
    let x := gS (E (collarTurn 0))
    have he : sideInMinus n X p = x :=
      ((congrArg g (collarCircleToSphere.symm_apply_apply (collarTurn 0))).trans
          ((hg 0).trans γ.source)).symm
    have hloop' : (turn.map gS.continuous).cast he he = γ := hloop
    exact (loop_class_cast he (turn.map gS.continuous)).symm.trans
      (congrArg integralLoopHomologyClass hloop')
  refine ⟨f,hf,c,minusBoundary_connecting_injective R n N hK ?_⟩
  rw [← hcon,← h1,hLoopClass]
  exact hγ

theorem relative_class_has_full_boundary_disk_of_r23_tail (R : OriginalRealization U)
    (n h : ℕ) {X : Set (W U)} (N : NeatFrontier U X) (hDeep : originalTail R h ⊆ X)
    (hInv : InvUpTo 3 n X) (hMeets : FrontierComponentsMeetSide U (minusSide n) X)
    (p : tailMinusSide n X) (a : integralRelativeHomology 2 (minusBoundary n X)) :
    ∃ f : C(UnitDisk,X), ∃ hf : MapsTo f unitDiskBoundary (minusBoundary n X),
      ∃ c : integralRelativeHomology 2 unitDiskBoundary, integralRelativeHomologyMap 2 f hf c = a := by
  let : PathConnectedSpace (minusBoundary n X) :=
    full_minus_boundary_pathConnected R n h N hDeep hInv hMeets p
  exact relative_class_has_full_boundary_disk R n N (isCompact_compactCompl_of_deep R hDeep) hInv p a

end Poincare4D.H1.Handle.I4S
