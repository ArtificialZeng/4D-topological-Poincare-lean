import ARCNeatMoveConsumer
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- Reverse only the orientation of the actual prescribed path. -/
def reverseRequest (A : ArcRequest X) : ArcRequest X where
  placement := A.placement
  not_mixed := A.not_mixed
  support := A.support
  open_support := A.open_support
  source := A.target
  target := A.source
  distinct := A.distinct.symm
  path := A.path.symm
  in_support := by
    rintro _ ⟨t,rfl⟩
    exact A.in_support ⟨unitInterval.symm t,rfl⟩
  in_stratum := by
    rintro _ ⟨t,rfl⟩
    exact A.in_stratum ⟨unitInterval.symm t,rfl⟩
  source_frontier := A.target_frontier
  target_frontier := A.source_frontier
  outside := by
    intro t h0 h1
    change A.path (unitInterval.symm t) ∉ X
    apply A.outside
    · intro h
      apply h1
      simpa only [unitInterval.symm_symm,unitInterval.symm_zero] using congrArg unitInterval.symm h
    · intro h
      apply h0
      simpa only [unitInterval.symm_symm,unitInterval.symm_one] using congrArg unitInterval.symm h

def requestSource (A : ArcRequest X) : St A :=
  ⟨A.source,A.in_stratum ⟨0,A.path.source⟩⟩

def requestTarget (A : ArcRequest X) : St A :=
  ⟨A.target,A.in_stratum ⟨1,A.path.target⟩⟩

/-- Use one supplied endpoint flow for both actual straightened charts. -/
theorem request_straightened_endpoint_charts (N : NeatFrontier U X) (A : ArcRequest X) :
    ∃ (R : Set (W U)) (ε : ℝ) (F : HCLevelCollars N R ε)
      (Cs : TargetCollar N (reverseRequest A)) (Ct : TargetCollar N A),
      IsOpen R ∧ {A.source,A.target} ⊆ R ∧ 0 < ε ∧
      (∀ s ∈ Ioo (-Cs.ε) (5*Cs.ε), (Cs.axis s).val = F.fflow (A.source,-s)) ∧
      (∀ w ∈ Cs.chart.source,
        w.val ∈ A.support ∧ (Cs.chart w).2 = N.c - N.ρ w.val) ∧
      (∀ s ∈ Ioo (-Ct.ε) (5*Ct.ε), (Ct.axis s).val = F.fflow (A.target,-s)) ∧
      (∀ w ∈ Ct.chart.source,
        w.val ∈ A.support ∧ (Ct.chart w).2 = N.c - N.ρ w.val) := by
  obtain ⟨R,hR,hRT,ε,hε,⟨F⟩⟩ := request_endpoint_collars N A
  have hs : (reverseRequest A).target ∈ R := hRT (by simp [reverseRequest])
  obtain ⟨Cs,hCs,hCsH⟩ := target_collar_on_supplied_axis N (reverseRequest A) hε F hs
  obtain ⟨Ct,hCt,hCtH⟩ := target_collar_on_supplied_axis N A hε F (hRT (by simp))
  exact ⟨R,ε,F,Cs,Ct,hR,hRT,hε,hCs,hCsH,hCt,hCtH⟩

theorem positive_depth_iff_outside (N : NeatFrontier U X) (w : W U) :
    0 < N.c - N.ρ w ↔ w ∉ X := by
  have heq : w ∈ X ↔ N.c ≤ N.ρ w := Set.ext_iff.mp N.eq w
  rw [heq,not_le,sub_pos]

/-- The exterior points of this neighborhood can be joined in the exterior
by pulling back a path in a convex positive-depth half-ball. -/
def HasOuterJoinNeighborhood (A : ArcRequest X) (p : St A) : Prop :=
  ∃ V : Set (St A), IsOpen V ∧ p ∈ V ∧
    (∀ w ∈ V, w.val ∈ A.support) ∧
    ∀ x ∈ V, ∀ y ∈ V, x ∈ exterior A → y ∈ exterior A → JoinedIn (exterior A) x y

theorem straightened_collar_outer_neighborhood (N : NeatFrontier U X) (A : ArcRequest X)
    (D : TargetCollar N A)
    (hD : ∀ w ∈ D.chart.source,
      w.val ∈ A.support ∧ (D.chart w).2 = N.c - N.ρ w.val) :
    HasOuterJoinNeighborhood A (D.axis 0) := by
  let E := EuclideanSpace ℝ (Fin D.dim) × ℝ
  let e := D.chart
  have he0 : (0 : E) ∈ e.target := D.axis_in 0 ⟨by linarith [D.positive],by linarith [D.positive]⟩
  obtain ⟨r,hr,hrD⟩ := Metric.isOpen_iff.mp e.open_target 0 he0
  let V := e.source ∩ e ⁻¹' ball (0 : E) r
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hV0 : D.axis 0 ∈ V := by
    change e.symm (0:E) ∈ e.source ∩ e ⁻¹' ball (0:E) r
    refine ⟨e.map_target he0,?_⟩
    change e (e.symm (0:E)) ∈ ball (0:E) r
    rw [e.right_inv he0]
    exact mem_ball_self hr
  refine ⟨V,hV,hV0,fun w hw => (hD w hw.1).1,?_⟩
  intro x hx y hy hxO hyO
  let H : Set E := ball 0 r ∩ (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin D.dim)) ℝ) ⁻¹' Ioi 0
  have hH : Convex ℝ H := (convex_ball _ _).inter ((convex_Ioi _).linear_preimage _)
  have hm (w : St A) (hw : w ∈ V) (hwO : w ∈ exterior A) : e w ∈ H := by
    refine ⟨hw.2,?_⟩
    change 0 < (e w).2
    rw [(hD w hw.1).2]
    exact (positive_depth_iff_outside N w.val).mpr hwO.2
  have hmaps : e.symm '' H ⊆ exterior A := by
    rintro _ ⟨u,hu,rfl⟩
    have hut : u ∈ e.target := hrD hu.1
    have hys := e.map_target hut
    refine ⟨(hD _ hys).1,(positive_depth_iff_outside N _).mp ?_⟩
    rw [← (hD _ hys).2,e.right_inv hut]
    exact hu.2
  have hxH := hm x hx hxO
  have hyH := hm y hy hyO
  have hj := (hH.isPathConnected ⟨e x,hxH⟩).joinedIn (e x) hxH (e y) hyH
  have hmap := (hj.map (e.symm.continuousOn.mono (fun _ hu => hrD hu.1))).mono hmaps
  simpa only [e.left_inv hx.1,e.left_inv hy.1] using hmap

/-- Local joining laws at the actual request endpoints, using both charts
constructed from the supplied endpoint flow. -/
theorem request_outer_neighborhoods (N : NeatFrontier U X) (A : ArcRequest X) :
    HasOuterJoinNeighborhood A (requestSource A) ∧
      HasOuterJoinNeighborhood A (requestTarget A) := by
  obtain ⟨R,ε,F,Cs,Ct,_,_,_,_,hs,_,ht⟩ := request_straightened_endpoint_charts N A
  have hsource : Cs.axis 0 = requestSource A := Subtype.ext Cs.center
  have htarget : Ct.axis 0 = requestTarget A := Subtype.ext Ct.center
  have hS := straightened_collar_outer_neighborhood N (reverseRequest A) Cs hs
  have hT := straightened_collar_outer_neighborhood N A Ct ht
  rw [hsource] at hS
  rw [htarget] at hT
  exact ⟨hS,hT⟩
end Poincare4D.H1.Handle.H1I2.ARCTransport
