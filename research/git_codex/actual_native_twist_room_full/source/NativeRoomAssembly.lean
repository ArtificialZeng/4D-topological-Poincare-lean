import CanonicalLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney SameRichCollarGenericDisk
open ActualNativeTwistRoom ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

theorem native_room (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set Plane)
    (B : ProtectedGenericDisk W.collar F N) : Nonempty (NativeRoom A E W F N B) := by
  obtain ⟨R,d,hd,hdR,hprod,hbase,hside,hint,_hframe⟩ := original_marked_components A γL γR E W F N B
  let n := E.edges.F.P.normal
  have hn : ∀ t,n t≠0 := E.edges.F.P.normal_ne_zero
  have hs : ContDiff ℝ ∞ n := E.edges.F.P.normal_smooth
  let Phi := nativeChart O T a n hn hs R
  have hbox : box d⊆Phi.source := by
    intro q hq
    apply (nativeChart_source O T a n hn hs R q).mpr
    exact ⟨(hprod q hq).1,by simpa only [Metric.mem_ball,dist_zero_right] using (hprod q hq).2⟩
  have hcenterbox : ActualNativeTwistRoom.center∈box d := by simp [ActualNativeTwistRoom.center,box,hd]
  have hsheetvalues : ∀ t v, |t-1/2|<d → |v|<d → Phi ![t,v,0,0]=normalSlice O T a (R.chart (t,v)) := by
    intro t v ht hv
    have hq : ![t,v,0,0]∈Phi.source := hbox (by simpa [box,hd] using And.intro ht hv)
    obtain ⟨_hp,z,hz,hval⟩ := nativeChart_formula O T a n hn hs R _ hq
    have ha : z=a := by apply Subtype.ext; simpa [normalPoint] using hz
    rw [hval,ha]
    rfl
  have hcenterval : Phi ActualNativeTwistRoom.center=A.arcs.leftExtension (1/2) := by
    have h := hsheetvalues (1/2) 0 (by simpa using hd) (by simpa using hd)
    change Phi ![1/2,0,0,0]=_
    rw [h,R.axis (1/2) (by simpa using R.positive)]
    exact E.edges.F.left_arc (1/2)
  refine ⟨⟨R,d,hd,hdR,Phi,hbox,hbox hcenterbox,hcenterval,
    nativeChart_target_tube O T a n hn hs R,nativeChart_smooth O T a n hn hs R,
    nativeChart_inverse_smooth O T a n hn hs R,?_,?_,?_,hsheetvalues,?_,hside,hint⟩⟩
  · intro q hq
    exact nativeChart_formula O T a n hn hs R q hq
  · intro t σ ht hσ
    obtain ⟨hk,hm,z,hz,hB⟩ := hbase t σ ht hσ
    have hq : ![t,0,σ,0]∈Phi.source := hbox (by simpa [box,hd] using And.intro ht hσ)
    obtain ⟨_hp,z',hz',hval⟩ := nativeChart_formula O T a n hn hs R _ hq
    have hzz : z'=z := by apply Subtype.ext; simpa [normalPoint,hz] using hz'
    refine ⟨hk,hm,?_⟩
    rw [hval,hzz]
    change (T (z,R.chart (t,0))).val=_
    rw [R.axis t (ht.trans_le hdR)]
    exact hB.symm
  · intro q hq
    obtain ⟨_hp,z,hz,hval⟩ := nativeChart_formula O T a n hn hs R q hq
    rw [hval]
    exact original_sheet_formula A γL γR E q (R.chart (q 0,q 1)) z hz
  · exact canonical_lift_from_sheet O T a R Phi (nativeChart_smooth O T a n hn hs R) d hd hdR hbox hsheetvalues

/-- UNCHANGED original terminal, no strengthened premises. -/
theorem actualNativeTwistRoomTarget_holds :
    actualNativeTwistRoomTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B
  exact native_room A γL γR E W F N B

theorem originalTarget_holds : originalTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) :=
  actualNativeTwistRoomTarget_holds
end Poincare4D.ActualNativeTwistRoomFull
