import A9XChildDoublePoints6
import A9XChildCrossingRank6
import A9XPinnedTori6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteKinkPorts (center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

def JoinedCoreNoExteriorDoublePoints {Q : LevelTree} (a : PortIndex Q 1) : Prop :=
  ∀ x y : Plane, (outerRadius (childCount Q 1 a) < ‖x‖ ∨ outerRadius (childCount Q 1 a) < ‖y‖) →
    joinedCore a x = joinedCore a y → x = y

theorem joinedCore_doublePoints_of_noExterior {Q : LevelTree} (a : PortIndex Q 1)
    (h : JoinedCoreNoExteriorDoublePoints a) (x y : Plane)
    (hne : x ≠ y) (hxy : joinedCore a x = joinedCore a y) :
    ∃ k : Fin (childCount Q 1 a),
      (x = center (k,false) ∧ y = center (k,true)) ∨ (x = center (k,true) ∧ y = center (k,false)) := by
  have hx : ‖x‖ ≤ outerRadius (childCount Q 1 a) :=
    le_of_not_gt (fun hx => hne (h x y (Or.inl hx) hxy))
  have hy : ‖y‖ ≤ outerRadius (childCount Q 1 a) :=
    le_of_not_gt (fun hy => hne (h x y (Or.inr hy) hxy))
  let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨x,mem_closedBall_zero_iff.mpr hx⟩
  let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨y,mem_closedBall_zero_iff.mpr hy⟩
  let v := (Q.children 1).symm a
  have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
    (joinTrack_disk a 1 X).symm.trans ((congrArg Subtype.val hxy).trans (joinTrack_disk a 1 Y))
  have H' := SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H
  rcases childDisk_coincidence_classification (Q.sign 2 v) X Y H' with he | he
  · exact (hne (congrArg Subtype.val he)).elim
  · exact he

theorem joinedCore_child_crossing_transverseAt {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (k : Fin (childCount Q 1 a))
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedCore a))
    (hI : I.source.regular = univ)
    (h₀ : CoreSourceStandardAt I.source (center (k,false)))
    (h₁ : CoreSourceStandardAt I.source (center (k,true))) :
    TransverseAt I I (center (k,false)) (center (k,true)) := by
  refine ⟨hI.symm ▸ mem_univ _,hI.symm ▸ mem_univ _,joinedCore_child_centres_meet a k,?_⟩
  unfold intersectionDerivative
  rw [coreSheet_deriv_of_standardAt C a I.source _ _ h₀,
    coreSheet_deriv_of_standardAt C a I.source _ _ h₁]
  exact joinedCore_child_crossing_det S C hC hcover a k

def joinedCoreNormalCrossingsOfNoExterior {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (k : Fin (childCount Q 1 a)) (hk : ∀ j, j = k)
    (I : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) (joinedCore a))
    (hI : I.source.regular = univ)
    (h₀ : CoreSourceStandardAt I.source (center (k,false)))
    (h₁ : CoreSourceStandardAt I.source (center (k,true)))
    (hE : JoinedCoreNoExteriorDoublePoints a) : NormalCrossings I where
  count := 1
  first _ := center (k,false)
  second _ := center (k,true)
  distinct _ := child_centres_distinct k
  transverse _ := joinedCore_child_crossing_transverseAt S C hC hcover a k I hI h₀ h₁
  complete x y hne := by
    constructor
    · intro hxy
      obtain ⟨j,hj⟩ := joinedCore_doublePoints_of_noExterior a hE x y hne hxy
      rw [hk j] at hj
      exact ⟨0,hj.imp (fun ⟨hx,hy⟩ => ⟨hx.symm,hy.symm⟩)
        (fun ⟨hx,hy⟩ => ⟨hy.symm,hx.symm⟩)⟩
    · rintro ⟨i,⟨hx,hy⟩ | ⟨hx,hy⟩⟩
      · rw [← hx,← hy]
        exact joinedCore_child_centres_meet a k
      · rw [← hx,← hy]
        exact (joinedCore_child_centres_meet a k).symm
  simple i j _ := Subsingleton.elim i j

end Poincare4D.A9X
