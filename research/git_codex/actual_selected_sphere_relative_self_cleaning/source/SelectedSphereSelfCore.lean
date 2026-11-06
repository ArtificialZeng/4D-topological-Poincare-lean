import SelectedSphereSelfLiteral
import SpherePlanePullbackCore
import SpherePlaneControlWindowsCore
import SphereSupportedPasteCore
import SphereSelfPairTransportCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Actual relative spherical general position. Every compact-open constraint
is supplied from the original full incidence and the true protected windows.
The actual retained mixed foot is the puncture pole, never a fresh pole. -/
theorem actual_selected_sphere_relative_self_cleaning :
    selectedSphereRelativeSelfCleaningTarget := by
  classical
  intro X ι _ _ _ _ _ S hS hRank hInt g hg R hgRank hgInt E hPhysical iUnit
  obtain ⟨Ns, hNs, hFeetNs, _hNsSub, _hNsSep, hSInject, _hgInject⟩ :=
    ActualSphereMixedProtectedNeighborhoods.actual_sphere_mixed_protected
      X ι S hS hRank g hg R hgRank hgInt E hPhysical (fun _ => univ)
      (fun _ => isOpen_univ) (fun _ => mem_univ _)
  let N : Set X := ⋃ i, Ns i
  have hN : IsOpen N := isOpen_iUnion hNs
  have hFeetN : ∀ i, S (E i).val.1 ∈ N :=
    fun i => mem_iUnion.mpr ⟨i, hFeetNs i⟩
  let pole : CellBoundary 3 := (E iUnit).val.1
  obtain ⟨e, hSource, hTarget, hInvSmooth, hInvRank⟩ :=
    ActualNativeSpherePunctureChart.actual_native_sphere_puncture pole
  let d : ℂ → X := S ∘ e.symm
  obtain ⟨hd, hdRank, hdInt, hInv, _hSourceEval⟩ :=
    actual_sphere_plane_pullback X S hS hRank hInt pole e hSource hTarget
      hInvSmooth hInvRank
  change ContMDiff IPlane JFour ∞ d at hd
  change (∀ z, Injective (mfderiv IPlane JFour d z)) at hdRank
  change (∀ z, JFour.IsInteriorPoint (d z)) at hdInt
  obtain ⟨V, K, P, hV, _hK, hP, hFeet, _hClosure, hVK, _hKN,
      hPoleP, hPV, hUnique, _hOldDisjoint, rho, U, B, hRho, hU, _hUeq,
      hUball, hUdisj, hProtected, _hBeq, hB, _hUB, _hBball,
      _hMixedDisj, _hPoleDisj, hAvoidOpen, hAvoidMap, _hOutside, hLocalization⟩ :=
    actual_sphere_plane_control_windows X ι S hS.continuous g hg.continuous R E
      hPhysical iUnit N hN hSInject hFeetN e hSource hTarget
  let Avoid : Set X := ((g '' closedBall (0:ℂ) R) ∪ (S '' P))ᶜ
  let Bs : Bool → Set ℂ := fun b => if b then closedBall 0 rho else B
  let Os : Bool → Set X := fun b => if b then {x | JFour.IsInteriorPoint x} else Avoid
  have hBs : ∀ b, IsCompact (Bs b) := by
    intro b
    cases b
    · exact hB
    · exact isCompact_closedBall 0 rho
  have hOs : ∀ b, IsOpen (Os b) := by
    intro b
    cases b
    · exact hAvoidOpen
    · exact JFour.isOpen_interior (n := ∞) (by simp)
  have hdMaps : ∀ b, MapsTo d (Bs b) (Os b) := by
    intro b
    cases b
    · exact hAvoidMap
    · exact fun z _ => hdInt z
  obtain ⟨β, hβ, hβRank, hβInt, _hRelative, hTrans, hFinite, _hInvolution,
      _hDoubleFinite, C, hC, hCU, hGerm, Hplane, hEnds, hFixed, hControls⟩ :=
    ActualControlledSelfTransversality.controlledSelfTransversality_raw X d hd
      (closedBall 0 rho) U (isCompact_closedBall 0 rho) hU
      (fun z _ => hdRank z) (fun z _ => hdInt z) hProtected Bool Bs Os hBs hOs hdMaps
  have hCball : C ⊆ ball 0 rho := hCU.trans hUball
  have hβRankAll : ∀ z, Injective (mfderiv IPlane JFour β z) := by
    intro z
    by_cases hz : z ∈ closedBall 0 rho
    · exact hβRank z hz
    · have hzC : z ∉ C := fun h => hz (ball_subset_closedBall (hCball h))
      rw [(hGerm z hzC).mfderiv_eq]
      exact hdRank z
  have hβIntAll : ∀ z, JFour.IsInteriorPoint (β z) := by
    intro z
    by_cases hz : z ∈ closedBall 0 rho
    · exact hβInt z hz
    · have hzC : z ∉ C := fun h => hz (ball_subset_closedBall (hCball h))
      rw [(hGerm z hzC).eq_of_nhds]
      exact hdInt z
  obtain ⟨_hCompactSupport, _hSupportSource, _hPoleSupport, S', hS', hInvChart,
      _hChart, _hSphereGerm, hRankTransfer, hIntTransfer, H, hHChart,
      hSphereEnds, hSphereFixed, _hSphereHGerm, hHomotopyInterior⟩ :=
    actual_sphere_supported_paste X S hS pole e hSource hTarget C hC β hβ Hplane
      hEnds hFixed
  have hAwaySupport : ∀ p ∈ K, p ∉ e.symm '' C := by
    rintro p hp ⟨z, hz, rfl⟩
    exact disjoint_left.mp hUdisj (hCU hz) hp
  have hFixV : ∀ t p, p ∈ V → H (t,p) = S p :=
    fun t p hp => hSphereFixed t p (hAwaySupport p (hVK hp))
  have hNewFixed : ∀ p, p ∈ V → S' p = S p := by
    intro p hp
    exact (hSphereEnds p).2.symm.trans (hFixV 1 p hp)
  have hHInterior : ∀ t p, JFour.IsInteriorPoint (H (t,p)) := by
    apply hHomotopyInterior hInt
    intro t z hz
    exact hControls t true (ball_subset_closedBall (hCball hz))
  have hNotVSource : ∀ p, p ∉ V → p ∈ e.source := by
    intro p hp
    rw [hSource]
    change p ≠ pole
    intro heq
    apply hp
    simpa only [heq] using hFeet iUnit
  have hNotVCoordinate : ∀ p, p ∉ V → e p ∈ B := by
    intro p hp
    rw [_hBeq]
    exact mem_image_of_mem e hp
  have hHAvoid : ∀ t p, p ∉ V → H (t,p) ∈ Avoid := by
    intro t p hp
    have h := hControls t false (hNotVCoordinate p hp)
    change Hplane (t,e p) ∈ Avoid at h
    have heq : H (t,p) = Hplane (t,e p) := by
      have hleft : e.symm (e p) = p := e.toPartialEquiv.left_inv (hNotVSource p hp)
      exact (congrArg (fun q => H (t,q)) hleft).symm.trans (hHChart t (e p))
    rw [heq]
    exact h
  have hPoleUnique : ∀ p ∈ P, ∀ q, S' p = S' q → p = q := by
    intro p hp q hpq
    have hpV := hPV hp
    by_cases hqV : q ∈ V
    · apply hUnique p (hVK hpV) q
      exact (hNewFixed p hpV).symm.trans (hpq.trans (hNewFixed q hqV))
    · have ha := hHAvoid 1 q hqV
      change H (1,q) ∉ (g '' closedBall (0:ℂ) R) ∪ S '' P at ha
      apply False.elim
      apply ha
      apply Or.inr
      refine ⟨p, hp, ?_⟩
      exact (hNewFixed p hpV).symm.trans (hpq.trans (hSphereEnds q).2.symm)
  have hPairLocalization : ∀ p q : CellBoundary 3, p ≠ q → S' p = S' q →
      p ∈ e.source ∧ q ∈ e.source ∧ e p ∈ closedBall 0 rho ∧
        e q ∈ closedBall 0 rho := by
    intro p q hpq heq
    have hpP : p ∉ P := fun hp => hpq (hPoleUnique p hp q heq)
    have hqP : q ∉ P := fun hq => hpq (hPoleUnique q hq p heq.symm).symm
    exact ⟨(hLocalization p hpP).1, (hLocalization q hqP).1,
      (hLocalization p hpP).2, (hLocalization q hqP).2⟩
  obtain ⟨hSphereTrans, hSphereFinite⟩ := actual_sphere_self_pair_transport
    X S' hS' pole e hSource hTarget β (funext hInvChart)
      (closedBall 0 rho) hTrans hFinite hPairLocalization
  refine ⟨S', hS', hRankTransfer hRank hβRankAll, hIntTransfer hInt hβIntAll,
    hSphereTrans, hSphereFinite, H, hSphereEnds, V, hV, hFeet, hFeet iUnit,
    hFixV, hHInterior, ?_⟩
  intro t p y
  constructor
  · intro heq
    by_cases hp : p ∈ V
    · have hOld : S p = g (y:ℂ) := (hFixV t p hp).symm.trans heq
      obtain ⟨i, hi⟩ := E.surjective ⟨(p,y), hOld⟩
      exact ⟨i, (congrArg Subtype.val hi).symm⟩
    · have ha := hHAvoid t p hp
      exact False.elim (ha (Or.inl ⟨(y:ℂ), y.property, heq.symm⟩))
  · rintro ⟨i, hi⟩
    have hp : p = (E i).val.1 := congrArg Prod.fst hi
    have hy : y = (E i).val.2 := congrArg Prod.snd hi
    rw [hp, hy, hFixV t _ (hFeet i)]
    exact (E i).property

theorem actual_selected_sphere_relative_self_cleaning_literal :
    selectedSphereRelativeSelfCleaningLiteralTarget :=
  selectedSphereRelativeSelfCleaning_exact.mp actual_selected_sphere_relative_self_cleaning

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_selected_sphere_relative_self_cleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_selected_sphere_relative_self_cleaning_literal
