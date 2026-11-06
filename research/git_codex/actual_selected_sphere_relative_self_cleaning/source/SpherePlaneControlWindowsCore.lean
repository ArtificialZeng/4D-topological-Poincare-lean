import SpherePlaneControlWindowsLiteral
import SphereProtectedWindowsCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelectedSphereRelativeSelfCleaning
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ActualExpandedSphereResidualLedger (expandedSphereHits)

/-- Transfer the protected spherical windows to one compact planar problem. -/
theorem actual_sphere_plane_control_windows : spherePlaneControlWindowsTarget := by
  classical
  intro X ι _ _ _ S hS g hg R E _hPhysical iUnit N hN hInjN hFeetN e hSource hTarget
  obtain ⟨V, K, P, hV, hK, hP, hFeet, hClosure, hKN, hPole, hPV, hUnique, hPoleAvoid⟩ :=
    actual_sphere_protected_windows (CellBoundary 3) X ι S hS N hN hInjN
      (fun i => (E i).val.1) hFeetN iUnit
  have hVK : V ⊆ K := hClosure ▸ subset_closure
  have hInteriorV : interior P ⊆ V := interior_subset.trans hPV
  have hChartSource : (interior P)ᶜ ⊆ e.source := by
    intro p hp
    rw [hSource]
    intro he
    apply hp
    rw [mem_singleton_iff.mp he]
    exact hPole
  have hVComp : Vᶜ ⊆ (interior P)ᶜ := compl_subset_compl.mpr hInteriorV
  have hVSource : Vᶜ ⊆ e.source := hVComp.trans hChartSource
  have hChartCont := e.contMDiffOn.continuousOn
  have hCompactOut : IsCompact ((interior P)ᶜ : Set (CellBoundary 3)) :=
    isOpen_interior.isClosed_compl.isCompact
  have hCompactChart : IsCompact (e '' (interior P)ᶜ) :=
    hCompactOut.image_of_continuousOn (hChartCont.mono hChartSource)
  obtain ⟨rho, hRho, hBound⟩ := hCompactChart.isBounded.subset_ball_lt (0 : ℝ) (0 : ℂ)
  have hInTarget (z : ℂ) : z ∈ e.target := by
    rw [hTarget]
    exact mem_univ z
  have hInvCont : Continuous e.symm := by
    apply continuousOn_univ.mp
    simpa only [show e.symm.source = e.target from rfl, hTarget]
      using e.symm.contMDiffOn.continuousOn
  have hOutsideBall (z : ℂ) (hz : z ∉ ball 0 rho) : e.symm z ∈ P := by
    by_contra hOut
    apply hz
    exact hBound ⟨e.symm z, fun h => hOut (interior_subset h),
      e.toPartialEquiv.right_inv (hInTarget z)⟩
  have hOutsideP (p : CellBoundary 3) (hp : p ∉ P) :
      p ∈ e.source ∧ e p ∈ closedBall 0 rho := by
    have hpOut : p ∈ (interior P)ᶜ := fun hi => hp (interior_subset hi)
    exact ⟨hChartSource hpOut, ball_subset_closedBall (hBound ⟨p, hpOut, rfl⟩)⟩

  let U : Set ℂ := ball 0 rho \ (e.symm ⁻¹' K)
  let B : Set ℂ := e '' Vᶜ
  let d : ℂ → X := S ∘ e.symm
  have hU : IsOpen U := isOpen_ball.sdiff (hK.isClosed.preimage hInvCont)
  have hDisjointK : Disjoint U (e.symm ⁻¹' K) :=
    disjoint_left.mpr (fun _ hz hKz => hz.2 hKz)
  have hWorkK (z : ℂ) (hz : z ∈ closedBall 0 rho \ U) : e.symm z ∈ K := by
    by_cases hBall : z ∈ ball 0 rho
    · by_contra hNotK
      exact hz.2 ⟨hBall, hNotK⟩
    · exact hVK (hPV (hOutsideBall z hBall))
  have hInjD : InjOn d (closedBall 0 rho \ U) := by
    intro x hx y _hy hxy
    have hEq := hUnique (e.symm x) (hWorkK x hx) (e.symm y) hxy
    calc
      x = e (e.symm x) := (e.toPartialEquiv.right_inv (hInTarget x)).symm
      _ = e (e.symm y) := congrArg e hEq
      _ = y := e.toPartialEquiv.right_inv (hInTarget y)
  have hCompactB : IsCompact B :=
    hV.isClosed_compl.isCompact.image_of_continuousOn (hChartCont.mono hVSource)
  have hUB : U ⊆ B := by
    intro z hz
    exact ⟨e.symm z, fun h => hz.2 (hVK h), e.toPartialEquiv.right_inv (hInTarget z)⟩
  have hBBall : B ⊆ ball 0 rho := by
    rintro _ ⟨p, hp, rfl⟩
    exact hBound ⟨p, hVComp hp, rfl⟩
  have hImage : d '' B = S '' Vᶜ := by
    ext x
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (congrArg S (e.toPartialEquiv.left_inv (hVSource hp))).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, ⟨p, hp, rfl⟩, congrArg S (e.toPartialEquiv.left_inv (hVSource hp))⟩
  have hAvoidG : Disjoint (d '' B) (g '' closedBall 0 R) := by
    rw [hImage]
    apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨y, hy, heq⟩
    let z : expandedSphereHits S g R := ⟨(p, ⟨y, hy⟩), heq.symm⟩
    obtain ⟨i, hi⟩ := E.surjective z
    have hFirst : (E i).val.1 = p :=
      congrArg (fun a : expandedSphereHits S g R => a.val.1) hi
    apply hp
    rw [← hFirst]
    exact hFeet i
  have hAvoidP : Disjoint (d '' B) (S '' P) := hImage.symm ▸ hPoleAvoid
  have hAvoidOpen : IsOpen ((g '' closedBall 0 R) ∪ (S '' P))ᶜ :=
    (((isCompact_closedBall (0 : ℂ) R).image hg).isClosed.union
      (hP.image hS).isClosed).isOpen_compl
  have hAvoidMap : MapsTo d B (((g '' closedBall 0 R) ∪ (S '' P))ᶜ) := by
    intro z hz hBad
    rcases hBad with hBad | hBad
    · exact disjoint_left.mp hAvoidG ⟨z, hz, rfl⟩ hBad
    · exact disjoint_left.mp hAvoidP ⟨z, hz, rfl⟩ hBad
  exact ⟨V, K, P, hV, hK, hP, hFeet, hClosure, hVK, hKN, hPole, hPV, hUnique,
    hPoleAvoid, rho, U, B, hRho, hU, rfl, sdiff_subset, hDisjointK, hInjD,
    rfl, hCompactB, hUB, hBBall, hAvoidG, hAvoidP, hAvoidOpen, hAvoidMap, hOutsideBall, hOutsideP⟩

theorem actual_sphere_plane_control_windows_literal : spherePlaneControlWindowsLiteralTarget :=
  spherePlaneControlWindows_exact.mp actual_sphere_plane_control_windows

end Poincare4D.ActualSelectedSphereRelativeSelfCleaning
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_plane_control_windows
#print axioms Poincare4D.ActualSelectedSphereRelativeSelfCleaning.actual_sphere_plane_control_windows_literal
