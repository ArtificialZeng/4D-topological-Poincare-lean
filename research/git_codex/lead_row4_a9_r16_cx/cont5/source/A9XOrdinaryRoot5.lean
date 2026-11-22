import A9XJoinSource5
import A9XJoinSpec5
import A9XNegativePin4
import A9XPositiveStationary4

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

theorem joinedCore_ordinary_in_compatible_atlas {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (j : Bool) (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : OrdinaryJoinParameter (Q.sign 1 a.1 a.2))
    (hs : |s.val| < joinBandWidth (Q.sign 1 a.1 a.2)) :
    let z := bendSourcePoint (ordinaryJoinMark a j s) u
    let Y := (joinedCore a z).val
    let read := fun q : Plane => C.chart Y.val (joinedCore a q).val.val
    Y.val ∈ C.regular ∧ ContDiffAt ℝ ∞ read z ∧ Function.Injective (fderiv ℝ read z) := by
  letI := S.charts
  letI := S.manifold
  let z := bendSourcePoint (ordinaryJoinMark a j s) u
  let g := fun q : Plane => (joinedCore a q).val
  let p := g z
  let f := fun x : Stage Q 2 => C.chart p.val x.val
  have hzC : p.val ∈ C.regular := hcover p (joinTrack_off_physicalBoundary S a 1 z)
  obtain ⟨hgs,hgr⟩ := joinedCore_regular_at_ordinary S a j u hu₀ hu₁ s hs
  obtain ⟨hfs,hfr⟩ := hC p hzC
  change p.val ∈ C.regular ∧ ContDiffAt ℝ ∞ (f ∘ g) z ∧
    Function.Injective (fderiv ℝ (f ∘ g) z)
  refine ⟨hzC,contMDiffAt_iff_contDiffAt.mp (hfs.comp z hgs),?_⟩
  have hd : Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) (f ∘ g) z) := by
    rw [mfderiv_comp z (hfs.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))]
    exact hfr.1.comp hgr
  rwa [mfderiv_eq_fderiv] at hd

theorem joinTrack_spec {Q : LevelTree} (S : SmoothStage Q 2) (a : PortIndex Q 1) :
    IsProperMap (joinTrack a) ∧ IsProperMap (joinedCore a) ∧
      IsClosed (joinSupport a) ∧ IsClosed (joinTaperSupport a) ∧
      (∀ z, joinTrack a (0,z) = actualExtendedCore Q a z) ∧
      (∀ z, joinTrack a (1,z) = joinedCore a z) ∧
      (∀ m z, z ∉ joinTaperSupport a → joinTrack a (m,z) = actualExtendedCore Q a z) ∧
      (∀ m z, (joinTrack a (m,z)).val ∉ physicalBoundary Q 2) ∧
      (∀ (r : ℝ) (hr : 0 < r ∧ r < 1) m z p,
        joinTrack a (m,z) = A9A.inwardTorus Q r hr a p ↔
          actualExtendedCore Q a z = A9A.inwardTorus Q r hr a p) :=
  ⟨joinTrack_proper a,joinedCore_proper a,joinSupport_closed a,joinTaperSupport_closed a,
    joinTrack_zero a,joinTrack_one a,joinTrack_fixed_off_taper a,
    joinTrack_off_physicalBoundary S a,joinTrack_torus_incidence_iff a⟩

def positivePinnedJoinTrack : C(unitInterval × Plane,Complement unaryTower) := joinTrack unaryPort
def negativePinnedJoinTrack : C(unitInterval × Plane,Complement negativeUnaryTower) := joinTrack negativeUnaryPort

theorem positivePinnedJoinTrack_proper : IsProperMap positivePinnedJoinTrack := joinTrack_proper unaryPort
theorem negativePinnedJoinTrack_proper : IsProperMap negativePinnedJoinTrack := joinTrack_proper negativeUnaryPort

private def ordinaryJoinHalfTime : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

private def ordinaryCentre (b : Bool) : OrdinaryJoinParameter b :=
  ⟨0,⟨neg_nonpos.mpr (joinBandWidth_bounds b).1.le,(joinBandWidth_bounds b).1.le⟩⟩

/-- Concrete, nonempty instances of the ordinary source windows on the
two pinned unary towers. Both ordinary port joins occur in each test. -/
theorem pinnedOrdinaryWindows_actual :
    (∀ j, letI := positivePinnedR32.smoothStage.charts
      let z := bendSourcePoint (ordinaryJoinMark unaryPort j (ordinaryCentre false)) ordinaryJoinHalfTime
      ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ (fun q => (joinedCore unaryPort q).val) z) ∧
    (∀ j, letI := negativePinnedR32.smoothStage.charts
      let z := bendSourcePoint (ordinaryJoinMark negativeUnaryPort j (ordinaryCentre true)) ordinaryJoinHalfTime
      ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ (fun q => (joinedCore negativeUnaryPort q).val) z) := by
  have h₀ : 0 < ordinaryJoinHalfTime.val := by norm_num [ordinaryJoinHalfTime]
  have h₁ : ordinaryJoinHalfTime.val < 1 := by norm_num [ordinaryJoinHalfTime]
  exact ⟨fun j => (joinedCore_regular_at_ordinary positivePinnedR32.smoothStage unaryPort j
    ordinaryJoinHalfTime h₀ h₁ (ordinaryCentre false)
    (by change |(ordinaryCentre false).val| < joinBandWidth false
        simpa [ordinaryCentre] using (joinBandWidth_bounds false).1)).1,
    fun j => (joinedCore_regular_at_ordinary negativePinnedR32.smoothStage negativeUnaryPort j
      ordinaryJoinHalfTime h₀ h₁ (ordinaryCentre true)
      (by change |(ordinaryCentre true).val| < joinBandWidth true
          simpa [ordinaryCentre] using (joinBandWidth_bounds true).1)).1⟩

end Poincare4D.A9X
