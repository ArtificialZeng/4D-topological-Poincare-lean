import A9XActualBendRegular4
import A9XNegativeBoundary4

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

/-- The actual rounded sheet has rank two in the root coordinates of any
compatible atlas covering the stage interior. -/
theorem negativeRoundedCore_in_compatible_charts {Q : LevelTree} (S : SmoothStage Q 2)
    (C : OrientedCharts FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular)
    (a : PortIndex Q 1) (hb : Q.sign 1 a.1 a.2 = true)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : LeftBendParameter) (hs : |s.val| ≤ bendWidth u.val)
    (z : Plane) (hz : z ∈ ({bendSourcePoint (leftBendMark a s) u,
      bendSourcePoint (rightBendMark a s) u} : Set Plane)) :
    let Y := (negativeRoundedCore a hb z).val
    let read := fun q : Plane => C.chart Y.val (negativeRoundedCore a hb q).val.val
    Y.val ∈ C.regular ∧ ContDiffAt ℝ ∞ read z ∧ Function.Injective (fderiv ℝ read z) := by
  letI := S.charts
  letI := S.manifold
  let g := fun q : Plane => (negativeRoundedCore a hb q).val
  let p := g z
  let f := fun x : Stage Q 2 => C.chart p.val x.val
  have hzC : p.val ∈ C.regular := hcover p (negativeCoreTrack_off_physicalBoundary S a hb 1 z)
  obtain ⟨hgs,hgr⟩ := negativeRoundedCore_regular_at_bends S a hb u hu₀ hu₁ s hs z hz
  obtain ⟨hfs,hfr⟩ := hC p hzC
  change p.val ∈ C.regular ∧ ContDiffAt ℝ ∞ (f ∘ g) z ∧
    Function.Injective (fderiv ℝ (f ∘ g) z)
  refine ⟨hzC,contMDiffAt_iff_contDiffAt.mp (hfs.comp z hgs),?_⟩
  have hd : Function.Injective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) (f ∘ g) z) := by
    rw [mfderiv_comp z (hfs.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))]
    exact hfr.1.comp hgr
  rwa [mfderiv_eq_fderiv] at hd

end Poincare4D.A9X
