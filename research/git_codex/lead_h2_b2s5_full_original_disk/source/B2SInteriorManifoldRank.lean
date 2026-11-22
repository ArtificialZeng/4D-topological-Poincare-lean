import B2SInteriorManifoldCircleTube
import B2SInteriorRank
import OpenHomotopyMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace Poincare4D.B2S

open AtlasBridge (H4 I4 halfSpaceCharted halfSpaceManifold halfSpaceInterior atlasIdentity)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualRelativeImmersionOpenHomotopy (relativeImmersionOpenHomotopy_raw)

-- The source shell estimate is independent of the target atlas.
open Lean in
local macro "closedAnnulusSubset" : term =>
  pure (mkIdent (mkPrivateNameCore `B2SInteriorRank
    `Poincare4D.B2S.exists_closed_annulus_subset))

/-- Repair the actual avoiding disk in its original manifold class, with compact
interior support and one open injective neighborhood of the original circle. -/
theorem exists_manifold_rank_disk_with_protected_annulus
    {L : Type} [TopologicalSpace L] [T2Space L] [ChartedSpace E4 L] [IsManifold I4 ∞ L]
    (D : DiskInput L) (F : ℂ → L)
    (hF : ContMDiff IPlane I4 ∞ F)
    (hboundary : ∀ z : Circle, F z.val = D.F z.val)
    (himage : F '' closedBall (0 : ℂ) 1 ⊆ D.V \ D.A)
    (N : Set ℂ) (hN : IsOpen N) (hSN : sphere (0 : ℂ) 1 ⊆ N)
    (hRank : ∀ z ∈ N, Injective (mfderiv IPlane I4 F z)) :
    ManifoldRankAnnulus D F := by
  obtain ⟨s, hs0, hs1, hshell⟩ := closedAnnulusSubset hN hSN
  let S := closedBall (0 : ℂ) 1
  let U := ball (0 : ℂ) s
  let O := D.V \ D.A
  have hS : IsCompact S := isCompact_closedBall _ _
  have hUS : U ⊆ S := ball_subset_closedBall.trans (closedBall_subset_closedBall hs1.le)
  have hO : IsOpen O := D.open_V.sdiff D.closed
  let : ChartedSpace H4 L := halfSpaceCharted
  let : IsManifold JFour ∞ L := halfSpaceManifold
  let e := atlasIdentity (L := L)
  have hFHalf : ContMDiff IPlane JFour ∞ F := e.contMDiff.comp hF
  have hFHalfRank (z : ℂ) (hz : z ∈ S) (hn : z ∉ U) :
      Injective (mfderiv IPlane JFour F z) := by
    intro v w hvw
    apply hRank z (hshell ⟨hz, hn⟩)
    have hchain : mfderiv IPlane I4 F z =
        (mfderiv JFour I4 e.symm (F z)).comp (mfderiv IPlane JFour F z) :=
      mfderiv_comp (I := IPlane) (I' := JFour) (I'' := I4) (f := F) (g := e.symm) z
        (e.symm.contMDiff.mdifferentiableAt (by simp)) (hFHalf.mdifferentiableAt (by simp))
    rw [hchain]
    exact congrArg (mfderiv JFour I4 e.symm (F z)) hvw
  obtain ⟨g, hgHalf, hgHalfRank, _, _, C, hC, hCU, hGerm, H, hEnd, hRel, hStay⟩ :=
    relativeImmersionOpenHomotopy_raw L F hF.continuous S S (∅ : Set ℂ) U
      hS hS isCompact_empty isOpen_ball Subset.rfl (empty_subset U) hUS
      (fun z _ => hFHalf z) hFHalfRank (fun z _ => halfSpaceInterior (F z))
      Unit (fun _ => S) (fun _ => O) (fun _ => hS) (fun _ => hO)
      (fun _ z hz => himage (mem_image_of_mem F hz))
  have hg : ContMDiff IPlane I4 ∞ g := e.symm.contMDiff.comp hgHalf
  have hgRank (z : ℂ) (hz : z ∈ S) : Injective (mfderiv IPlane I4 g z) := by
    intro v w hvw
    apply hgHalfRank z hz
    have hchain : mfderiv IPlane JFour g z =
        (mfderiv I4 JFour e (g z)).comp (mfderiv IPlane I4 g z) :=
      mfderiv_comp (I := IPlane) (I' := I4) (I'' := JFour) (f := g) (g := e) z
        (e.contMDiff.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    rw [hchain]
    exact congrArg (mfderiv I4 JFour e (g z)) hvw
  have hgImage : g '' S ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hStay () 1 z hz
    change H (1, z) ∈ O at h
    rwa [(hEnd z).2] at h
  have hSC : sphere (0 : ℂ) 1 ⊆ Cᶜ := by
    intro z hz hzC
    have hlt := mem_ball_zero_iff.mp (hCU hzC)
    rw [mem_sphere_zero_iff_norm.mp hz] at hlt
    exact hs1.not_gt hlt
  have hgBoundary (z : Circle) : g z.val = D.F z.val :=
    (hGerm z.val (hSC z.property)).eq_of_nhds.trans (hboundary z)
  have hinjCircle : InjOn g (sphere (0 : ℂ) 1) := by
    intro x hx y hy hxy
    have he : D.F x = D.F y :=
      (hgBoundary ⟨x, hx⟩).symm.trans (hxy.trans (hgBoundary ⟨y, hy⟩))
    exact congrArg Subtype.val
      (D.boundary_embedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  obtain ⟨P, hP, hSP, hInj⟩ := exists_open_injOn_of_manifold_circle g hg hinjCircle
    (fun z hz => hgRank z (sphere_subset_closedBall hz))
  let W := Cᶜ ∩ P
  have hW : IsOpen W := hC.isClosed.isOpen_compl.inter hP
  have hSW : sphere (0 : ℂ) 1 ⊆ W := fun z hz => ⟨hSC hz, hSP hz⟩
  obtain ⟨r, hr0, hr1, hr⟩ := closedAnnulusSubset hW hSW
  exact ⟨g, C, W, s, r, hg, hgImage, hgRank, hs0, hs1, hC, hCU, hGerm, hW, hSW,
    fun z hz => hGerm z hz.1, hInj.mono inter_subset_right, hgBoundary, hr0, hr1,
    hS.inter_right isOpen_ball.isClosed_compl, hr, hInj.mono (hr.trans inter_subset_right),
    H, hEnd, hRel, fun t z hz => hStay () t z hz⟩

end Poincare4D.B2S
