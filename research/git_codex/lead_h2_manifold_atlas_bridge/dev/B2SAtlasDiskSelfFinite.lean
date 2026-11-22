import B2SAtlasBridge

noncomputable section
open Set Function Filter Metric
open scoped ContDiff Manifold Topology

namespace Poincare4D.B2S
open AtlasBridge
open ManifoldRelativeImmersion (IPlane JFour)
open ActualControlledSelfTransversality (controlledSelfTransversality_raw)
open ActualImmersionSelfPairs (selfPairs)

variable {L : Type} [TopologicalSpace L] [T2Space L] [ChartedSpace E4 L]
  [IsManifold I4 ∞ L]

/-- On the original manifold, an immersed avoiding disk with a protected
outer annulus admits a finite-double-pair replacement relative to that annulus.
Every conclusion uses the original target topology and boundaryless atlas. -/
theorem manifold_disk_self_finite_of_protected_annulus (D : DiskInput L) (g : ℂ → L)
    (hg : ContMDiff IPlane I4 ∞ g)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (htrack : g '' closedBall 0 1 ⊆ D.V \ D.A)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv IPlane I4 g z))
    {r : ℝ} (hr1 : r < 1) (hprotected : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    ∃ (G : ℂ → L) (C : Set ℂ), ContMDiff IPlane I4 ∞ G ∧
      (∀ z : Circle, G z.val = D.F z.val) ∧ G '' closedBall 0 1 ⊆ D.V \ D.A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv IPlane I4 G z)) ∧
      {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧ zw.1 ≠ zw.2 ∧ G zw.1 = G zw.2}.Finite ∧
      IsCompact C ∧ C ⊆ ball 0 r ∧ (∀ z ∉ C, G =ᶠ[𝓝 z] g) := by
  let : ChartedSpace H4 L := halfSpaceCharted
  let : IsManifold JFour ∞ L := halfSpaceManifold
  let S := closedBall (0 : ℂ) 1
  let U := ball (0 : ℂ) r
  have hS : IsCompact S := isCompact_closedBall _ _
  have hgHalf : ContMDiff IPlane JFour ∞ g := oldToHalf_smooth.comp hg
  have hgHalfRank : ∀ z ∈ S, Injective (mfderiv IPlane JFour g z) := by
    intro z hz v w heq
    apply himm z hz
    have hchain : mfderiv IPlane I4 g z =
        (mfderiv JFour I4 (id : L → L) (g z)).comp (mfderiv IPlane JFour g z) :=
      mfderiv_comp (I := IPlane) (I' := JFour) (I'' := I4) (f := g) (g := id) z
        (halfToOld_smooth.mdifferentiableAt (by simp)) (hgHalf.mdifferentiableAt (by simp))
    rw [hchain]
    exact congrArg (mfderiv JFour I4 (id : L → L) (g z)) heq
  have hgProtected : InjOn g (S \ U) := by
    intro z hz w hw heq
    exact hprotected
      ⟨le_of_not_gt (fun h => hz.2 (mem_ball_zero_iff.mpr h)), mem_closedBall_zero_iff.mp hz.1⟩
      ⟨le_of_not_gt (fun h => hw.2 (mem_ball_zero_iff.mpr h)), mem_closedBall_zero_iff.mp hw.1⟩ heq
  let O := D.V \ D.A
  have hO : IsOpen O := D.open_V.sdiff D.closed
  obtain ⟨G, hGHalf, hGHalfRank, _, _, _, hPairs, _, _, C, hC, hCU, hGerm, H, hEnd, _, hAlong⟩ :=
    controlledSelfTransversality_raw L g hgHalf S U hS isOpen_ball hgHalfRank
      (fun z _ => halfSpaceInterior (g z)) hgProtected Unit (fun _ => S) (fun _ => O)
      (fun _ => hS) (fun _ => hO) (fun _ z hz => htrack (mem_image_of_mem g hz))
  have hG : ContMDiff IPlane I4 ∞ G := halfToOld_smooth.comp hGHalf
  have hRank : ∀ z ∈ S, Injective (mfderiv IPlane I4 G z) := by
    intro z hz v w heq
    apply hGHalfRank z hz
    have hchain : mfderiv IPlane JFour G z =
        (mfderiv I4 JFour (id : L → L) (G z)).comp (mfderiv IPlane I4 G z) :=
      mfderiv_comp (I := IPlane) (I' := I4) (I'' := JFour) (f := G) (g := id) z
        (oldToHalf_smooth.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
    rw [hchain]
    exact congrArg (mfderiv I4 JFour (id : L → L) (G z)) heq
  refine ⟨G, C, hG, ?_, ?_, hRank, ?_, hC, hCU, hGerm⟩
  · intro z
    have hz : ‖z.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using z.property
    have hzC : z.val ∉ C := by
      intro hz'
      have h := mem_ball_zero_iff.mp (hCU hz')
      exact (not_lt_of_ge hr1.le) (hz ▸ h)
    exact (hGerm _ hzC).eq_of_nhds.trans (hboundary z)
  · rintro _ ⟨z, hz, rfl⟩
    have h := hAlong 1 () hz
    change H (1, z) ∈ O at h
    rwa [(hEnd z).2] at h
  · simpa only [selfPairs, S, mem_ofPred_eq, mem_closedBall_zero_iff] using hPairs

end Poincare4D.B2S
