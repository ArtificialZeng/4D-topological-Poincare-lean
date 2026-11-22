import B2SDiskHalfSpace
import B2SDiskReparam
import ControlledSelfMain

noncomputable section
open Set Function Filter Metric
open scoped ContDiff Manifold Topology
namespace Poincare4D.B2S
open DiskHalfSpace
open ActualControlledSelfTransversality (controlledSelfTransversality_raw)
open ActualImmersionSelfPairs (selfPairs)

/-- The actual controlled theorem gives a normal disk from an immersed, avoiding filling
with a protected injective outer annulus. The new disk keeps the germs off a compact
subset of the interior perturbation region. -/
theorem euclidean_normal_disk_of_protected_annulus (D : DiskInput E4) (g : ℂ → E4)
    (hg : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g)
    (hboundary : ∀ z : Circle, g z.val = D.F z.val)
    (htrack : g '' closedBall 0 1 ⊆ D.V \ D.A)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z))
    {r : ℝ} (_hr : 0 < r) (hr1 : r < 1)
    (hprotected : InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    ∃ (N : EuclideanNormalDisk D) (C : Set ℂ), IsCompact C ∧ C ⊆ ball 0 r ∧
      ∀ z ∉ C, N.F =ᶠ[𝓝 z] g := by
  let S := closedBall (0 : ℂ) 1
  let U := ball (0 : ℂ) r
  have hS : IsCompact S := isCompact_closedBall _ _
  have hUS : U ⊆ S := (ball_subset_ball hr1.le).trans ball_subset_closedBall
  let d : ℂ → Half := push ∘ g
  have hd : ContMDiff 𝓘(ℝ,ℂ) J ∞ d := push_smooth.comp hg
  have hPush : ∀ z, d z ∈ positiveDepth := fun z => push_positive (g z)
  have hdInter : ∀ z ∈ S, J.IsInteriorPoint (d z) := fun z _ =>
    positiveDepth_interior (hPush z)
  have hdProtected : InjOn d (S \ U) := by
    intro z hz w hw he
    apply hprotected
      ⟨le_of_not_gt (fun h => hz.2 (mem_ball_zero_iff.mpr h)),mem_closedBall_zero_iff.mp hz.1⟩
      ⟨le_of_not_gt (fun h => hw.2 (mem_ball_zero_iff.mpr h)),mem_closedBall_zero_iff.mp hw.1⟩
    simpa only [d,comp_apply,pull_push] using congrArg pull he
  have hdRank : ∀ z ∈ S, Injective (mfderiv 𝓘(ℝ,ℂ) J d z) := by
    intro z hz
    have hchain := mfderiv_comp z ((pull_smoothAt (hPush z)).mdifferentiableAt (by simp))
      (hd.contMDiffAt.mdifferentiableAt (by simp))
    have hid : pull ∘ d = g := funext fun x => pull_push (g x)
    rw [hid] at hchain
    intro v w he
    apply himm z hz
    rw [hchain]
    exact congrArg (mfderiv J 𝓘(ℝ,E4) pull (d z)) he
  let O := positiveDepth ∩ pull ⁻¹' (D.V \ D.A)
  have hO : IsOpen O := by
    have hc : ContinuousOn pull positiveDepth := fun p hp =>
      (pull_smoothAt hp).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage positiveDepth_open (D.open_V.sdiff D.closed)
  have hdTrack : MapsTo d S O := by
    intro z hz
    refine ⟨hPush z,?_⟩
    change pull (push (g z)) ∈ D.V \ D.A
    rw [pull_push]
    exact htrack (mem_image_of_mem g hz)
  obtain ⟨β,hβ,hβRank,_,_,_,hβPairs,_,_,C,hC,hCU,hβGerm,H,hEnd,_,hAlong⟩ :=
    controlledSelfTransversality_raw Half d hd S U hS isOpen_ball hdRank hdInter hdProtected
      Unit (fun _ => S) (fun _ => O) (fun _ => hS) (fun _ => hO) (fun _ => hdTrack)
  have hβTrack : MapsTo β S O := by
    intro z hz
    have h := hAlong 1 () hz
    change H (1,z) ∈ O at h
    rwa [(hEnd z).2] at h
  have hβPos (z : ℂ) : β z ∈ positiveDepth := by
    by_cases hz : z ∈ S
    · exact (hβTrack hz).1
    · have hzc : z ∉ C := fun h => hz (hUS (hCU h))
      rw [(hβGerm z hzc).eq_of_nhds]
      exact hPush z
  let G : ℂ → E4 := pull ∘ β
  have hG : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G :=
    fun z => (pull_smoothAt (hβPos z)).comp z hβ.contMDiffAt
  have hGerm (z : ℂ) (hz : z ∉ C) : G =ᶠ[𝓝 z] g := by
    filter_upwards [hβGerm z hz] with x hx
    change pull (β x) = g x
    rw [hx]
    exact pull_push (g x)
  have hInverse : push ∘ G = β := funext fun z => push_pull (hβPos z)
  have hGRank : ∀ z ∈ S, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z) := by
    intro z hz
    have hchain := mfderiv_comp z (push_smooth.contMDiffAt.mdifferentiableAt (by simp))
      (hG.contMDiffAt.mdifferentiableAt (by simp))
    rw [hInverse] at hchain
    intro v w he
    apply hβRank z hz
    rw [hchain]
    exact congrArg (mfderiv 𝓘(ℝ,E4) J push (G z)) he
  have hPairs :
      {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧ zw.1 ≠ zw.2 ∧ G zw.1 = G zw.2}
        = selfPairs β S := by
    ext p
    simp only [selfPairs,S,mem_ofPred_eq,mem_closedBall_zero_iff]
    constructor
    · rintro ⟨hx,hy,hne,he⟩
      refine ⟨hx,hy,hne,?_⟩
      exact (congrFun hInverse p.1).symm.trans ((congrArg push he).trans (congrFun hInverse p.2))
    · rintro ⟨hx,hy,hne,he⟩
      exact ⟨hx,hy,hne,congrArg pull he⟩
  let N : EuclideanNormalDisk D :=
    { F := G
      smooth := hG
      boundary := by
        intro z
        have hz1 : ‖z.val‖ = 1 := by
          simpa only [mem_sphere,dist_zero_right] using z.property
        have hzC : z.val ∉ C := by
          intro hz
          have hlt := mem_ball_zero_iff.mp (hCU hz)
          rw [hz1] at hlt
          exact (not_lt_of_ge hr1.le) hlt
        exact (hGerm z.val hzC).eq_of_nhds.trans (hboundary z)
      image_in := by
        rintro _ ⟨z,hz,rfl⟩
        exact (hβTrack hz).2
      immersion := hGRank
      doubles := hPairs.symm ▸ hβPairs }
  exact ⟨N,C,hC,hCU,hGerm⟩

/-- The frozen Euclidean filling input follows when the immersed, avoiding disk
and protected annulus are supplied for every original disk input. -/
theorem euclidean_normal_filling_of_protected_annuli
    (prepare : ∀ D : DiskInput E4, ∃ (g : ℂ → E4) (r : ℝ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧
      g '' closedBall 0 1 ⊆ D.V \ D.A ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) ∧
      0 < r ∧ r < 1 ∧ InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}) :
    EuclideanNormalFillingInput := by
  intro D
  obtain ⟨g,r,hg,hboundary,htrack,himm,hr,hr1,hannulus⟩ := prepare D
  obtain ⟨N,_,_,_,_⟩ := euclidean_normal_disk_of_protected_annulus D g hg hboundary htrack
    himm hr hr1 hannulus
  exact ⟨N⟩

end Poincare4D.B2S
