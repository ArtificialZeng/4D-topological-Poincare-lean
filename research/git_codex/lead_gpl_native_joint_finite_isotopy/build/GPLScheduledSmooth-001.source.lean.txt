import GPLScheduledFrames

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g} {P : Problem D S T}
  {K : OriginalIncidenceCover P} {ε : ℝ}

theorem smoothCharts_identity (M : IntersectionAmbient X) :
    SmoothCharts M (fun _ => Homeomorph.refl M.Space) := by
  intro t i j x hi hj
  change ContDiffAt ℝ ∞ ((M.charts.chart j ∘ (M.charts.chart i).symm) ∘
    (Prod.snd : ℝ × FourSpace → FourSpace)) (t, M.charts.chart i x)
  exact (transition_smooth_at M.charts i j x hi hj).comp (t, M.charts.chart i x) contDiffAt_snd

theorem smoothCharts_retime {H : ℝ → M.Space ≃ₜ M.Space} (hs : SmoothCharts M H)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : SmoothCharts M (fun t => H (φ t)) := by
  intro t i j x hi hj
  have ht : ContDiff ℝ ∞ (fun p : ℝ × FourSpace => (φ p.1, p.2)) :=
    (hφ.comp contDiff_fst).prodMk contDiff_snd
  change ContDiffAt ℝ ∞ ((fun p : ℝ × FourSpace =>
    M.charts.chart j (H p.1 ((M.charts.chart i).symm p.2))) ∘
    (fun p : ℝ × FourSpace => (φ p.1, p.2))) (t, M.charts.chart i x)
  exact (hs (φ t) i j x hi hj).comp (t, M.charts.chart i x)
    ht.contDiffAt

theorem smoothCharts_trans {H₁ H₂ : ℝ → M.Space ≃ₜ M.Space}
    (h₁ : SmoothCharts M H₁) (h₂ : SmoothCharts M H₂)
    (hc : Continuous (fun p : ℝ × M.Space => H₁ p.1 p.2))
    (hr : ∀ t, MapsTo (H₁ t) M.charts.regular M.charts.regular) :
    SmoothCharts M (fun t => (H₁ t).trans (H₂ t)) := by
  intro t i j x hi hj
  let a := M.charts.chart i
  let y := H₁ t x
  let b := M.charts.chart y
  have hy : y ∈ b.source := M.charts.mem_source y (hr t (M.charts.source_subset i hi))
  let G (p : ℝ × FourSpace) := H₁ p.1 (a.symm p.2)
  have hval : G (t, a x) = y := by
    change H₁ t (a.symm (a x)) = H₁ t x
    rw [a.left_inv hi]
  have hcInv : ContinuousAt (fun p : ℝ × FourSpace => a.symm p.2) (t, a x) :=
    (a.symm.continuousAt (a.map_source hi)).comp_of_eq
      (continuous_snd.continuousAt : ContinuousAt (fun p : ℝ × FourSpace => p.2) (t, a x)) rfl
  have hcG : ContinuousAt G (t, a x) :=
    hc.continuousAt.comp (continuous_fst.continuousAt.prodMk hcInv)
  have hmid : ContDiffAt ℝ ∞ (fun p : ℝ × FourSpace => (p.1, b (G p))) (t, a x) :=
    contDiffAt_fst.prodMk (h₁ t i y x hi hy)
  have hout : ContDiffAt ℝ ∞ (fun p : ℝ × FourSpace => M.charts.chart j (H₂ p.1 (b.symm p.2)))
      (t, b (G (t, a x))) := by rw [hval]; exact h₂ t y j y hy hj
  apply (hout.comp (t, a x) hmid).congr_of_eventuallyEq
  filter_upwards [hcG.eventually (b.open_source.mem_nhds (show G (t, a x) ∈ b.source by
    rw [hval]; exact hy))] with p hp
  change M.charts.chart j (H₂ p.1 (G p)) = M.charts.chart j (H₂ p.1 (b.symm (b (G p))))
  rw [b.left_inv hp]

theorem coveredScheduled_smooth (n : ℕ) (l : List (CoveredPlanFrame K ε)) (k : ℕ) :
    SmoothCharts M (scheduledFrames n CoveredPlanFrame.H l k) ∧
    SmoothCharts M (fun t => (scheduledFrames n CoveredPlanFrame.H l k t).symm) := by
  suffices h : ∀ (l : List (CoveredPlanFrame K ε)) k,
      SmoothCharts M (scheduledFrames n CoveredPlanFrame.H l k) ∧
      SmoothCharts M (fun t => (scheduledFrames n CoveredPlanFrame.H l k t).symm) ∧
      (∀ t, MapsTo (scheduledFrames n CoveredPlanFrame.H l k t) M.charts.regular M.charts.regular) ∧
      (∀ t, MapsTo (scheduledFrames n CoveredPlanFrame.H l k t).symm M.charts.regular
        M.charts.regular) by
    exact ⟨(h l k).1, (h l k).2.1⟩
  intro l
  induction l with
  | nil =>
    intro k
    exact ⟨smoothCharts_identity M, smoothCharts_identity M, fun _ _ h => h, fun _ _ h => h⟩
  | cons i l ih =>
    intro k
    let H₁ := fun t => i.H (frameTime n k t)
    let H₂ := scheduledFrames n CoveredPlanFrame.H l (k + 1)
    have hc₁ : Continuous (fun p : ℝ × M.Space => H₁ p.1 p.2) :=
      i.joint.comp (((continuous_frameTime n k).comp continuous_fst).prodMk continuous_snd)
    have hc₂ := scheduledFrames_joint n CoveredPlanFrame.H CoveredPlanFrame.joint
      CoveredPlanFrame.joint_inverse l (k + 1)
    have hsubset : (K.plan i.index).outer ⊆ M.charts.regular :=
      fun _ hx => P.region_regular ((K.plan i.index).outer_region hx).1
    have h₁ : ∀ t, MapsTo (H₁ t) M.charts.regular M.charts.regular := fun t _ hx =>
      (invariant_of_fixed_compl (H₁ t) hsubset (fun y hy => (i.fixed (frameTime n k t) y hy).1) _).mp hx
    have h₁i : ∀ t, MapsTo (H₁ t).symm M.charts.regular M.charts.regular := fun t _ hx =>
      (invariant_of_fixed_compl (H₁ t).symm hsubset
        (fun y hy => (i.fixed (frameTime n k t) y hy).2) _).mp hx
    obtain ⟨h₂s, h₂is, h₂, h₂i⟩ := ih (k + 1)
    exact ⟨smoothCharts_trans (smoothCharts_retime i.smooth (smooth_frameTime n k)) h₂s hc₁ h₁,
      smoothCharts_trans h₂is (smoothCharts_retime i.smooth_inverse (smooth_frameTime n k))
        hc₂.2 h₂i, fun t _ hx => h₂ t (h₁ t hx), fun t _ hx => h₁i t (h₂i t hx)⟩

end Poincare4D.GPL.Global
