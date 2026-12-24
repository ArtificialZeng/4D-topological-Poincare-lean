import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_59_NarrowBaseTurnSeparator4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact compact margin for the entire horizontal framing face.
A leftward extension in the adjusted chart remains in the original
certified strip. The two turn pieces are separated by either normal
radius or the signed adjusted horizontal coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B_leftStrip_margin
    (Ψ Ψ_adj : SmoothEucDiffeo 2) (y : ℝ) {d δ : ℝ} (hd : 0 < d)
    (hFace : ∀ a : ℝ, |a-y| ≤ δ →
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),a]) ∈ Ψ.toEquiv ''
        {v : Euc 2 | |v 0| ≤ 1/4+d/2 ∧ |v 1-y| ≤ d/2}) :
    ∃ d_exit : ℝ, 0 < d_exit ∧
      ∀ p : Euc 2, -(1/4:ℝ)-d_exit ≤ p 0 → p 0 ≤ -(1/4:ℝ) →
        |p 1-y| ≤ δ → Ψ_adj.toEquiv p ∈ Ψ.toEquiv ''
          {v : Euc 2 | |v 0| ≤ 1/4+d ∧ |v 1-y| ≤ d} := by
  let V : Set (Euc 2) := {v | |v 0| < 1/4+d ∧ |v 1-y| < d}
  let f := Ψ.toEquiv.symm ∘ Ψ_adj.toEquiv
  have hf : Continuous f := Ψ.contDiff_invFun.continuous.comp Ψ_adj.contDiff_toFun.continuous
  have hV : IsOpen V := (isOpen_lt (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)
      |>.abs) continuous_const).inter
    (isOpen_lt (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const).abs continuous_const)
  let L := (fun a : ℝ => (WithLp.toLp 2 ![-(1/4:ℝ),a] : Euc 2)) '' Icc (y-δ) (y+δ)
  have hline : Continuous (fun a : ℝ => (WithLp.toLp 2 ![-(1/4:ℝ),a] : Euc 2)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have hL : IsCompact L := isCompact_Icc.image hline
  have hSub : L ⊆ f ⁻¹' V := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨v,⟨hv₀,hv₁⟩,heq⟩ := hFace a (abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩)
    change f _ ∈ V
    have he : f (WithLp.toLp 2 ![-(1/4:ℝ),a]) = v := by
      dsimp [f]
      rw [← heq, Ψ.toEquiv.symm_apply_apply]
    rw [he]
    exact ⟨by linarith,by linarith⟩
  obtain ⟨r,hr,hrSub⟩ := hL.exists_thickening_subset_open (hV.preimage hf) hSub
  refine ⟨r/2,half_pos hr,fun p hp hp' hpy => ?_⟩
  let p₀ : Euc 2 := WithLp.toLp 2 ![-(1/4:ℝ),p 1]
  have hp₀ : p₀ ∈ L := ⟨p 1,⟨by linarith [(abs_le.mp hpy).1],by linarith [(abs_le.mp hpy).2]⟩,rfl⟩
  have hdist : dist p p₀ < r := by
    rw [dist_eq_norm]
    have hs := EuclideanSpace.norm_sq_eq (p-p₀)
    rw [Fin.sum_univ_two] at hs
    have he : ‖p-p₀‖^2 = (p 0+1/4)^2 := by
      simpa [p₀, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hs
    have hle : |p 0+1/4| ≤ r/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hnorm : ‖p-p₀‖ = |p 0+1/4| := by
      nlinarith [norm_nonneg (p-p₀),abs_nonneg (p 0+1/4),sq_abs (p 0+1/4)]
    rw [hnorm]
    linarith
  have hfp : f p ∈ V := hrSub (Metric.mem_thickening_iff.mpr ⟨p₀,hp₀,hdist⟩)
  refine ⟨f p,⟨hfp.1.le,hfp.2.le⟩,?_⟩
  exact Ψ.toEquiv.apply_symm_apply _

theorem cdx25B_turn_exit_separated
    {M : Type} (A : Euc4 → M) {U : Set Euc4} (hA : InjOn A U)
    (Ψ_adj : SmoothEucDiffeo 2) (R δ : ℝ)
    {Φ Ξ : Euc4 → Euc4}
    (hΦ : Φ '' cdx25B_annulus ⊆ U) (hΞ : Ξ '' cdx25B_annulus ⊆ U)
    (hNear : ∀ p ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod p).1‖ ≤ 9/8 →
      R+2*δ < ‖(euc4ToEuc2Prod (Φ p)).2‖)
    (hFar : ∀ p ∈ cdx25B_annulus, 9/8 ≤ ‖(euc4ToEuc2Prod p).1‖ →
      ‖(euc4ToEuc2Prod p).1‖ < 3/2 →
        -(1/4:ℝ) < (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ p)).1) 0)
    (hExit₁ : ∀ p ∈ cdx25B_annulus,
      ‖(euc4ToEuc2Prod (Ξ p)).2‖ ≤ R+δ)
    (hExit₂ : ∀ p ∈ cdx25B_annulus,
      (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 0 ≤ -(1/4:ℝ))
    (hδ : 0 < δ) :
    Disjoint ((A ∘ Φ) '' cdx25B_openAnnulus) ((A ∘ Ξ) '' cdx25B_annulus) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
  have hp' : p ∈ cdx25B_annulus := ⟨hp.1,hp.2.1.le,hp.2.2⟩
  have hEq : Φ p = Ξ q := hA (hΦ ⟨p,hp',rfl⟩) (hΞ ⟨q,hq,rfl⟩) heq.symm
  rcases le_total ‖(euc4ToEuc2Prod p).1‖ (9/8:ℝ) with h|h
  · have hn := hNear p hp' h
    rw [hEq] at hn
    linarith [hExit₁ q hq]
  · have hn := hFar p hp' h hp.2.1
    rw [hEq] at hn
    exact (not_lt_of_ge (hExit₂ q hq)) hn

#print axioms cdx25B_leftStrip_margin
#print axioms cdx25B_turn_exit_separated
end Poincare4DModern.Core
