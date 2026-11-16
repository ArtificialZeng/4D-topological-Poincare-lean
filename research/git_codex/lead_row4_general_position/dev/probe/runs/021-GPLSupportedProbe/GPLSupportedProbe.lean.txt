import GPLAvoidance
import CompactAvoidanceMain
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContDiff NNReal
namespace Poincare4D.GPL
open ActualSupportedTranslation ActualCompactSupportedAvoidance

/-- Parametric inverse smoothness by the native implicit function theorem.
Adapted from the read-only Perturbation source; no DifferentialGeometry import. -/
theorem inverse_family_smooth (h : ℝ → E ≃ₜ E) (g : ℝ × E → E)
    (hg : ContDiff ℝ ∞ g) {C : ℝ≥0}
    (hlip : ∀ t, LipschitzWith C (fun x => g (t, x))) (hC : C < 1)
    (hformula : ∀ t x, h t x = x + g (t, x)) :
    ContDiff ℝ ∞ (fun z : ℝ × E => (h z.1).symm z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let x : E := (h z.1).symm z.2
  let F : (ℝ × E) × E → E := fun w => w.2 + g (w.1.1, w.2) - w.1.2
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_snd.add (hg.comp (contDiff_fst.fst.prodMk contDiff_snd))).sub
      contDiff_fst.snd
  have hFx : F (z, x) = 0 := by
    change x + g (z.1, x) - z.2 = 0
    rw [← hformula, Homeomorph.apply_symm_apply, sub_self]
  have hslice : DifferentiableAt ℝ (fun y => g (z.1, y)) x :=
    (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hpartial : fderiv ℝ F (z, x) ∘L ContinuousLinearMap.inr ℝ (ℝ × E) E =
      1 + fderiv ℝ (fun y => g (z.1, y)) x := by
    have hrestrict := ((hF.differentiable (by simp)) (z, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z x)
    exact hrestrict.unique (((hasFDerivAt_id x).add hslice.hasFDerivAt).sub_const z.2)
  have hi : (fderiv ℝ F (z, x) ∘L ContinuousLinearMap.inr ℝ (ℝ × E) E).IsInvertible := by
    rw [hpartial]
    have hb : ‖-fderiv ℝ (fun y => g (z.1, y)) x‖ < 1 := by
      rw [norm_neg]
      exact (norm_fderiv_le_of_lipschitz ℝ (hlip z.1)).trans_lt (by exact_mod_cast hC)
    have hu : IsUnit (1 + fderiv ℝ (fun y => g (z.1, y)) x) := by
      simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hb
    exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, hu.unit_spec⟩
  let ψ : ℝ × E → E := hF.contDiffAt.implicitFunction (by simp) hi
  have hψ : ContDiffAt ℝ ∞ ψ z := hF.contDiffAt.contDiffAt_implicitFunction (by simp) hi
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hF.contDiffAt.eventually_apply_implicitFunction (by simp) hi] with w hw
  apply (h w.1).injective
  rw [Homeomorph.apply_symm_apply, hformula]
  exact (sub_eq_zero.mp (hw.trans hFx)).symm

/-- Explicit size bound: L is any proved global Lipschitz constant for ψ.
The threshold 1/(L+1) implies L*‖v‖<1, uniformly at every real time. -/
theorem native_supported_isotopy {ρ : E → ℝ} {K W : Set E}
    (hρ : Cutoff ρ K W) (L : ℝ≥0) (hL : LipschitzWith L ρ)
    (v : E) (hv : ‖v‖ < 1 / ((L : ℝ) + 1)) :
    ∃ H : ℝ → E ≃ₜ E,
      (∀ t x, H t x = x + ρ x • (Real.smoothTransition t • v)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (H p.1).symm p.2) ∧
      (∀ t ≤ 0, H t = Homeomorph.refl E) ∧
      (∀ t, 1 ≤ t → H t = H 1) ∧
      (∀ t x, x ∉ W → H t x = x ∧ (H t).symm x = x) ∧
      (∀ t x, dist (H t x) x ≤ ‖v‖ ∧ dist ((H t).symm x) x ≤ ‖v‖) := by
  have hprod : (L : ℝ) * ‖v‖ < 1 := by
    have hh := (lt_div_iff₀ (show 0 < (L : ℝ) + 1 by positivity)).mp hv
    nlinarith [norm_nonneg v]
  have hn (t : ℝ) : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  have hc (t : ℝ) : L * ‖Real.smoothTransition t • v‖₊ < 1 := by
    have hh := (mul_le_mul_of_nonneg_left (hn t) L.coe_nonneg).trans_lt hprod
    exact_mod_cast hh
  let H : ℝ → E ≃ₜ E := fun t =>
    (push_approximates hL (Real.smoothTransition t • v)).toHomeomorph
      (push ρ (Real.smoothTransition t • v)) (Or.inr (by simpa using hc t))
  have hf (t : ℝ) (x : E) : H t x = x + ρ x • (Real.smoothTransition t • v) := rfl
  have hg : ContDiff ℝ ∞ (fun z : ℝ × E => ρ z.2 • (Real.smoothTransition z.1 • v)) :=
    (hρ.1.comp contDiff_snd).smul
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)
  have hlip (t : ℝ) : LipschitzWith (L * ‖v‖₊)
      (fun x => ρ x • (Real.smoothTransition t • v)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_smul, norm_smul]
    calc
      ‖ρ x - ρ y‖ * ‖Real.smoothTransition t • v‖ ≤
          ((L : ℝ) * dist x y) * ‖v‖ :=
        mul_le_mul (by simpa only [dist_eq_norm] using hL.dist_le_mul x y) (hn t)
          (norm_nonneg _) (by positivity)
      _ = (↑(L * ‖v‖₊) : ℝ) * dist x y := by simp only [NNReal.coe_mul, coe_nnnorm]; ring
  have hdist (t : ℝ) (x : E) : dist (H t x) x ≤ ‖v‖ := by
    rw [hf, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (hρ.2.2.1 x).1]
    exact (mul_le_mul_of_nonneg_right (hρ.2.2.1 x).2 (norm_nonneg _)).trans
      (by simpa using hn t)
  refine ⟨H, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hf] using contDiff_snd.add hg
  · exact inverse_family_smooth H _ hg hlip (by exact_mod_cast hprod) hf
  · intro t ht; apply Homeomorph.ext; intro x
    simp only [hf, Real.smoothTransition.zero_of_nonpos ht, zero_smul, smul_zero,
      add_zero, Homeomorph.refl_apply, id_eq]
  · intro t ht; apply Homeomorph.ext; intro x
    simp only [hf, Real.smoothTransition.one_of_one_le ht,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 from le_rfl)]
  · intro t x hx
    have hzero : ρ x = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (hρ.2.2.2.2 hh))
    have hfix : H t x = x := by rw [hf, hzero, zero_smul, add_zero]
    exact ⟨hfix, (H t).injective (by simp [hfix])⟩
  · intro t x
    refine ⟨hdist t x, ?_⟩
    simpa only [Homeomorph.apply_symm_apply, dist_comm] using hdist t ((H t).symm x)

/-- The literal bump support controls both directions and the closure of the
moved set; this is stronger than fixation merely outside a chosen chart. -/
theorem fixed_off_bump {ρ : E → ℝ} {v : E} {H : ℝ → E ≃ₜ E}
    (hf : ∀ t x, H t x = x + ρ x • (Real.smoothTransition t • v)) :
    (∀ t x, x ∉ tsupport ρ → H t x = x ∧ (H t).symm x = x) ∧
    (∀ t, closure {x | H t x ≠ x} ⊆ tsupport ρ) := by
  have hfix : ∀ t x, x ∉ tsupport ρ → H t x = x ∧ (H t).symm x = x := by
    intro t x hx
    have hzero : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have heq : H t x = x := by rw [hf, hzero, zero_smul, add_zero]
    exact ⟨heq, (H t).injective (by simp [heq])⟩
  refine ⟨hfix, fun t => closure_minimal ?_ (isClosed_tsupport ρ)⟩
  intro x hx
  by_contra hn
  exact hx (hfix t x hn).1

/-- The terminal map is exactly translation near any point at which the bump
is locally one, including boundary points of the specified compact piece. -/
theorem terminal_translation_of_near_one {ρ : E → ℝ} {v : E}
    {H : ℝ → E ≃ₜ E}
    (hf : ∀ t x, H t x = x + ρ x • (Real.smoothTransition t • v))
    {x : E} (hnear : ρ =ᶠ[nhds x] (fun _ => 1)) :
    (fun y => H 1 y) =ᶠ[nhds x] (fun y => y + v) := by
  filter_upwards [hnear] with y hy
  rw [hf, hy, one_smul, Real.smoothTransition.one_of_one_le le_rfl, one_smul]

/-- At interior points of the translation core, the terminal map agrees with
translation on a neighbourhood, so derivatives also agree there. -/
theorem terminal_translation_near {ρ : E → ℝ} {K W : Set E} {v : E}
    {H : ℝ → E ≃ₜ E} (hρ : Cutoff ρ K W)
    (hf : ∀ t x, H t x = x + ρ x • (Real.smoothTransition t • v))
    {x : E} (hx : x ∈ interior K) :
    (fun y => H 1 y) =ᶠ[nhds x] (fun y => y + v) := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  rw [hf, hρ.2.2.2.1 (interior_subset hy), one_smul,
    Real.smoothTransition.one_of_one_le le_rfl, one_smul]

/-- Leave a positive collar around the specified compact piece: the cutoff
is identically one on a neighbourhood of every point of closedBall c r. -/
theorem exists_neighbourhood_cutoff (c : E) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ∃ (ρ : E → ℝ) (L : ℝ≥0),
      Cutoff ρ (closedBall c r) (ball c R) ∧ LipschitzWith L ρ ∧
      ∀ x ∈ closedBall c r, ρ =ᶠ[nhds x] (fun _ => 1) := by
  obtain ⟨ρ, hρ⟩ := exists_normed_ball_cutoff c ((r + R) / 2) R (by linarith) (by linarith)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hρ.2.1 hρ.1 (by simp)
  refine ⟨ρ, L, ⟨hρ.1, hρ.2.1, hρ.2.2.1, ?_, hρ.2.2.2.2⟩, hL, ?_⟩
  · intro x hx
    exact hρ.2.2.2.1 (closedBall_subset_closedBall (by linarith) hx)
  · intro x hx
    have hball : x ∈ ball c ((r + R) / 2) := by
      exact lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
    filter_upwards [isOpen_ball.mem_nhds hball] with y hy
    exact hρ.2.2.2.1 (ball_subset_closedBall hy)

/-- The original frozen target, with shell separation and cutoff generated
from its original finite compact pieces. No successful move is an input. -/
theorem supportedAvoidanceTarget_holds : supportedAvoidanceTarget := by
  intro ι κ _ _ a I b J c r R ε F hr hR hε hF hI hJ ha hb hloc
  have hA : IsCompact (⋃ i, a i '' I i) :=
    isCompact_iUnion fun i => (hI i).image_of_continuousOn (ha i).continuousOn
  have hB : IsCompact (⋃ j, b j '' J j) :=
    isCompact_iUnion fun j => (hJ j).image_of_continuousOn (hb j).continuousOn
  obtain ⟨δ, hδ, hsep⟩ := compactShellTarget_holds E _ _ _ hA hB.isClosed isOpen_ball hloc
  obtain ⟨ρ, hρ⟩ := exists_normed_ball_cutoff c r R hr hR
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hρ.2.1 hρ.1 (by simp)
  have hη : 0 < 1 / ((L : ℝ) + 1) := by positivity
  obtain ⟨v, hv, havoid⟩ := (ActualArcAnnulusBadDifferenceProof.family
    ActualArcAnnulusBadDifferenceProof.finrank_complex_sq a I b J ha hb).2
    (min (1 / ((L : ℝ) + 1)) (min δ ε)) (lt_min hη (lt_min hδ hε))
  have hvη := lt_of_lt_of_le hv (min_le_left _ _)
  have hvδ := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have hvε := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨H, hf, hsm, hsi, h0, h1, hfix, hdist⟩ := native_supported_isotopy hρ L hL v hvη
  have hfixK : ∀ t x, x ∉ closedBall c R → H t x = x ∧ (H t).symm x = x := by
    intro t x hx
    exact hfix t x (fun hxb => hx (ball_subset_closedBall hxb))
  refine ⟨H, ⟨isCompact_closedBall c R, hsm, hsi, h0, h1, hfixK,
    fun t x => ⟨(hdist t x).1.trans_lt hvε, (hdist t x).2.trans_lt hvε⟩⟩, ?_, ?_⟩
  · refine ⟨(closedBall c R)ᶜ, isClosed_closedBall.isOpen_compl, ?_, ?_⟩
    · intro x hx hxc; exact Set.disjoint_left.mp hF hx hxc
    · exact hfixK
  · apply disjoint_unions
    intro i j
    apply Set.disjoint_left.mpr
    rintro y ⟨s, hs, rfl⟩ ⟨t, ht, heq⟩
    by_cases hk : a i s ∈ closedBall c r
    · have hh : H 1 (a i s) = a i s + v := by
        rw [hf, hρ.2.2.2.1 hk, one_smul, Real.smoothTransition.one_of_one_le le_rfl, one_smul]
      exact Set.disjoint_left.mp (havoid i j)
        ⟨s, hs, hh.symm⟩ ⟨t, ht, heq⟩
    · have hfar := hsep (a i s) (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hs⟩)
        (fun hh => hk (ball_subset_closedBall hh)) (b j t)
        (mem_iUnion.mpr ⟨j, mem_image_of_mem _ ht⟩)
      rw [heq, dist_comm] at hfar
      exact (not_lt_of_ge hfar) ((hdist 1 (a i s)).1.trans_lt hvδ)

/-- The original frozen based-relative loop target. The base point stays fixed
at every real time; the terminal loop alone must avoid the obstacle. -/
theorem loopAvoidanceTarget_holds : loopAvoidanceTarget := by
  intro κ _ a b J c r R ε F hr hR hε hF hbase hends ha hJ hb hloc
  obtain ⟨H, hH, hnear, hd⟩ := supportedAvoidanceTarget_holds Unit κ
    (fun _ => a) (fun _ => Icc 0 1) b J c r R ε F hr hR hε hF
    (fun _ => isCompact_Icc) hJ (fun _ => ha) hb (by simpa only [iUnion_const] using hloc)
  refine ⟨H, hH, hnear, ?_, ?_, ?_⟩
  · intro t
    exact ⟨(hH.fixed t (a 0) hbase).1, by rw [hends]; exact (hH.fixed t (a 0) hbase).1⟩
  · have hca : Continuous (fun s : ↥(Icc (0 : ℝ) 1) => a s) := ha.continuousOn.domRestrict
    exact hH.forward.continuous.comp (continuous_fst.prodMk (hca.comp continuous_snd))
  · simpa only [iUnion_const] using hd

end Poincare4D.GPL
