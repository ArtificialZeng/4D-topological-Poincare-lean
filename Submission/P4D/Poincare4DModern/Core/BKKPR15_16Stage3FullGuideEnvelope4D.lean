import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Complete guide-strip control for a Whitney envelope. The guide
rectangle need not shrink when the Whitney collar is thinned: only the
Whitney envelope shrinks. Every possible guide hit in that envelope
has its exact model preimage. -/

noncomputable section
open Metric Set Filter Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff
namespace Poincare4DModern.Core

/-- On a fixed compact source patch of either guiding sheet, exact
model-preimage capture is valid in a sufficiently thin Whitney envelope,
even when the chosen collar of the Whitney framing is arbitrarily
thinner than the guide patch. Away from its boundary the compact Whitney
core misses this patch; near the boundary the original collar is
injective and the twist fixes the model guiding sheet. -/
theorem stage3_exists_full_guide_envelope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {m : ℤ} {ρ r_W r_top : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1/4)
    (hrW : 0 < r_W) (hrt : 0 < r_top)
    {Φ Ψ : Euc4 → M}
    (hΦ : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hΨ : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Ψ (Metric.thickening r_W parabLens4D))
    (heq : ∀ z ∈ Metric.thickening r_top parabLensBdry4D, Ψ z = Φ (topTwistDiffeo m z))
    {A : Set (Euc 2)} (hA : IsCompact A)
    {f : Euc 2 → Euc4} (hf : Continuous f)
    (hdom : Set.MapsTo f A (Metric.thickening ρ parabLensBdry4D))
    (hfix : ∀ q ∈ A, topTwistDiffeo (-m) (f q) = f q)
    (hdisj : ∀ p ∈ parabLensInt2D, ∀ q ∈ A,
      Ψ (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ≠ Φ (f q)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r_W/2 ∧
      ∀ z ∈ Metric.thickening d parabLens4D, ∀ q ∈ A,
        Ψ z = Φ (f q) → z = f q := by
  obtain ⟨ρ_inv,hρi,hρile,hmap,hleft,_⟩ := topTwistDiffeo_inv_on_thickening m hρ hρ1
  let c := min r_top ρ_inv
  have hc : 0 < c := lt_min hrt hρi
  let T := (Φ ∘ f) '' A
  have hT : IsCompact T := hA.image_of_continuousOn
    (hΦ.continuousOn.comp hf.continuousOn hdom)
  let U := (Metric.thickening r_W parabLens4D ∩ Ψ ⁻¹' Tᶜ) ∪ Metric.thickening c parabLensBdry4D
  have hU : IsOpen U :=
    (hΨ.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hT.isClosed.isOpen_compl).union
      Metric.isOpen_thickening
  have hLU : parabLens4D ⊆ U := by
    intro z hz
    by_cases hb : z ∈ parabLensBdry4D
    · exact Or.inr (Metric.self_subset_thickening hc _ hb)
    · refine Or.inl ⟨Metric.self_subset_thickening hrW _ hz,?_⟩
      have hstrict : (WithLp.toLp 2 ![z 1,z 2] : Euc 2) ∈ parabLensInt2D := by
        have h1 : |z 1| < 1 := by
          rcases eq_or_lt_of_le hz.2.2.1 with he|hl
          · have hsq : z 1^2=1 := by rw [← sq_abs,he]; norm_num
            exact False.elim (hb ⟨hz.1,hz.2.1,hz.2.2.1,Or.inl (by linarith [hz.2.2.2.1,hz.2.2.2.2])⟩)
          · exact hl
        have hlo : z 1^2-1 < z 2 := lt_of_le_of_ne hz.2.2.2.1 (fun h =>
          hb ⟨hz.1,hz.2.1,hz.2.2.1,Or.inl h.symm⟩)
        have hhi : z 2 < 1-z 1^2 := lt_of_le_of_ne hz.2.2.2.2 (fun h =>
          hb ⟨hz.1,hz.2.1,hz.2.2.1,Or.inr h⟩)
        exact ⟨h1,hlo,hhi⟩
      intro ht
      obtain ⟨q,hq,hqz⟩ := ht
      have hze : (WithLp.toLp 2 ![(0:ℝ),z 1,z 2,0] : Euc4) = z := by
        ext j; fin_cases j <;> simp [hz.1,hz.2.1]
      exact hdisj _ hstrict q hq (by change Ψ (WithLp.toLp 2 ![(0:ℝ),z 1,z 2,0]) = _; rw [hze]; exact hqz.symm)
  obtain ⟨d,hd,hds⟩ := isCompact_parabLens4D.exists_thickening_subset_open hU hLU
  refine ⟨min d (r_W/2),lt_min hd (half_pos hrW),min_le_right _ _,?_⟩
  intro z hz q hq hEq
  have hzU := hds (Metric.thickening_mono (min_le_left d (r_W/2)) _ hz)
  have hzC : z ∈ Metric.thickening c parabLensBdry4D := by
    rcases hzU with hl|hr
    · exact False.elim (hl.2 ⟨q,hq,hEq.symm⟩)
    · exact hr
  have hzt : z ∈ Metric.thickening r_top parabLensBdry4D :=
    Metric.thickening_mono (min_le_left _ _) _ hzC
  have hzi : z ∈ Metric.thickening ρ_inv parabLensBdry4D :=
    Metric.thickening_mono (min_le_right _ _) _ hzC
  have htw : topTwistDiffeo m z = f q :=
    hΦinj (hmap ⟨z,hzi,rfl⟩) (hdom hq) ((heq z hzt).symm.trans hEq)
  rw [← hleft z hzi,htw,hfix q hq]

/-- A moved model sphere core can meet the original model sphere only
at the same parameter point: the Whitney move does not change either
horizontal source coordinate of the sphere. In particular no hit
against the stationary complement of the chosen moving rectangle can
occur inside the moving rectangle. -/
theorem stage3_movedCore_eq_original_G_parameter {δ : ℝ} {ε : ℝ → ℝ}
    {p q : Euc 2} (h : whitneyMovedCoreVar δ ε p = parabSheetG q) : p = q := by
  ext j; fin_cases j
  · exact congrArg (fun z : Euc4 => z 0) h
  · exact congrArg (fun z : Euc4 => z 1) h

#print axioms stage3_exists_full_guide_envelope
#print axioms stage3_movedCore_eq_original_G_parameter
end Poincare4DModern.Core
