import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_29_RelativeGraphTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A smooth graph taking its values in an arbitrary open planar room over
a compact normal disk can be straightened relative to the complement.
Radial contraction of the *normal parameter*, not a straight-line
interpolation of the base graph, preserves arbitrary deleted holes. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

set_option maxHeartbeats 1000000 in
theorem cdx25B_relative_graph_transport
    {Ω : Set (Euc 2)} (hΩ : IsOpen Ω)
    {R S : ℝ} (hR : 0 < R) (hRS : R < S)
    (a : Euc 2 → Euc 2) (ha : ContDiff ℝ ∞ a)
    (hRoom : ∀ v : Euc 2, ‖v‖ ≤ S → a v ∈ Ω) :
    ∃ (H : SmoothEucDiffeo 4) (C : Set (Euc 2)),
      IsCompact C ∧ C ⊆ Ω ∧
      (∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, u ∉ C →
        H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
      (∀ v : Euc 2, ‖v‖ ≤ R →
        H.toEquiv (euc2ProdToEuc4 (a 0,v)) = euc2ProdToEuc4 (a v,v)) := by
  let K := Metric.closedBall (0 : Euc 2) S
  have hK : IsCompact K := isCompact_closedBall _ _
  have hA : IsCompact (a '' K) := hK.image ha.continuous
  have hsub : a '' K ⊆ Ω := by
    rintro _ ⟨v,hv,rfl⟩
    exact hRoom v (mem_closedBall_zero_iff.mp hv)
  obtain ⟨ρ,hρ,hρsub⟩ := hA.exists_thickening_subset_open hΩ hsub
  let C := Metric.cthickening (ρ/2) (a '' K)
  have hC : IsCompact C := hA.cthickening
  have hCsub : C ⊆ Ω := (Metric.cthickening_subset_thickening' hρ (half_lt_self hρ) _).trans hρsub
  let d := ρ/12
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨c,hc,hMk⟩ := cdx25B_small_relative_graph_transport hd hR hRS
  obtain ⟨δ,hδ,hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ha.continuous.continuousOn) c hc
  obtain ⟨N,hN⟩ := exists_nat_gt (S/δ)
  have hS : 0 < S := hR.trans hRS
  have hNpos : (0 : ℝ) < N := (div_pos hS hδ).trans hN
  have hNdist : S/(N:ℝ) < δ := by
    apply (div_lt_iff₀ hNpos).mpr
    have h := (div_lt_iff₀ hδ).mp hN
    nlinarith
  let g (n : ℕ) (v : Euc 2) := a ((n/(N:ℝ)) • v)
  have hgcd (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    ha.comp (contDiff_id.const_smul (n/(N:ℝ)))
  have hscaled (n : ℕ) (hn : n ≤ N) {v : Euc 2} (hv : ‖v‖ ≤ S) :
      (n/(N:ℝ)) • v ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    have h0 : 0 ≤ (n/(N:ℝ)) := div_nonneg (Nat.cast_nonneg n) hNpos.le
    have h1 : (n/(N:ℝ)) ≤ 1 := (div_le_iff₀ hNpos).mpr (by rw [one_mul]; exact_mod_cast hn)
    rw [norm_smul,Real.norm_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg v)).trans (by simpa using hv)
  have hstep (n : ℕ) (hn : n+1 ≤ N) :
      ∀ v : Euc 2, ‖v‖ ≤ S → ‖g (n+1) v-g n v‖ ≤ c := by
    intro v hv
    have hm := hscaled n (by omega) hv
    have hm' := hscaled (n+1) hn hv
    have hdist : dist ((↑(n+1)/(N:ℝ)) • v) ((n/(N:ℝ)) • v) < δ := by
      rw [dist_eq_norm,← sub_smul]
      have he : (↑(n+1)/(N:ℝ))-(n/(N:ℝ)) = 1/(N:ℝ) := by
        push_cast; ring
      rw [he,norm_smul,Real.norm_of_nonneg (div_nonneg zero_le_one hNpos.le)]
      calc (1/(N:ℝ))*‖v‖ ≤ (1/(N:ℝ))*S :=
            mul_le_mul_of_nonneg_left hv (by positivity)
        _ = S/(N:ℝ) := by ring
        _ < δ := hNdist
    have h := hunif _ hm' _ hm hdist
    exact (show ‖g (n+1) v-g n v‖ < c from by simpa only [dist_eq_norm,g] using h).le
  have hiter : ∀ n : ℕ, n ≤ N →
      ∃ H : SmoothEucDiffeo 4,
        (∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z) ∧
        (∀ u v : Euc 2, u ∉ C →
          H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v)) ∧
        (∀ v : Euc 2, ‖v‖ ≤ R →
          H.toEquiv (euc2ProdToEuc4 (a 0,v)) = euc2ProdToEuc4 (g n v,v)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨SmoothEucDiffeo.refl 4,fun _ => rfl,fun _ _ _ => rfl,fun v _ => ?_⟩
      simp [SmoothEucDiffeo.refl,g]
    | succ n ih =>
      intro hn
      obtain ⟨H,hHsnd,hHfix,hHin⟩ := ih (by omega)
      obtain ⟨J,hJsnd,hJfix,hJin⟩ := hMk (g n) (g (n+1)) (hgcd n) (hgcd (n+1))
        (hstep n hn)
      refine ⟨H.trans J,fun z => ?_,fun u v hu => ?_,fun v hv => ?_⟩
      · change euc4SndCLM (J.toEquiv (H.toEquiv z)) = _
        rw [hJsnd,hHsnd]
      · change J.toEquiv (H.toEquiv (euc2ProdToEuc4 (u,v))) = _
        rw [hHfix u v hu]
        apply hJfix
        by_cases hv : ‖v‖ ≥ S
        · exact Or.inl hv
        · right
          by_contra hdist
          apply hu
          apply Metric.thickening_subset_cthickening (ρ/2) (a '' K)
          refine Metric.mem_thickening_iff.mpr ⟨g n v,⟨_,hscaled n (by omega) (le_of_not_ge hv),rfl⟩,?_⟩
          rw [dist_eq_norm]
          dsimp [d] at hdist
          linarith
      · change J.toEquiv (H.toEquiv (euc2ProdToEuc4 (a 0,v))) = _
        rw [hHin v hv,hJin v hv]
  obtain ⟨H,hHsnd,hHfix,hHin⟩ := hiter N le_rfl
  refine ⟨H,C,hC,hCsub,hHsnd,hHfix,fun v hv => ?_⟩
  rw [hHin v hv]
  simp [g,div_self hNpos.ne']

#print axioms cdx25B_relative_graph_transport
end Poincare4DModern.Core
