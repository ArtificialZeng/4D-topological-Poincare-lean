import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Two disjoint closed obstacles cannot meet different points of the same
sufficiently thinned Whitney normal fibre. Only the first obstacle must
avoid the fixed outer collar. This supplies the guard-versus-contraction
sphere fibrewise separation required by a localized meridian trim. -/
theorem cdx24P2_exists_thinning_separating_fibre_contacts
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {G S : Set M} (hG : IsClosed G) (hS : IsClosed S)
    (hGS : Disjoint G S)
    (hCol : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) G) :
    ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
      ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
      ∀ p q : StandardHandle, p.1 = q.1 →
        (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ G →
        (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 q)) ∉ S := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let W := (Qv.Q.S.whitney k)
  have hHalf : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → W.framing p ∉ G := by
    intro p hp
    have hnorm1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    let u_col : ClosedD2 := ⟨(1 / 2 : ℝ) • (p.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith⟩
    have hu_norm : ‖(u_col : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
      change ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    let q : outerCollarAnnulus := ⟨(u_col, p.2), by
      change (1 / 4 : ℝ) ≤ ‖(u_col : Euc 2)‖; rw [hu_norm]; linarith⟩
    have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(u_col : Euc 2)‖ ≤ 1 / 2; rw [hu_norm]; linarith
    have hprep : preparedInnerHandle q hq_le = p := by
      apply Prod.ext
      · apply Subtype.ext
        change (2 : ℝ) • ((1 / 2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
        rw [smul_smul]; norm_num
      · rfl
    have hcol_mem : (Qv.Q.S.whitney k).framing p ∈ Set.range (Qv.Q.S.outerCollar k).collarMap :=
      ⟨q, by rw [Qv.Q.inner_match k q hq_le, hprep]⟩
    exact Set.disjoint_left.mp hCol hcol_mem
  let E : Set StandardHandle := W.framing ⁻¹' G
  have hE : IsCompact E := (hG.preimage W.framing.continuous).isCompact
  have hBand : ∃ amin : ℝ, amin < 1/2 ∧ ∀ p ∈ E, ‖(p.1 : Euc 2)‖ < amin := by
    by_cases hn : E.Nonempty
    · obtain ⟨p,hp,hmax⟩ := hE.exists_isMaxOn hn
        (continuous_subtype_val.comp continuous_fst).norm.continuousOn
      have hp' : ‖(p.1 : Euc 2)‖ < 1/2 := lt_of_not_ge fun h => hHalf p h hp
      refine ⟨(‖(p.1 : Euc 2)‖ + 1/2)/2,by linarith,fun q hq => ?_⟩
      have hle : ‖(q.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2)‖ := hmax hq
      linarith
    · exact ⟨1/4,by norm_num,fun q hq => (hn ⟨q,hq⟩).elim⟩
  obtain ⟨amin,hamin,hband⟩ := hBand
  let T : Set (StandardHandle × StandardHandle) :=
    {p | p.1.1 = p.2.1} ∩
      ((W.framing ∘ Prod.fst) ⁻¹' G ∩ (W.framing ∘ Prod.snd) ⁻¹' S)
  have hT : IsCompact T :=
    ((isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).inter
      ((hG.preimage (W.framing.continuous.comp continuous_fst)).inter
       (hS.preimage (W.framing.continuous.comp continuous_snd)))).isCompact
  let m : StandardHandle × StandardHandle → ℝ := fun p =>
    max ‖(p.1.2 : Euc 2)‖ ‖(p.2.2 : Euc 2)‖
  have hm : Continuous m :=
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).norm).max
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).norm)
  have hm0 : ∀ p ∈ T, 0 < m p := by
    intro p hp
    by_contra! h
    have h1 : (p.1.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h) (norm_nonneg _))
    have h2 : (p.2.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h) (norm_nonneg _))
    have hEq : p.1 = p.2 := Prod.ext hp.1 (Subtype.ext (h1.trans h2.symm))
    have hS' : W.framing p.1 ∈ S := by
      rw [hEq]
      exact hp.2.2
    exact Set.disjoint_left.mp hGS hp.2.1 hS' 
  have hRad : ∃ ρcap : ℝ, 0 < ρcap ∧ ∀ p ∈ T, ρcap < m p := by
    by_cases hn : T.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hT.exists_isMinOn hn hm.continuousOn
      refine ⟨m p/2,half_pos (hm0 p hp),fun q hq => ?_⟩
      have hle : m p ≤ m q := hmin hq
      linarith [hm0 p hp]
    · exact ⟨1,one_pos,fun q hq => (hn ⟨q,hq⟩).elim⟩
  obtain ⟨ρcap,hρcap,hRad⟩ := hRad
  refine ⟨amin,ρcap,hamin,hρcap,?_⟩
  intro a ρ ha ha1 hρ hρle hρ1 p q heq hp hq
  let scale (w : StandardHandle) := thinNormalScale ρ (2 * a) (2 * ‖(w.1 : Euc 2)‖)
  have hs0 (w : StandardHandle) : 0 ≤ scale w := hρ.le.trans (thinNormalScale_bounds hρ1 _).1
  have hs1 (w : StandardHandle) : scale w ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let thin (w : StandardHandle) : StandardHandle := (w.1,⟨scale w • (w.2 : Euc 2),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (hs0 w)]
    nlinarith [mem_closedBall_zero_iff.mp w.2.2,hs1 w,hs0 w]⟩)
  have hthin (w : StandardHandle) :
      W.extMap (preparedThinMap ρ a (handleToEuc4 w)) = W.framing (thin w) := by
    have he : preparedThinMap ρ a (handleToEuc4 w) = handleToEuc4 (thin w) := by
      unfold thin handleToEuc4 scale
      exact preparedThinMap_product_eq_v3 ρ a w.1.1 w.2.1
    rw [he,W.extMap_eq]
  change W.extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ G at hp
  change W.extMap (preparedThinMap ρ a (handleToEuc4 q)) ∈ S at hq
  rw [hthin] at hp hq
  have hpa : ‖(p.1 : Euc 2)‖ < a := (hband (thin p) hp).trans_le ha
  have hqa : ‖(q.1 : Euc 2)‖ < a := by rwa [← heq]
  have hTmem : (thin p,thin q) ∈ T := ⟨heq,hp,hq⟩
  have hnorm (w : StandardHandle) (hw : ‖(w.1 : Euc 2)‖ < a) :
      ‖((thin w).2 : Euc 2)‖ ≤ ρ := by
    have hsc : scale w = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
    change ‖scale w • (w.2 : Euc 2)‖ ≤ ρ
    rw [hsc,norm_smul,Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp w.2.2)
  have hle : m (thin p,thin q) ≤ ρ := max_le (hnorm p hpa) (hnorm q hqa)
  exact (not_lt_of_ge (hle.trans hρle)) (hRad _ hTmem)

end
#print axioms cdx24P2_exists_thinning_separating_fibre_contacts
end Poincare4DModern.Core
