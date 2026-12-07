-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05G_RegularTransits.lean (sha256 96f6b096edf4cae6eecdfe443c4d06dedde8ef33c104ac04353b8d378e40a988), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05G_TransitComposition
import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalColoredTraps5D

/-! Exact integral-curve interfaces for the regular strip, scheduled
twist, and the local adapted birth passages. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

omit [SecondCountableTopology M] in
theorem w2_swarm_transit_of_height_path_mem_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    {X : SmoothVectorField 5 M} {K : Set M}
    {a b k : ℝ} (hab : a < b) (γ : ℝ → M)
    (hγ : IsPosCollinearCurve X γ a b)
    (hh : ∀ t ∈ Set.Icc a b, F (γ t) = k+t)
    (hp : ∀ t ∈ Set.Icc a b, 0 < X.lieDeriv F (γ t))
    (hK : ∀ t ∈ Set.Icc a b, γ t ∈ K) :
    W2SwarmTransit5D X K (γ a) (γ b) := by
  obtain ⟨T,α,I,hT,hI,hsub,hα,hx,hy,hmem⟩ :=
    w2_swarm_integral_transit_of_height_path_5d hF X hab γ hγ hh hp
  refine ⟨T,α,I,hT,hI,hsub,hα,hx,hy,?_⟩
  intro t ht
  obtain ⟨s,hs,he⟩ := hmem t ht
  rw [he]
  exact hK s hs

theorem w2_swarm_strip_integral_transit_5d
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hpos : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    (y : {x : M // F x = c}) {a b : ℝ} (ha : l < a) (hb : b < u) (hab : a < b) :
    W2SwarmTransit5D X {x | F x ∈ Set.Icc a b ∧ S.π_M4 x = y} (S.Ψ (y,a)) (S.Ψ (y,b)) := by
  let _ := regularLevelChartedSpace hF hreg
  let γ := fun t => S.Ψ (y,t)
  have hmem : ∀ t ∈ Set.Icc a b, t ∈ Set.Ioo l u :=
    fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hc : ContinuousOn γ (Set.Icc a b) :=
    S.hΨ_sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨Set.mem_univ _,hmem t ht⟩)
  have hh : ∀ t ∈ Set.Icc a b, F (γ t) = t := fun t ht => (S.hΨ_inv y t (hmem t ht)).2
  have hp : ∀ t ∈ Set.Icc a b, 0 < X.lieDeriv F (γ t) := fun t ht =>
    hpos _ (by rw [hh t ht]; exact (hmem t ht).1) (by rw [hh t ht]; exact (hmem t ht).2)
  have hγ : IsPosCollinearCurve X γ a b := by
    refine ⟨hc,?_⟩
    intro t ht
    exact ⟨_,inv_pos.mpr (hp t (Set.Ioo_subset_Icc_self ht)),S.hΨ_flow y t (hmem t (Set.Ioo_subset_Icc_self ht))⟩
  exact w2_swarm_transit_of_height_path_mem_5d hF (k := 0) hab γ hγ
    (fun t ht => by rw [hh t ht,zero_add]) hp
    (fun t ht => ⟨by rw [hh t ht]; exact ht,(S.hΨ_inv y t (hmem t ht)).1⟩)

omit [SecondCountableTopology M] in
theorem w2_swarm_twist_integral_transit_5d
    {N ι κ : Type} [MetricSpace N] [ChartedSpace Euc4 N] [IsManifold (𝓘(ℝ,Euc4)) ∞ N]
    {F r : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    {X : SmoothVectorField 5 M} {lo hi δ : ℝ}
    {Ψ : N × ℝ → M} {π : M → N} {γ₀ γ₁ : ι → ℝ → N} {Obs : κ → ℝ → N}
    (D : W2SwarmScheduledTwistsData5D F r X lo hi δ Ψ π γ₀ γ₁ Obs)
    (hδ : 0 < δ) (hlohi : lo < hi)
    (hpos : ∀ x, F x ∈ Set.Icc lo hi → 0 < X.lieDeriv F x)
    (i : ι) (θ : ℝ) :
    W2SwarmTransit5D D.X_tw {x | F x ∈ Set.Icc lo hi}
      (Ψ (γ₀ i θ,lo)) (Ψ (γ₁ i θ,hi)) := by
  let γ := D.β i θ
  have hmem : ∀ t ∈ Set.Icc lo hi, t ∈ Set.Ioo (lo-δ) (hi+δ) := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hh : ∀ t ∈ Set.Icc lo hi, F (γ t) = t := fun t ht => D.hβ_F i θ t (hmem t ht)
  have hp : ∀ t ∈ Set.Icc lo hi, 0 < X.lieDeriv F (γ t) := fun t ht =>
    hpos _ (by rw [hh t ht]; exact ht)
  have hc : ContinuousOn γ (Set.Icc lo hi) :=
    (D.hβ_sm i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨Set.mem_univ _,hmem t ht⟩)
  have hγ : IsPosCollinearCurve D.X_tw γ lo hi := by
    refine ⟨hc,?_⟩
    intro t ht
    exact ⟨_,inv_pos.mpr (hp t (Set.Ioo_subset_Icc_self ht)),D.hβ_flow i θ t (hmem t (Set.Ioo_subset_Icc_self ht))⟩
  have h := w2_swarm_transit_of_height_path_mem_5d hF (k := 0) hlohi γ hγ
    (fun t ht => by rw [hh t ht,zero_add])
    (fun t ht => by rw [D.hX_lie]; exact hp t ht)
    (K := {x | F x ∈ Set.Icc lo hi}) (fun t ht => by change F (γ t) ∈ Set.Icc lo hi; rw [hh t ht]; exact ht)
  change W2SwarmTransit5D D.X_tw _ (D.β i θ lo) (D.β i θ hi) at h
  rwa [D.hβ_bot_at,D.hβ_top_at] at h

omit [SecondCountableTopology M] in
/-- Time reversal of any finite genuine transit, preserving its image. -/
theorem w2_swarm_transit_reverse_5d
    {X : SmoothVectorField 5 M} {K : Set M} {x y : M}
    (h : W2SwarmTransit5D X K x y) : W2SwarmTransit5D X.neg K y x := by
  obtain ⟨T,γ,I,hT,hI,hsub,hγ,hx,hy,hK⟩ := h
  let β := fun t : ℝ => γ (T-t)
  let J := (fun t : ℝ => T-t) ⁻¹' I
  have hJ : IsOpen J := hI.preimage (continuous_const.sub continuous_id)
  have hj : ∀ t ∈ Set.Icc (0:ℝ) T, T-t ∈ Set.Icc (0:ℝ) T := fun t ht =>
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  refine ⟨T,β,J,hT,hJ,fun t ht => hsub (hj t ht),?_,by simpa [β] using hy,
    by simpa [β] using hx,fun t ht => hK _ (hj t ht)⟩
  refine ⟨hγ.1.comp (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht),?_⟩
  intro t ht e he hs
  have hd := (hγ.2 (T-t) ht e he hs).scomp t ((hasDerivAt_id t).const_sub T)
  change HasDerivAt (fun t => e (β t)) _ t at hd
  have heq : chartVec e X.neg.toFun (e (β t)) = -chartVec e X.toFun (e (β t)) := by
    unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
    rw [e.left_inv hs,map_smul,map_smul,neg_one_smul]
  rw [heq]
  simpa using hd

#print axioms w2_swarm_strip_integral_transit_5d
#print axioms w2_swarm_twist_integral_transit_5d
#print axioms w2_swarm_transit_reverse_5d
end Poincare4DModern.Outer.Close6
