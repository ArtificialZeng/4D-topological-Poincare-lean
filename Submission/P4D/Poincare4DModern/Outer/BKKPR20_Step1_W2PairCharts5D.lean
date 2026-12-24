import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2LocalExtremalPreparation5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Align independent Morse balls in two disjoint prescribed open
neighborhoods. Both exact chart models survive the two local field edits. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Exact indexed chart at a critical point, with the index supplied by
the source rather than by a separate Morse-index choice. -/
theorem w2_exists_indexed_morse_chart
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    {p : CappedInterior U} (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p) :
    ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      φ ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      p ∈ φ.source ∧ φ p = 0 ∧ φ.symm 0 = p ∧
      ∀ y ∈ φ.target, S.F_self (φ.symm y).1 =
        S.F_self p.1 + morseQuad (S.critIdx p).1 5 y := by
  obtain ⟨k,hk,φ,hps,hp0,hφ,hφs,hq⟩ :=
    exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse p hp
  have hi := S.critIdx_unique p hp k hk φ hps hp0 (hφ.of_le (by simp)) (hφs.of_le (by simp)) hq
  refine ⟨φ,mem_maximalAtlas_of_contMDiffOn φ hφ hφs,hps,hp0,?_,?_⟩
  · rw [←hp0,φ.left_inv hps]
  · intro y hy
    rw [←hi]
    exact hq y hy

theorem w2_exists_disjoint_aligned_pair_charts
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    {p q : CappedInterior U}
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hq : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    {Vₚ Vq : Set (CappedInterior U)} (hVp : IsOpen Vₚ) (hVq : IsOpen Vq)
    (hpV : p ∈ Vₚ) (hqV : q ∈ Vq) (hdisj : Disjoint Vₚ Vq)
    {a b : ℝ} (ha : a < S.F_self p.1) (hab : S.F_self p.1 < S.F_self q.1)
    (hb : S.F_self q.1 < b) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U))
      (φp φq : OpenPartialHomeomorph (CappedInterior U) Euc5) (rp rq : ℝ),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ T.δ_wall = S.δ_wall ∧
      T.F_self = S.F_self ∧ T.critIdx = S.critIdx ∧
      IsCompact K ∧ K ⊆ Vₚ ∪ Vq ∧ (∀ x ∉ K, T.X_self.toFun x = S.X_self.toFun x) ∧
      0 < rp ∧ 0 < rq ∧
      a < T.F_self p.1-rp^2 ∧ T.F_self p.1+rp^2 < T.F_self q.1-rq^2 ∧
      T.F_self q.1+rq^2 < b ∧
      φp ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      φq ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ (CappedInterior U) ∧
      φp.symm 0 = p ∧ φq.symm 0 = q ∧
      Metric.closedBall (0:Euc5) rp ⊆ φp.target ∧
      Metric.closedBall (0:Euc5) rq ⊆ φq.target ∧
      φp.symm '' Metric.closedBall (0:Euc5) rp ⊆ Vₚ ∩ w2WallFree T ∧
      φq.symm '' Metric.closedBall (0:Euc5) rq ⊆ Vq ∩ w2WallFree T ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rp, T.F_self (φp.symm y).1 =
        T.F_self p.1 + morseQuad (T.critIdx p).1 5 y) ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rq, T.F_self (φq.symm y).1 =
        T.F_self q.1 + morseQuad (T.critIdx q).1 5 y) ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rp, chartVec φp T.X_self.toFun y = morseGrad2 (T.critIdx p).1 y) ∧
      (∀ y ∈ Metric.closedBall (0:Euc5) rq, chartVec φq T.X_self.toFun y = morseGrad2 (T.critIdx q).1 y) := by
  obtain ⟨φp,hφp,hps,hp0,hpzero,hpq⟩ := w2_exists_indexed_morse_chart S hp
  obtain ⟨S₁,C₁,Rp,hW₁,hr₁,hc₁,hw₁,hF₁,hi₁,hRp,hbtp,hKp,hKps,hXp,hmodelp⟩ :=
    w2_align_local_wallTrapped_chart S C hp hφp hps hp0 hpq hVp hpV
  have hq₁ : IsCriticalPt 5 (S₁.F_self ∘ Subtype.val) q := by rwa [hF₁]
  obtain ⟨φq,hφq,hqs,hq0,hqzero,hqq⟩ := w2_exists_indexed_morse_chart S₁ hq₁
  obtain ⟨T,C',Rq,hW₂,hr₂,hc₂,hw₂,hF₂,hi₂,hRq,hbtq,hKq,hKqs,hXq,hmodelq⟩ :=
    w2_align_local_wallTrapped_chart S₁ C₁ hq₁ hφq hqs hq0 hqq hVq hqV
  let Kp := φp.symm '' Metric.closedBall (0:Euc5) Rp
  let Kq := φq.symm '' Metric.closedBall (0:Euc5) Rq
  have hF : T.F_self = S.F_self := hF₂.trans hF₁
  have hi : T.critIdx = S.critIdx := hi₂.trans hi₁
  have hwallp : w2WallFree T = w2WallFree S := by
    unfold w2WallFree
    rw [hr₂,hr₁,hc₂,hc₁,hw₂,hw₁]
  have hwallq : w2WallFree T = w2WallFree S₁ := by
    unfold w2WallFree
    rw [hr₂,hc₂,hw₂]
  let ε := min (min (S.F_self p.1-a) (b-S.F_self q.1)) ((S.F_self q.1-S.F_self p.1)/2)
  have hε : 0 < ε := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (half_pos (sub_pos.mpr hab))
  let r := min (min (Rp/2) (Rq/2)) (min (ε/2) (1/2:ℝ))
  have hr : 0 < r := lt_min (lt_min (half_pos hRp) (half_pos hRq)) (lt_min (half_pos hε) (by norm_num))
  have hrp : r ≤ Rp/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrq : r ≤ Rq/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hre : r ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrsq : r^2 < ε := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hrp' : r ≤ Rp := hrp.trans (by linarith)
  have hrq' : r ≤ Rq := hrq.trans (by linarith)
  have hbrp : Metric.closedBall (0:Euc5) r ⊆ Metric.closedBall (0:Euc5) Rp := Metric.closedBall_subset_closedBall hrp'
  have hbrq : Metric.closedBall (0:Euc5) r ⊆ Metric.closedBall (0:Euc5) Rq := Metric.closedBall_subset_closedBall hrq'
  refine ⟨T,C',Kp∪Kq,φp,φq,r,r,hW₂.trans hW₁,hr₂.trans hr₁,hc₂.trans hc₁,hw₂.trans hw₁,hF,hi,
    hKp.union hKq,union_subset (hKps.trans Set.inter_subset_left |>.trans Set.subset_union_left)
      (hKqs.trans Set.inter_subset_left |>.trans Set.subset_union_right),?_,hr,hr,?_,?_,?_,
    hφp,hφq,hpzero,hqzero,hbrp.trans hbtp,hbrq.trans hbtq,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hXq x (fun h => hx (Or.inr h)),hXp x (fun h => hx (Or.inl h))]
  · rw [hF]
    have he : ε ≤ S.F_self p.1-a := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  · rw [hF]
    have he : ε ≤ (S.F_self q.1-S.F_self p.1)/2 := min_le_right _ _
    linarith
  · rw [hF]
    have he : ε ≤ b-S.F_self q.1 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  · rw [hwallp]
    exact (Set.image_mono hbrp).trans hKps
  · rw [hwallq]
    exact (Set.image_mono hbrq).trans hKqs
  · intro y hy
    rw [hF,hi]
    exact hpq y (hbtp (hbrp hy))
  · intro y hy
    rw [hF₂,hi₂]
    exact hqq y (hbtq (hbrq hy))
  · intro y hy
    have hpV : φp.symm y ∈ Vₚ := (hKps ⟨y,hbrp hy,rfl⟩).1
    have hnot : φp.symm y ∉ Kq := fun h => Set.disjoint_left.mp hdisj hpV ((hKqs h).1)
    unfold chartVec
    rw [hXq _ hnot,hi]
    exact hmodelp y (Metric.closedBall_subset_closedBall hrp hy)
  · intro y hy
    rw [hi₂]
    exact hmodelq y (Metric.closedBall_subset_closedBall hrq hy)

#print axioms w2_exists_indexed_morse_chart
#print axioms w2_exists_disjoint_aligned_pair_charts
end Poincare4DModern.Outer
