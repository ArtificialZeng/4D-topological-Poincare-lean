-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05G_TransitComposition.lean (sha256 27feca3c28c63cd73d89bb8968ba250f3b9a7373720a9083f4d74a40bee2c493), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05G_IntegralTransits

/-! Compact cutoff realization and composition of exact finite flow
segments, including endpoint-only agreement and reversal. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]

/-- A positive-duration genuine integral transit inside the specified set. -/
def W2SwarmTransit5D (X : SmoothVectorField 5 M) (K : Set M) (x y : M) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → M) (I : Set ℝ), 0 < T ∧ IsOpen I ∧
    Set.Icc 0 T ⊆ I ∧ X.IsIntegralCurve γ I ∧
    γ 0 = x ∧ γ T = y ∧ ∀ t ∈ Set.Icc 0 T, γ t ∈ K

omit [T2Space M] in
/-- An entire closed segment of a complete cutoff flow lying in its
agreement region has a genuine open-domain realization. -/
theorem w2_swarm_transit_of_cutoff_5d
    {X Y : SmoothVectorField 5 M} {W K : Set M}
    (hW : IsOpen W) (hY : ∀ z ∈ W, Y.toFun z = X.toFun z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ z, Φ 0 z = z)
    (hΦ : ∀ z, Y.IsIntegralCurve (fun t => Φ t z) Set.univ)
    (x : M) {T : ℝ} (hT : 0 < T)
    (hstay : ∀ t ∈ Set.Icc 0 T, Φ t x ∈ W ∩ K) :
    W2SwarmTransit5D X K x (Φ T x) := by
  let γ := fun t => Φ t x
  have hc : Continuous γ := continuousOn_univ.mp (hΦ x).1
  refine ⟨T,γ,γ ⁻¹' W,hT,hW.preimage hc,fun t ht => (hstay t ht).1,
    ⟨hc.continuousOn,?_⟩,hΦ0 x,rfl,fun t ht => (hstay t ht).2⟩
  intro t ht e he hs
  have hd := (hΦ x).2 t (Set.mem_univ _) e he hs
  have hcv : chartVec e Y.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
    unfold chartVec
    rw [e.left_inv hs,hY _ ht]
  rwa [hcv] at hd

/-- A continuous segment which is an integral curve in its interior
can be extended to a genuine open-domain transit without losing points. -/
theorem w2_swarm_transit_of_segment_5d
    {X : SmoothVectorField 5 M} {K : Set M}
    {a b : ℝ} (hab : a < b) (γ : ℝ → M)
    (hc : ContinuousOn γ (Set.Icc a b))
    (hγ : X.IsIntegralCurve γ (Set.Ioo a b))
    (hK : ∀ t ∈ Set.Icc a b, γ t ∈ K) :
    W2SwarmTransit5D X K (γ a) (γ b) := by
  let C := γ '' Set.Icc a b
  obtain ⟨Y,W,_,Φ,hW,hCW,_,_,_,hY,_,_,hΦ0,hΦadd,hΦsm,hΦ⟩ :=
    exists_w2_compact_cutoff_flow_5d X (U := Set.univ) (isCompact_Icc.image_of_continuousOn hc)
      isOpen_univ (Set.subset_univ _)
  have hγY : Y.IsIntegralCurve γ (Set.Ioo a b) := by
    refine ⟨hγ.1,?_⟩
    intro t ht e he hs
    have hd := hγ.2 t ht e he hs
    have hw := hCW ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩
    have heq : chartVec e Y.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
      unfold chartVec
      rw [e.left_inv hs,hY _ hw]
    rwa [heq]
  have hm := w2_swarm_full_flow_matches_segment_5d Y Φ hΦ0 hΦadd hΦsm.continuous hΦ hab γ hc hγY
  have hstay : ∀ t ∈ Set.Icc (0:ℝ) (b-a), Φ t (γ a) ∈ W ∩ K := by
    intro t ht
    have hs : a+t ∈ Set.Icc a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := hm (a+t) hs
    rw [show a+t-a=t by ring] at he
    rw [he]
    exact ⟨hCW ⟨_,hs,rfl⟩,hK _ hs⟩
  have ht := w2_swarm_transit_of_cutoff_5d hW hY Φ hΦ0 hΦ (γ a) (sub_pos.mpr hab) hstay
  rwa [hm b ⟨hab.le,le_rfl⟩] at ht

omit [T2Space M] in
theorem w2_swarm_transit_mono_5d
    {X : SmoothVectorField 5 M} {K L : Set M} {x y : M}
    (h : W2SwarmTransit5D X K x y) (hKL : K ⊆ L) : W2SwarmTransit5D X L x y := by
  obtain ⟨T,γ,I,hT,hI,hsub,hγ,hx,hy,hK⟩ := h
  exact ⟨T,γ,I,hT,hI,hsub,hγ,hx,hy,fun t ht => hKL (hK t ht)⟩

/-- Pointwise agreement just on the segment is sufficient for transfer
to another field, since a new cutoff extends the two endpoint germs. -/
theorem w2_swarm_transit_transfer_5d
    {X Y : SmoothVectorField 5 M} {K : Set M} {x y : M}
    (h : W2SwarmTransit5D X K x y)
    (hXY : ∀ z ∈ K, X.toFun z = Y.toFun z) :
    W2SwarmTransit5D Y K x y := by
  obtain ⟨T,γ,I,hT,_,hsub,hγ,hx,hy,hK⟩ := h
  have hc := hγ.1.mono hsub
  have hγY : Y.IsIntegralCurve γ (Set.Ioo 0 T) := by
    refine ⟨hc.mono Set.Ioo_subset_Icc_self,?_⟩
    intro t ht e he hs
    have ht' := Set.Ioo_subset_Icc_self ht
    have hd := hγ.2 t (hsub ht') e he hs
    have heq : chartVec e X.toFun (e (γ t)) = chartVec e Y.toFun (e (γ t)) := by
      unfold chartVec
      rw [e.left_inv hs,hXY _ (hK t ht')]
    rwa [heq] at hd
  rw [← hx,← hy]
  exact w2_swarm_transit_of_segment_5d hT γ hc hγY hK

/-- Exact ordered composition of closed integral transits. -/
theorem w2_swarm_transit_trans_5d
    {X : SmoothVectorField 5 M} {K : Set M} {x y z : M}
    (h₁ : W2SwarmTransit5D X K x y) (h₂ : W2SwarmTransit5D X K y z) :
    W2SwarmTransit5D X K x z := by
  obtain ⟨T,α,I,hT,hI,hIT,hα,hα0,hαT,hαK⟩ := h₁
  obtain ⟨S,β,J,hS,hJ,hJS,hβ,hβ0,hβS,hβK⟩ := h₂
  let C := α '' Set.Icc 0 T ∪ β '' Set.Icc 0 S
  have hc : IsCompact C := (isCompact_Icc.image_of_continuousOn (hα.1.mono hIT)).union
    (isCompact_Icc.image_of_continuousOn (hβ.1.mono hJS))
  obtain ⟨Y,W,_,Φ,hW,hCW,_,_,_,hY,_,_,hΦ0,hΦadd,_,hΦ⟩ :=
    exists_w2_compact_cutoff_flow_5d X (U := Set.univ) hc isOpen_univ (Set.subset_univ _)
  have h₁ := w2_flow_agrees_on_segment_5d hW hY Φ hΦ0 hΦ hI hα (T := T)
    (by simpa [Set.uIcc_of_le hT.le] using hIT)
    (fun t ht => hCW (Or.inl ⟨t,by simpa [Set.uIcc_of_le hT.le] using ht,rfl⟩))
  have h₂ := w2_flow_agrees_on_segment_5d hW hY Φ hΦ0 hΦ hJ hβ (T := S)
    (by simpa [Set.uIcc_of_le hS.le] using hJS)
    (fun t ht => hCW (Or.inr ⟨t,by simpa [Set.uIcc_of_le hS.le] using ht,rfl⟩))
  rw [hα0] at h₁
  rw [hβ0] at h₂
  have hy : Φ T x = y := (h₁ T Set.right_mem_uIcc).trans hαT
  have hz : Φ (T+S) x = z := by
    rw [add_comm T S,← hΦadd,hy]
    exact (h₂ S Set.right_mem_uIcc).trans hβS
  have hstay : ∀ t ∈ Set.Icc (0:ℝ) (T+S), Φ t x ∈ W ∩ K := by
    intro t ht
    by_cases hle : t ≤ T
    · have hu : t ∈ Set.Icc 0 T := ⟨ht.1,hle⟩
      rw [h₁ t (by simpa [Set.uIcc_of_le hT.le] using hu)]
      exact ⟨hCW (Or.inl ⟨_,hu,rfl⟩),hαK _ hu⟩
    · have hu : t-T ∈ Set.Icc 0 S := ⟨by linarith,by linarith [ht.2]⟩
      have he : Φ t x = Φ (t-T) y := by rw [← hy,hΦadd,show t-T+T=t by ring]
      rw [he,h₂ (t-T) (by simpa [Set.uIcc_of_le hS.le] using hu)]
      exact ⟨hCW (Or.inr ⟨_,hu,rfl⟩),hβK _ hu⟩
  have h := w2_swarm_transit_of_cutoff_5d hW hY Φ hΦ0 hΦ x (add_pos hT hS) hstay
  rwa [hz] at h

#print axioms w2_swarm_transit_of_segment_5d
#print axioms w2_swarm_transit_transfer_5d
#print axioms w2_swarm_transit_trans_5d
end Poincare4DModern.Outer.Close6
