import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_OneFourTradingAndSameLevel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # N9/O2: finite-layer per-region barriers
Local finiteness and disjoint height intervals alone do not give a uniform count:
infinitely many disjoint intervals may fit in a bounded height range. Monotonicity
of height on a trajectory also does not imply connected visits to an arbitrary
spatial subset of a slab. We use first/last hits, so repeated visits to the same
region cost just its radial diameter. A uniform bound on the number of distinct
regions encountered follows from a finite-layer exclusion certificate.

Application to Pure23ClosurePart1: the closed supports (or closed containing
regions) must have a uniform radial diameter and satisfy the layer exclusion
for the *modified* height and field. The cancellation wrapper supplies equality
off the supports and nonnegative height derivative, but not the uniform
exclusion certificate. Normal forms and pair isolation are separate inputs.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- First hit of the first region, last hit of that region, then induct on
the remaining distinct regions. Only edit-free gaps use the old spread bound. -/
theorem finite_region_endpoint_spread
    {ι : Type*} {T : ι → Set ℝ} {r : ℝ → ℝ} {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hT : ∀ i, IsClosed (T i))
    (hdiam : ∀ i s t, s ∈ T i → t ∈ T i → |r t - r s| ≤ d)
    {a b : ℝ} (hab : a ≤ b)
    (hout : ∀ s t, a ≤ s → t ≤ b → s ≤ t →
      (∀ u ∈ Ioo s t, ∀ i, u ∉ T i) → |r t - r s| ≤ R)
    (A : Finset ι) (hcover : ∀ u ∈ Ioo a b, ∀ i, u ∈ T i → i ∈ A) :
    |r b - r a| ≤ (A.card + 1 : ℝ) * R + A.card * d := by
  classical
  suffices H : ∀ n : ℕ, ∀ (A : Finset ι), A.card = n →
      ∀ s t : ℝ, a ≤ s → t ≤ b → s ≤ t →
      (∀ u ∈ Ioo s t, ∀ i, u ∈ T i → i ∈ A) →
      |r t - r s| ≤ (n + 1 : ℝ) * R + n * d by
    exact H A.card A rfl a b le_rfl le_rfl hab hcover
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hcard s t hs ht hst hc
    let K := Icc s t ∩ ⋃ i ∈ A, T i
    have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_biUnion_finset fun i _ => hT i)) inter_subset_left
    by_cases hne : K.Nonempty
    · obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne continuousOn_id
      obtain ⟨i, hi, hpi⟩ : ∃ i ∈ A, p ∈ T i := by simpa [mem_iUnion] using hp.2
      let Ki := Icc s t ∩ T i
      have hKi : IsCompact Ki := isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter (hT i)) inter_subset_left
      obtain ⟨q, hq, hqmax⟩ := hKi.exists_isMaxOn ⟨p, hp.1, hpi⟩ continuousOn_id
      have hpq : p ≤ q := hqmax ⟨hp.1, hpi⟩
      have hfirst : |r p - r s| ≤ R := hout s p hs (hp.1.2.trans ht) hp.1.1
        (fun u hu j hj => by
          have hu' : u ∈ Ioo s t := ⟨hu.1, hu.2.trans_le hp.1.2⟩
          exact hu.2.not_ge (hpmin ⟨Ioo_subset_Icc_self hu', mem_iUnion.mpr ⟨j,
            mem_iUnion.mpr ⟨hc u hu' j hj, hj⟩⟩⟩))
      have hlast : ∀ u ∈ Ioo q t, ∀ j, u ∈ T j → j ∈ A.erase i := by
        intro u hu j hj
        have hu' : u ∈ Ioo s t := ⟨hq.1.1.trans_lt hu.1, hu.2⟩
        refine Finset.mem_erase.mpr ⟨?_, hc u hu' j hj⟩
        rintro rfl
        exact hu.1.not_ge (hqmax ⟨Ioo_subset_Icc_self hu', hj⟩)
      have hlt : (A.erase i).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hi
      have hrest := ih (A.erase i).card hlt (A.erase i) rfl q t
        (hs.trans hq.1.1) ht hq.1.2 hlast
      have hcnt : ((A.erase i).card : ℝ) + 1 = n := by
        exact_mod_cast (show (A.erase i).card + 1 = n by
          rw [Finset.card_erase_add_one hi, hcard])
      have hm := hdiam i p q hpi hq.2
      have htri₁ := abs_sub_le (r t) (r q) (r s)
      have htri₂ := abs_sub_le (r q) (r p) (r s)
      calc
        |r t - r s| ≤ R + d + (((A.erase i).card : ℝ) + 1) * R + (A.erase i).card * d := by
          linarith
        _ = (n + 1 : ℝ) * R + n * d := by
          rw [show ((A.erase i).card : ℝ) = (n : ℝ) - 1 by linarith]
          ring
    · have hh : |r t - r s| ≤ R := hout s t hs ht hst (fun u hu i hi =>
        hne ⟨u, Ioo_subset_Icc_self hu, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hc u hu i hi, hi⟩⟩⟩)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith [mul_nonneg hn hR, mul_nonneg hn hd]

/-- A height slab is traversed in one interval of times (possibly empty or
degenerate). This at-most-once statement applies to full height slabs, not
arbitrary spatial subsets. -/
theorem orbit_visits_each_region_at_most_once
    {f : ℝ → ℝ} {a b l h : ℝ} (hf : MonotoneOn f (Icc a b)) :
    Set.OrdConnected (Icc a b ∩ f ⁻¹' Icc l h) := by
  constructor
  intro s hs t ht u hu
  have hu' : u ∈ Icc a b := ⟨hs.1.1.trans hu.1, hu.2.trans ht.1.2⟩
  exact ⟨hu', hs.2.1.trans (hf hs.1 hu' hu.1), (hf hu' ht.1 hu.2).trans ht.2.2⟩

section Manifold
private abbrev Euc5 := Euc 5
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- Uniform bound when a trajectory hits at most one distinct region per layer.
The family may be infinite. The bound is independent of its cardinality. -/
theorem uniform_global_spread_of_disjoint_F_separated_edits
    {ι : Type*} {K : ι → Set M} {r : M → ℝ} {X Y : SmoothVectorField 5 M}
    {N : ℕ} (layer : ι → Fin N) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hK : ∀ i, IsClosed (K i))
    (hrK : ∀ i x, x ∈ K i → ∀ y, y ∈ K i → |r y - r x| ≤ d)
    (hYX : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b) - r (γ a)| ≤ R)
    (hbarrier : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      ∀ i j, layer i = layer j →
      (∃ s ∈ Icc a b, γ s ∈ K i) → (∃ t ∈ Icc a b, γ t ∈ K j) → i = j)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M} (hγ : IsPosCollinearCurve Y γ a b) :
    |r (γ b) - r (γ a)| ≤ (N + 1 : ℝ) * R + N * d := by
  classical
  let T : ι → Set ℝ := fun i => Icc a b ∩ γ ⁻¹' K i
  let H : Set ι := {i | (T i).Nonempty}
  have hinj : Set.InjOn layer H := by
    intro i hi j hj hij
    exact hbarrier a b hab γ hγ i j hij hi hj
  have hfin : H.Finite := Set.Finite.of_injOn (Set.mapsTo_univ _ _) hinj Set.finite_univ
  let A := hfin.toFinset
  have hA : A.card ≤ N := by
    calc
      A.card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_le_card_of_injOn layer (fun _ _ => Finset.mem_univ _) (by
          intro i hi j hj hij
          exact hinj (hfin.mem_toFinset.mp hi) (hfin.mem_toFinset.mp hj) hij)
      _ = N := by simp
  have hT : ∀ i, IsClosed (T i) := fun i =>
    hγ.1.preimage_isClosed_of_isClosed isClosed_Icc (hK i)
  have he := finite_region_endpoint_spread (T := T) (r := r ∘ γ) hR hd hT
    (fun i s t hs ht => hrK i (γ s) hs.2 (γ t) ht.2) hab
    (fun s t hs ht hst hout => hspread s t hst γ
      (isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ hs ht)
        (fun u hu => hYX (γ u) (fun i hi => hout u hu i
          ⟨⟨hs.trans hu.1.le, hu.2.le.trans ht⟩, hi⟩))))
    A (fun u hu i hi => hfin.mem_toFinset.mpr ⟨u, hi⟩)
  have hA' : (A.card : ℝ) ≤ N := by exact_mod_cast hA
  change |r (γ b) - r (γ a)| ≤ _ at he
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hA') hR, mul_nonneg (sub_nonneg.mpr hA') hd]

/-- Sufficient height-budget certificate for the per-layer exclusion hypothesis.
Within each layer, the two auxiliary height costs exceed the available height
difference between the supports. No edit-free radial gaps are required. -/
theorem layer_exclusion_of_height_barriers
    {ι : Type*} {K : ι → Set M} {F : M → ℝ} {Y : SmoothVectorField 5 M}
    {N : ℕ} (layer : ι → Fin N) (v : Fin N → ℝ) (g : ι → M → ℝ) (ε : ι → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (g i))
    (hε : ∀ i, 0 < ε i)
    (hg_disj : ∀ i j, i ≠ j → layer i = layer j → ∀ x, g i x = 0 ∨ g j x = 0)
    (hg_K : ∀ i, ∀ x ∈ K i, g i x = ε i ∧ |F x - v (layer i)| < ε i)
    (hg_deriv : ∀ i x, |Y.lieDeriv (g i) x| ≤ Y.lieDeriv F x)
    {a b : ℝ} {γ : ℝ → M} (hγ : IsPosCollinearCurve Y γ a b) :
    ∀ i j, layer i = layer j →
      (∃ s ∈ Icc a b, γ s ∈ K i) → (∃ t ∈ Icc a b, γ t ∈ K j) → i = j := by
  have hplus (i : ι) : MonotoneOn ((F + g i) ∘ γ) (Set.Icc a b) := by
    refine isPosCollinearCurve_monotoneOn hγ (hF.add (hg i)) fun x => ?_
    unfold SmoothVectorField.lieDeriv mfderivReal
    rw [mfderiv_add ((hF x).mdifferentiableAt (by simp)) (((hg i) x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply]
    change 0 ≤ Y.lieDeriv F x + Y.lieDeriv (g i) x
    linarith [neg_le_abs (Y.lieDeriv (g i) x), hg_deriv i x]
  have hminus (i : ι) : MonotoneOn ((F - g i) ∘ γ) (Set.Icc a b) := by
    refine isPosCollinearCurve_monotoneOn hγ (hF.sub (hg i)) fun x => ?_
    unfold SmoothVectorField.lieDeriv mfderivReal
    rw [mfderiv_sub ((hF x).mdifferentiableAt (by simp)) (((hg i) x).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply]
    change 0 ≤ Y.lieDeriv F x - Y.lieDeriv (g i) x
    exact sub_nonneg.mpr ((le_abs_self _).trans (hg_deriv i x))
  have hsingle {i j : ι} {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t)
      (hl : layer i = layer j) (hi : γ s ∈ K i) (hj : γ t ∈ K j) : i = j := by
    by_contra hij
    have hsi := hg_K i _ hi
    have htj := hg_K j _ hj
    have hsj : g j (γ s) = 0 := (hg_disj i j hij hl (γ s)).resolve_left (hsi.1 ▸ (hε i).ne')
    have hti : g i (γ t) = 0 := (hg_disj i j hij hl (γ t)).resolve_right (htj.1 ▸ (hε j).ne')
    let f : ℝ → ℝ := fun u => g i (γ u) - g j (γ u)
    have hsub : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
    have hcont : ContinuousOn f (Set.Icc s t) :=
      (((hg i).continuous.comp_continuousOn hγ.1).sub
        ((hg j).continuous.comp_continuousOn hγ.1)).mono hsub
    have hzero : (0 : ℝ) ∈ Set.Icc (f t) (f s) := by
      dsimp [f]
      rw [hsi.1, htj.1, hsj, hti]
      exact ⟨by linarith [hε j], by linarith [hε i]⟩
    obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' hst hcont hzero
    have huij : g i (γ u) = 0 ∧ g j (γ u) = 0 := by
      change g i (γ u) - g j (γ u) = 0 at hfu
      rcases hg_disj i j hij hl (γ u) with hi₀ | hj₀
      · exact ⟨hi₀, by linarith⟩
      · exact ⟨by linarith, hj₀⟩
    have h1 := hplus i hs (hsub hu) hu.1
    have h2 := hminus j (hsub hu) ht hu.2
    change F (γ s) + g i (γ s) ≤ F (γ u) + g i (γ u) at h1
    change F (γ u) - g j (γ u) ≤ F (γ t) - g j (γ t) at h2
    rw [hsi.1, huij.1] at h1
    rw [htj.1, huij.2] at h2
    rw [← hl] at htj
    linarith [(abs_lt.mp hsi.2).1, (abs_lt.mp htj.2).2]
  intro i j hl ⟨s, hs, hi⟩ ⟨t, ht, hj⟩
  rcases le_total s t with h | h
  · exact hsingle hs ht h hl hi hj
  · exact (hsingle ht hs h hl.symm hj hi).symm

/-- In particular, actual positive-collinear trajectories of a nonnegative
height-derivative field traverse a full height slab in a connected time interval. -/
theorem orbit_height_slab_ordConnected_5d
    {F : M → ℝ} {Y : SmoothVectorField 5 M}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hY : ∀ x, 0 ≤ Y.lieDeriv F x)
    {a b l h : ℝ} {γ : ℝ → M} (hγ : IsPosCollinearCurve Y γ a b) :
    Set.OrdConnected (Icc a b ∩ (F ∘ γ) ⁻¹' Icc l h) :=
  orbit_visits_each_region_at_most_once (isPosCollinearCurve_monotoneOn hγ hF hY)

/-- A finite-layer certificate uses only pointwise Lie-derivative inequalities
and local height/support data. It does not assume the desired global spread. -/
structure LayerBarrierCertificate5D
    {ι : Type*} (K : ι → Set M) (F : M → ℝ) (Y : SmoothVectorField 5 M)
    {N : ℕ} (layer : ι → Fin N) where
  v : Fin N → ℝ
  g : ι → M → ℝ
  ε : ι → ℝ
  hg : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (g i)
  hε : ∀ i, 0 < ε i
  hg_disj : ∀ i j, i ≠ j → layer i = layer j → ∀ x, g i x = 0 ∨ g j x = 0
  hg_K : ∀ i, ∀ x ∈ K i, g i x = ε i ∧ |F x - v (layer i)| < ε i
  hg_deriv : ∀ i x, |Y.lieDeriv (g i) x| ≤ Y.lieDeriv F x

/-- The global finite-layer barrier estimate from a local geometric certificate.
For N = 1 the constant is 2R+d, the single-layer first/last-hit bound. -/
theorem uniform_global_spread_of_height_barrier_layers
    {ι : Type*} {K : ι → Set M} {F r : M → ℝ} {X Y : SmoothVectorField 5 M}
    {N : ℕ} (layer : ι → Fin N) {R d : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (B : LayerBarrierCertificate5D K F Y layer)
    (hK : ∀ i, IsClosed (K i))
    (hrK : ∀ i x, x ∈ K i → ∀ y, y ∈ K i → |r y - r x| ≤ d)
    (hYX : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b) - r (γ a)| ≤ R)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M} (hγ : IsPosCollinearCurve Y γ a b) :
    |r (γ b) - r (γ a)| ≤ (N + 1 : ℝ) * R + N * d :=
  uniform_global_spread_of_disjoint_F_separated_edits layer hR hd hK hrK hYX hspread
    (fun _ _ _ _ hc => layer_exclusion_of_height_barriers layer B.v B.g B.ε
      hF B.hg B.hε B.hg_disj B.hg_K B.hg_deriv hc) hab hγ

end Manifold

section CancellationInterface
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Instantiate the finite-layer bound for an actual cancellation/trading output.
It accepts the compact supports and off-support field equality of the existing
Milnor cancellation theorem. Radial thickness can be proved on larger W₀
regions and inherited by K_supp.

To discharge the universally quantified hspread_new of
exists_boundedSpread_simultaneous_cancellation_5d in Pure23ClosurePart1,
a certificate must be furnished for every output allowed by that hypothesis,
or the wrapper must be refactored to ask for a certificate only of its chosen
edit. Monotonicity of g_new is not enough to construct the certificate.
-/
theorem boundedSpread_cancellation_spread_of_layer_certificate
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {ι : Type*} {N : ℕ} (layer : ι → Fin N)
    (W₀ K_supp : ι → Set (CappedInterior U))
    (g_new : CappedInterior U → ℝ) (X_new : SmoothVectorField 5 (CappedInterior U))
    {d : ℝ} (hd : 0 ≤ d)
    (hK : ∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i)
    (hrW : ∀ i x, x ∈ W₀ i → ∀ y, y ∈ W₀ i →
      |S.r_sm y.1 - S.r_sm x.1| ≤ d)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new)
    (hX : ∀ x, (∀ i, x ∉ K_supp i) → X_new.toFun x = S.X_self.toFun x)
    (B : LayerBarrierCertificate5D K_supp g_new X_new layer) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → CappedInterior U, IsPosCollinearCurve X_new γ a b →
      |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤
        (N + 1 : ℝ) * S.R_spread + N * d := by
  intro a b hab γ hγ
  exact uniform_global_spread_of_height_barrier_layers
    (r := fun x => S.r_sm x.1) layer S.R_spread_pos.le hd hg B
    (fun i => (hK i).1.isClosed)
    (fun i x hx y hy => hrW i x ((hK i).2 hx) y ((hK i).2 hy))
    hX S.X_self_spread hab hγ

end CancellationInterface

#print axioms finite_region_endpoint_spread
#print axioms orbit_visits_each_region_at_most_once
#print axioms uniform_global_spread_of_disjoint_F_separated_edits
#print axioms layer_exclusion_of_height_barriers
#print axioms orbit_height_slab_ordConnected_5d
#print axioms uniform_global_spread_of_height_barrier_layers
#print axioms boundedSpread_cancellation_spread_of_layer_certificate
end Poincare4DModern.Outer
