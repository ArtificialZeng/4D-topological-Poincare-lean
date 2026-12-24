import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! In a compact Morse strip the forward limit of a trapped ascent trajectory
is exactly one critical point, even if several critical points have the same
critical value. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- Compact trapping plus only finitely many possible limit points implies
convergence for a continuous real-time trajectory. The argument uses the
connectedness of each tail, so it does not require a metric or distinct
critical values. -/
theorem w2_tendsto_unique_limit_of_finite_trap_5d
    (γ : ℝ → M) (hγ : Continuous γ)
    {K C : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, γ t ∈ K)
    (hC : C.Finite) (hclusters : ∀ p ∈ K, MapClusterPt p atTop γ → p ∈ C) :
    ∃ p ∈ K ∩ C, Tendsto γ atTop (𝓝 p) := by
  have hmem : ∀ᶠ t : ℝ in atTop, γ t ∈ K := (eventually_ge_atTop 0).mono htrap
  obtain ⟨p, hpK, hpcl⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  have hpC := hclusters p hpK hpcl
  refine ⟨p, ⟨hpK, hpC⟩, hK.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro q hqK hqcl
  have hqC := hclusters q hqK hqcl
  by_contra hneq
  let A := C \ {p}
  have hA : IsCompact A := (hC.subset (show A ⊆ C from Set.diff_subset)).isCompact
  have hpA : p ∉ A := by simp [A]
  obtain ⟨U, V, hU, hV, hAU, hpV, huv⟩ := hA.separation_of_notMem hpA
  have hqU : q ∈ U := hAU ⟨hqC, by simpa using hneq⟩
  have hcover : C ⊆ U ∪ V := by
    intro z hz
    by_cases he : z = p
    · exact Or.inr (he.symm ▸ hpV)
    · exact Or.inl (hAU ⟨hz, by simpa using he⟩)
  have hlim := hK.tendsto_nhdsSet_of_mapClusterPt hmem hclusters
  have hev : ∀ᶠ t : ℝ in atTop, γ t ∈ U ∪ V :=
    hlim ((hU.union hV).mem_nhdsSet.mpr hcover)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  let Y := γ '' Set.Ici T
  have hYconn : IsPreconnected Y :=
    isPreconnected_Ici.image _ hγ.continuousOn
  have hYsub : Y ⊆ U ∪ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact hT t ht
  rcases hYconn.subset_or_subset hU hV huv hYsub with hY | hY
  · obtain ⟨t, htV, htT⟩ := ((hpcl.frequently (hV.mem_nhds hpV)).and_eventually
        (eventually_ge_atTop T)).exists
    exact Set.disjoint_left.mp huv (hY ⟨t, htT, rfl⟩) htV
  · obtain ⟨t, htU, htT⟩ := ((hqcl.frequently (hU.mem_nhds hqU)).and_eventually
        (eventually_ge_atTop T)).exists
    exact Set.disjoint_left.mp huv htU (hY ⟨t, htT, rfl⟩)

/-- For a genuine smooth Morse ascent field, a trapped orbit in any compact
region with finitely many critical points converges to one of them. -/
theorem w2_tendsto_critical_of_finite_compact_trap_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (x : M) (b : ℝ) (hbd : ∀ t ≥ 0, F (Φ t x) ≤ b)
    {K : Set M} (hK : IsCompact K) (htrap : ∀ t ≥ 0, Φ t x ∈ K)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (hfinite : {p ∈ K | IsCriticalPt 5 F p}.Finite) :
    ∃ p ∈ K, IsCriticalPt 5 F p ∧ Tendsto (fun t => Φ t x) atTop (𝓝 p) := by
  have hγcont : Continuous (fun t => Φ t x) := continuousOn_univ.mp (hΦcurve x).1
  obtain ⟨p, hp, ht⟩ := w2_tendsto_unique_limit_of_finite_trap_5d
    (fun t => Φ t x) hγcont hK htrap hfinite (fun p hpK hp => by
      refine ⟨hpK, ?_⟩
      by_contra hn
      have hz := w2_flow_cluster_lieDeriv_zero_5d X F hF hXnn Φ hΦ0 hΦadd
        hΦcont hΦcurve x b hbd p hp
      linarith [hpos p hpK hn])
  exact ⟨p, hp.1, hp.2.2, ht⟩

#print axioms w2_tendsto_unique_limit_of_finite_trap_5d
#print axioms w2_tendsto_critical_of_finite_compact_trap_5d

end Poincare4DModern.Outer
