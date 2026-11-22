import B2SFixedCollarTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fixedCollarFiveManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} (X : OneCrossing C)

omit [T2Space P] in
theorem crossing_gamma_eq_flow : X.gamma = fun t => C.flow.flow t (X.gamma 0) := by
  funext t
  simpa only [add_zero] using X.orbit t 0

omit [T2Space P] in
theorem crossing_gamma_continuous : Continuous X.gamma := by
  rw [crossing_gamma_eq_flow X]
  exact (C.flow.smooth.comp (contMDiff_id.prodMk contMDiff_const)).continuous

private theorem gamma_eq_const_of_endpoint {y : W U} (hy : y ∈ ({C.p,C.q} : Finset (W U)))
    {t : ℝ} (ht : X.gamma t = y) : X.gamma = fun _ => y := by
  funext a
  have he := X.orbit (a - t) t
  rw [sub_add_cancel, ht, C.flow.flow_crit hy] at he
  exact he

theorem crossing_gamma_ne_endpoints (t : ℝ) : X.gamma t ≠ C.p ∧ X.gamma t ≠ C.q := by
  constructor
  · intro ht
    have he := X.upper_limit
    rw [gamma_eq_const_of_endpoint X (by simp) ht] at he
    exact C.distinct (tendsto_nhds_unique tendsto_const_nhds he)
  · intro ht
    have he := X.lower_limit
    rw [gamma_eq_const_of_endpoint X (by simp) ht] at he
    exact C.distinct (tendsto_nhds_unique he tendsto_const_nhds)

theorem crossing_closure_range : closure (range X.gamma) = range X.gamma ∪ {C.p,C.q} := by
  have hp : C.p ∈ closure (range X.gamma) :=
    mem_closure_of_tendsto X.lower_limit (Eventually.of_forall mem_range_self)
  have hq : C.q ∈ closure (range X.gamma) :=
    mem_closure_of_tendsto X.upper_limit (Eventually.of_forall mem_range_self)
  apply Subset.antisymm ?_ (union_subset subset_closure (by simp [insert_subset_iff, hp, hq]))
  intro x hx
  by_contra h
  have hnon : x ∉ range X.gamma := fun hx' => h (Or.inl hx')
  have hxp : x ≠ C.p := fun he => h (Or.inr (by simp [he]))
  have hxq : x ≠ C.q := fun he => h (Or.inr (by simp [he]))
  obtain ⟨A, V, hA, hV, hxA, hpV, hAV⟩ := t2_separation hxp
  obtain ⟨B, Q, hB, hQ, hxB, hqQ, hBQ⟩ := t2_separation hxq
  obtain ⟨b, hb⟩ := eventually_atTop.1 (X.lower_limit.eventually (hV.mem_nhds hpV))
  obtain ⟨a, ha⟩ := eventually_atBot.1 (X.upper_limit.eventually (hQ.mem_nhds hqQ))
  let M := X.gamma '' Icc a b
  have hc : IsClosed M := (isCompact_Icc.image (crossing_gamma_continuous X)).isClosed
  have hxM : x ∈ Mᶜ := fun hM => hnon (image_subset_range _ _ hM)
  have hopen : IsOpen (A ∩ B ∩ Mᶜ) := (hA.inter hB).inter hc.isOpen_compl
  obtain ⟨y, hy, t, rfl⟩ :=
    mem_closure_iff_nhds.mp hx _ (hopen.mem_nhds ⟨⟨hxA, hxB⟩, hxM⟩)
  by_cases ht : b ≤ t
  · exact Set.disjoint_left.mp hAV hy.1.1 (hb t ht)
  · by_cases ht' : t ≤ a
    · exact Set.disjoint_left.mp hBQ hy.1.2 (ha t ht')
    · exact hy.2 ⟨t, ⟨le_of_not_ge ht', le_of_not_ge ht⟩, rfl⟩

theorem crossing_closure_subset_tube : closure (range X.gamma) ⊆ C.tube :=
  closure_minimal X.in_tube C.tube_compact.isClosed

theorem crossing_closure_compact : IsCompact (closure (range X.gamma)) :=
  C.tube_compact.of_isClosed_subset isClosed_closure (crossing_closure_subset_tube X)

/-- Height strictly decreases along the original entire connecting orbit.
The native strip's actual derivative supplies the strict inequality. -/
theorem crossing_height_strictAnti : StrictAnti (S.f ∘ X.gamma) := by
  have hf : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f := by
    have he : S.f ∘ (modelChange U).symm = S.f := rfl
    simpa only [he] using S.smooth.comp (modelChange U).symm.contMDiff
  have hanti : Antitone (S.f ∘ X.gamma) := by
    rw [crossing_gamma_eq_flow X]
    exact C.flow.f_flow_antitone hf (X.gamma 0)
  have hl := S.smooth.continuous.continuousAt.tendsto.comp X.lower_limit
  have hu := S.smooth.continuous.continuousAt.tendsto.comp X.upper_limit
  have hin (t : ℝ) : S.f (X.gamma t) ∈ Icc C.a C.b := by
    have hpt : S.f C.p ≤ S.f (X.gamma t) :=
      le_of_tendsto hl ((eventually_ge_atTop t).mono fun _ h => hanti h)
    have htq : S.f (X.gamma t) ≤ S.f C.q :=
      ge_of_tendsto hu ((eventually_le_atBot t).mono fun _ h => hanti h)
    exact ⟨C.window.2.1.le.trans hpt, htq.trans C.window.2.2.2.1.le⟩
  apply strictAnti_of_deriv_neg
  intro t
  have hd : HasDerivAt (S.f ∘ X.gamma)
      (dfV fiveModel S.f C.strip.V (X.gamma t)) t := by
    rw [crossing_gamma_eq_flow X]
    exact C.flow.hasDerivAt_f_flow hf (X.gamma 0) t
  rw [hd.deriv]
  have hne := crossing_gamma_ne_endpoints X t
  exact C.strip.neg _ (hin t) (by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hne)

end Poincare4D.B2S
