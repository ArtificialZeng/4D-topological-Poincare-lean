import H2FNativeValuesR3

noncomputable section
set_option autoImplicit false
open Set Metric Filter TopologicalSpace Function Topology
open scoped Manifold ContDiff Topology ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S
open CompactTriadInterface (Handle zeroDisk)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def handleSplit (k : ℕ) (hk : k ≤ 5) : Fin k ⊕ Fin (5-k) ≃ Fin 5 :=
  finSumFinEquiv.trans (finCongr (by omega))

private def handleCoordinates (k : ℕ) (hk : k ≤ 5) : Handle k → Fin 5 → ℝ :=
  fun q i => Sum.elim
    (EuclideanSpace.equiv (Fin k) ℝ q.1.val)
    (EuclideanSpace.equiv (Fin (5-k)) ℝ q.2.val) ((handleSplit k hk).symm i)

private theorem handleCoordinates_continuous (k : ℕ) (hk : k ≤ 5) :
    Continuous (handleCoordinates k hk) := by
  apply continuous_pi
  intro i
  unfold handleCoordinates
  cases h : (handleSplit k hk).symm i with
  | inl j =>
    simp only [Sum.elim_inl]
    exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin k) ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  | inr j =>
    simp only [Sum.elim_inr]
    exact (continuous_apply j).comp ((EuclideanSpace.equiv (Fin (5-k)) ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_snd))

private theorem handleCoordinates_injective (k : ℕ) (hk : k ≤ 5) :
    Injective (handleCoordinates k hk) := by
  intro a b h
  apply Prod.ext <;> apply Subtype.ext
  · apply (EuclideanSpace.equiv (Fin k) ℝ).injective
    funext j
    simpa [handleCoordinates] using congrFun h (handleSplit k hk (Sum.inl j))
  · apply (EuclideanSpace.equiv (Fin (5-k)) ℝ).injective
    funext j
    simpa [handleCoordinates] using congrFun h (handleSplit k hk (Sum.inr j))

private theorem handleCoordinates_zero (k : ℕ) (hk : k ≤ 5) :
    handleCoordinates k hk (zeroDisk k,zeroDisk (5-k)) = 0 := by
  have e1 : EuclideanSpace.equiv (Fin k) ℝ (zeroDisk k).val = 0 :=
    (EuclideanSpace.equiv (Fin k) ℝ).map_zero
  have e2 : EuclideanSpace.equiv (Fin (5-k)) ℝ (zeroDisk (5-k)).val = 0 :=
    (EuclideanSpace.equiv (Fin (5-k)) ℝ).map_zero
  funext i
  unfold handleCoordinates
  simp only [e1,e2]
  cases h : (handleSplit k hk).symm i <;> rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- Local closed handle in the actual normal chart, with its marked centre
and with image in any prescribed ambient neighbourhood. No global seam or
adjunction is supplied here. -/
theorem exists_centered_handle_in_nhds_R3 (p : Crit S) (k : ℕ) (hk : k ≤ 5)
    {V : Set (W U)} (hV : V ∈ 𝓝 p.val) :
    ∃ cell : C(Handle k, W U), IsClosedEmbedding cell ∧
      cell (zeroDisk k,zeroDisk (5-k)) = p.val ∧ range cell ⊆ V := by
  let c := S.chart p.val p.property.1 p.property.2
  have hc0 : c.χ 0 = p.val := c.hχ0
  have hR : 0 < c.R' := by linarith [c.hr₀,c.hr₀R,c.hRR']
  have hsrc : (0 : Fin 5 → ℝ) ∈ c.χ.source := c.hball (mem_ball_self hR)
  have hmem : c.χ ⁻¹' V ∈ 𝓝 0 :=
    (c.χ.continuousAt hsrc).preimage_mem_nhds (hc0.symm ▸ hV)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (c.χ.open_source.mem_nhds hsrc) hmem)
  let g := handleCoordinates k hk
  have hg : Continuous g := handleCoordinates_continuous k hk
  obtain ⟨R,hRbound⟩ := (isCompact_univ.image hg).isBounded.subset_closedBall (0 : Fin 5 → ℝ)
  let δ := r / (1 + |R|)
  have hδ : 0 < δ := div_pos hr (by positivity)
  let scale := fun x : Handle k => δ • g x
  have hscale : ∀ x, scale x ∈ ball 0 r := by
    intro x
    have hb : ‖g x‖ ≤ R := mem_closedBall_zero_iff.mp (hRbound (mem_image_of_mem g (mem_univ x)))
    rw [mem_ball_zero_iff]
    change ‖δ • g x‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    apply (mul_lt_mul_iff_right₀ (show 0 < 1 + |R| by positivity)).mp
    calc
      (1 + |R|) * (δ * ‖g x‖) = r * ‖g x‖ := by
        rw [← mul_assoc,mul_comm (1 + |R|) δ]
        dsimp [δ]
        rw [div_mul_cancel₀ _ (by positivity : 1 + |R| ≠ 0)]
      _ < (1 + |R|) * r := by
        rw [mul_comm (1 + |R|) r]
        exact mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) hr
  have hsc : Continuous scale := (continuous_const (y := δ)).smul hg
  have hcell : Continuous (c.χ ∘ scale) :=
    c.χ.continuousOn.comp_continuous hsc (fun x => (hrV (hscale x)).1)
  have hinj : Injective (c.χ ∘ scale) := by
    intro x y h
    have hp := c.χ.injOn (hrV (hscale x)).1 (hrV (hscale y)).1 h
    apply handleCoordinates_injective k hk
    exact (smul_right_injective _ hδ.ne' hp : g x = g y)
  refine ⟨⟨_,hcell⟩,hcell.isClosedEmbedding hinj,?_,?_⟩
  · change c.χ (δ • handleCoordinates k hk (zeroDisk k,zeroDisk (5-k))) = p.val
    rw [handleCoordinates_zero,smul_zero,hc0]
  · rintro _ ⟨x,rfl⟩
    exact (hrV (hscale x)).2

/-- NON-VACUOUS analytic part of the positive B3 benchmark. Both actual
handle-shaped chart embeddings lie in disjoint bands of the same native
Morse state, with a third critical value strictly between the bands. -/
theorem native_two_three_cells_with_intermediate_critical_R3 :
    ∃ (T : MorseState productBoundaryR2) (p r q : Crit T)
      (pCell : C(Handle 2, W productCapR2)) (qCell : C(Handle 3, W productCapR2)),
      Index T p = 2 ∧ Index T q = 3 ∧ IsClosedEmbedding pCell ∧ IsClosedEmbedding qCell ∧
      pCell (zeroDisk 2,zeroDisk 3) = p.val ∧ qCell (zeroDisk 3,zeroDisk 2) = q.val ∧
      range pCell ⊆ interior productTriadR2.carrier ∩ T.f ⁻¹' Iio (T.f r) ∧
      range qCell ⊆ interior productTriadR2.carrier ∩ T.f ⁻¹' Ioi (T.f r) := by
  obtain ⟨T,p,r,q,hp,hq,hpr,hrq⟩ := native_state_with_intermediate_critical_R3
  have open_low := inter_mem
    (isOpen_interior.mem_nhds (T.critical_interior _ p.property.1 p.property.2).1)
    ((isOpen_Iio.preimage T.smooth.continuous).mem_nhds hpr)
  have open_high := inter_mem
    (isOpen_interior.mem_nhds (T.critical_interior _ q.property.1 q.property.2).1)
    ((isOpen_Ioi.preimage T.smooth.continuous).mem_nhds hrq)
  obtain ⟨J,hJ,cJ,rJ⟩ := exists_centered_handle_in_nhds_R3 p 2 (by decide) open_low
  obtain ⟨K,hK,cK,rK⟩ := exists_centered_handle_in_nhds_R3 q 3 (by decide) open_high
  exact ⟨T,p,r,q,J,K,hp,hq,hJ,hK,cJ,cK,rJ,rK⟩

end Poincare4D.H2F
