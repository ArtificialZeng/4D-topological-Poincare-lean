import ActualClosedTailComponents

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualClosedTailCompactRegion
open ProperCobordism ActualRegularTailPush ActualClosedTailComponentBridge
  FilledCompactHull OriginalCountableMorseDecomposition ActualImprovedCompactEndComponents

section NativeTopology
variable {P : Type} [TopologicalSpace P] {U : Opens P}
  {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}

/-- The entire actual instant-push trajectory of an already open-tail point
stays in that SAME actual open-tail component, including time zero. -/
theorem instantPush_mem_open_component
    (D : InstantTailPush U g a b) (x : CappedCylinder (U:Set P))
    (hx : a<g x) (s : unitInterval) :
    (D.deformation (s,⟨x,hx.le⟩)).val∈connectedComponentIn {z | a<g z} x := by
  let γ : unitInterval → CappedCylinder (U:Set P) :=
    fun t => (D.deformation (t,⟨x,hx.le⟩)).val
  have hγ : Continuous γ := continuous_subtype_val.comp
    (D.deformation.continuous.comp (continuous_id.prodMk continuous_const))
  have hzero : γ 0=x := congrArg Subtype.val (D.zero ⟨x,hx.le⟩)
  have hstay : range γ ⊆ {z | a<g z} := by
    rintro _ ⟨t,rfl⟩
    change a<g (D.deformation (t,⟨x,hx.le⟩)).val
    rw [D.height]
    have htime : (t:ℝ)*min 0 (g x-b)≤0 :=
      mul_nonpos_of_nonneg_of_nonpos t.property.1 (min_le_left _ _)
    linarith
  have hsub : range γ ⊆ connectedComponentIn {z | a<g z} x :=
    (isPreconnected_range hγ).subset_connectedComponentIn ⟨0,hzero⟩ hstay
  exact hsub ⟨s,rfl⟩
end NativeTopology

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n : ℕ)

/-- Literal original closed-tail points whose actual closed-tail component
is noncompact. No component-selection or desired deletion map is an input. -/
def retainedSet : Set (CappedCylinder (U:Set P)) :=
  {x | R.inputs.level n≤R.function x ∧
    ¬IsCompact (connectedComponentIn {z | R.inputs.level n≤R.function z} x)}

/-- The same whole trajectory statement in the literal complement of the
SAME original stage K, not a replacement open region. -/
theorem original_push_mem_complement_component
    (D : InstantTailPush U R.function (R.inputs.level n) (R.inputs.buffer n))
    (x : CappedCylinder (U:Set P)) (hx : R.inputs.level n<R.function x)
    (s : unitInterval) :
    (D.deformation (s,⟨x,hx.le⟩)).val∈
      connectedComponentIn (R.exhaustion n)ᶜ x := by
  rw [←original_open_tail_eq_compl R n]
  exact instantPush_mem_open_component D x hx s

/-- Every point deleted by the actual noncompact-closed-component predicate
belongs to the SAME stage's compact filled hull. The original instant push
is internally produced; it is not an extra final input. -/
theorem retained_compl_subset_filledHull :
    (retainedSet R n)ᶜ ⊆ filledHull (R.exhaustion n) := by
  intro x hx
  by_cases hlow : R.function x≤R.inputs.level n
  · apply subset_filledHull (R.exhaustion n)
    rw [R.exhaustion_eq n]
    exact hlow
  · have hhigh : R.inputs.level n<R.function x := lt_of_not_ge hlow
    have hcompact : IsCompact
        (connectedComponentIn {z | R.inputs.level n≤R.function z} x) := by
      by_contra hn
      exact hx ⟨hhigh.le,hn⟩
    obtain ⟨D⟩ := original_regular_tail_push R n
    have hend := (original_closed_component_compact_iff_hull_endpoint R n D x hhigh.le).mp hcompact
    have htraj := original_push_mem_complement_component R n D x hhigh 1
    exact (filledHull_constant_on_component htraj).mp hend

/-- The closure of the actual retained complement lies in the genuine
compact filled hull. This does not assert compactness of the complement. -/
theorem closure_retained_compl_subset_filledHull :
    closure ((retainedSet R n)ᶜ) ⊆ filledHull (R.exhaustion n) := by
  exact closure_minimal (retained_compl_subset_filledHull R n)
    (original_filledHull_isCompact R (R.exhaustion.isCompact n)).isClosed

/-- The deleted region is relatively compact in the SAME actual W. -/
theorem isCompact_closure_retained_compl :
    IsCompact (closure ((retainedSet R n)ᶜ)) :=
  (original_filledHull_isCompact R (R.exhaustion.isCompact n)).of_isClosed_subset
    isClosed_closure (closure_retained_compl_subset_filledHull R n)

/-- The literal retained tail is genuinely nonempty: otherwise its
relatively compact complement would make the actual W compact. -/
theorem retainedSet_nonempty : (retainedSet R n).Nonempty := by
  classical
  by_contra hn
  have he : retainedSet R n=∅ := not_nonempty_iff_eq_empty.mp hn
  apply original_noncompact_univ R
  simpa only [he,compl_empty,closure_univ] using isCompact_closure_retained_compl R n

end Poincare4D.ActualClosedTailCompactRegion
