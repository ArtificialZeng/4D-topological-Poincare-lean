import ARCTransportStatements
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {A : ArcRequest X}

/-- Inverses are actual chart moves, with the same compact support. -/
def ChartMove.symm (m : ChartMove A) : ChartMove A where
  dim := m.dim
  chart := m.chart
  euclidean := m.euclidean.symm
  smooth := m.smooth_symm
  smooth_symm := m.smooth
  local_support := by
    obtain ⟨K,hK,hKt,hout⟩ := m.local_support
    refine ⟨K,hK,hKt,?_⟩
    intro z hz
    apply m.euclidean.injective
    rw [m.euclidean.apply_symm_apply, hout z hz]
  homeo := m.homeo.symm
  conjugate := m.conjugate_symm
  conjugate_symm := m.conjugate
  support_set := m.support_set
  compact_support := m.compact_support
  support_inside := m.support_inside
  outside := by
    intro z hz
    apply m.homeo.injective
    rw [m.homeo.apply_symm_apply, m.outside z hz]
  curve_smooth := m.curve_smooth_symm
  curve_smooth_symm := m.curve_smooth
  curve_immersion := m.curve_immersion_symm
  curve_immersion_symm := m.curve_immersion

theorem ChartMove.preserves_exterior (m : ChartMove A) : MapsTo m.homeo (exterior A) (exterior A) := by
  intro z hz
  by_contra h
  have hn : m.homeo z ∉ m.support_set := fun hK => h (m.support_inside hK).2
  have hh := m.homeo.injective (m.outside (m.homeo z) hn)
  exact h (hh.symm ▸ hz)

@[simp] theorem composite_nil (x : St A) : composite ([] : List (ChartMove A)) x = x := rfl
@[simp] theorem composite_cons (m : ChartMove A) (ms : List (ChartMove A)) (x : St A) :
    composite (m::ms) x = composite ms (m.homeo x) := rfl

theorem composite_append_apply (ms ns : List (ChartMove A)) (x : St A) :
    composite (ms++ns) x = composite ns (composite ms x) := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => exact ih (m.homeo x)

theorem composite_preserves_exterior (ms : List (ChartMove A)) :
    MapsTo (composite ms) (exterior A) (exterior A) := by
  induction ms with
  | nil => exact fun _ hx => hx
  | cons m ms ih => exact fun _ hx => ih (m.preserves_exterior hx)

theorem composite_smooth (ms : List (ChartMove A)) (c : Disk 1 → St A)
    (hc : ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient c)) :
    ContMDiff 𝓘(ℝ,Disk 1) nativeModel ∞ (ambient (composite ms ∘ c)) := by
  induction ms generalizing c with
  | nil => exact hc
  | cons m ms ih => exact ih (m.homeo ∘ c) (m.curve_smooth c hc)

theorem composite_immersion (ms : List (ChartMove A)) (c : Disk 1 → St A) (t : Disk 1)
    (hc : Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient c) t)) :
    Injective (mfderiv 𝓘(ℝ,Disk 1) nativeModel (ambient (composite ms ∘ c)) t) := by
  induction ms generalizing c with
  | nil => exact hc
  | cons m ms ih => exact ih (m.homeo ∘ c) (m.curve_immersion c t hc)

theorem composite_injOn (ms : List (ChartMove A)) (c : Disk 1 → St A)
    {S : Set (Disk 1)} (hc : InjOn c S) : InjOn (composite ms ∘ c) S :=
  (composite ms).injective.comp_injOn hc

/-- Finite moves are supported in a compact subset of the exterior. -/
theorem composite_compact_support (ms : List (ChartMove A)) :
    ∃ K : Set (St A), IsCompact K ∧ K ⊆ exterior A ∧
      ∀ z, z ∉ K → composite ms z = z := by
  induction ms with
  | nil => exact ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨K,hK,hKO,hout⟩ := ih
    refine ⟨m.support_set ∪ K, m.compact_support.union hK, ?_, ?_⟩
    · intro z hz
      exact hz.elim (fun hm => (m.support_inside hm).2) (fun hk => hKO hk)
    · intro z hz
      rw [composite_cons, m.outside z (fun hm => hz (Or.inl hm))]
      exact hout z (fun hk => hz (Or.inr hk))

/-- In particular every endpoint outside the exterior has an identity neighbourhood. -/
theorem composite_fixes_near (ms : List (ChartMove A)) (x : St A) (hx : x ∉ exterior A) :
    (composite ms : St A → St A) =ᶠ[nhds x] id := by
  obtain ⟨K,hK,hKO,hout⟩ := composite_compact_support ms
  have hxn : x ∉ K := fun h => hx (hKO h)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxn] with z hz
  exact hout z hz
end Poincare4D.H1.Handle.H1I2.ARCTransport
