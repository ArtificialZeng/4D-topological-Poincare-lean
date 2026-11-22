import B2SStatements

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A seed cannot remove a critical point of the prescribed height on the
frontier of its carrier. Its permitted compact support is strictly interior. -/
theorem not_b2s1_of_base_frontier_critical {Z : RelTriad U} (D : BoundaryData Z)
    {p : W U} (hp : p ∈ Z.carrier) (hi : p ∉ interior Z.carrier)
    (hc : IsCriticalPointAt nativeModel D.base p) : ¬ B2S1 D := by
  rintro ⟨S⟩
  obtain ⟨K, hK, hEq⟩ := S.support
  have hpK : p ∈ Kᶜ := fun h => hi (hK.2 h).1
  have hnhds : Kᶜ ∈ 𝓝 p := hK.1.isClosed.isOpen_compl.mem_nhds hpK
  have hGerm : S.f =ᶠ[𝓝 p] D.base := mem_of_superset hnhds hEq
  have hc' : IsCriticalPointAt nativeModel S.f p := by
    unfold IsCriticalPointAt at hc ⊢
    rw [hGerm.mfderiv_eq]
    exact hc
  exact hi (S.critical_interior p hp hc').1

omit [T2Space P] in
/-- A carrier permitted by the frozen triad interface with no marked faces. -/
def singletonSeedTriad (p : W U) : RelTriad U where
  carrier := {p}
  lower := ∅
  upper := ∅
  side := ∅
  edge := ∅
  boundary := ∅
  compact := isCompact_singleton
  lower_compact := isCompact_empty
  upper_compact := isCompact_empty
  side_compact := isCompact_empty
  lower_in := empty_subset _
  upper_in := empty_subset _
  side_in := empty_subset _
  boundary_eq := by simp
  edge_eq := by simp
  side_chart :=
    { toFun := fun x => False.elim x.property
      invFun := fun x => False.elim x.1.property
      left_inv := fun x => False.elim x.property
      right_inv := fun x => False.elim x.1.property
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  side_lower := fun x => False.elim x.property
  side_upper := fun x => False.elim x.property

omit [T2Space P] in
/-- The empty prescribed open set imposes neither regularity nor tangency
at any carrier point. -/
def singletonSeedBoundary (p : W U) : BoundaryData (singletonSeedTriad p) where
  base := fun _ => 0
  smooth := contMDiff_const
  N := ∅
  open_N := isOpen_empty
  faces_in := empty_subset _
  lower := fun _ h => False.elim h
  upper := fun _ h => False.elim h
  side := fun x => False.elim x.property
  regular := fun _ h => False.elim h.1
  range := fun _ _ => ⟨le_rfl, zero_le_one⟩
  Vref := fun _ => 0
  Vref_smooth := Bundle.contMDiff_zeroSection ℝ (TangentSpace fiveModel)
  Vref_negative := fun _ h => False.elim h.1
  side_tangent := fun _ h => False.elim h.1

theorem not_b2s1_singleton (p : W U) (h : p ∉ interior ({p} : Set (W U))) :
    ¬ B2S1 (singletonSeedBoundary p) := by
  refine not_b2s1_of_base_frontier_critical (singletonSeedBoundary p) (mem_singleton p) h ?_
  change mfderiv nativeModel 𝓘(ℝ,ℝ) (fun _ : W U => (0 : ℝ)) p = 0
  exact mfderiv_const

private abbrev seedOpen : Opens Euclidean4 := ⊤
private def seedBottom (x : Euclidean4) : W seedOpen :=
  ProperCobordism.bottom (seedOpen : Set Euclidean4) x

/-- The frozen B2S1 has a counterexample on a concrete native cylinder. -/
theorem exists_not_b2s1 :
    ∃ (Z : RelTriad seedOpen) (D : BoundaryData Z), ¬ B2S1 D := by
  let p := seedBottom 0
  refine ⟨singletonSeedTriad p, singletonSeedBoundary p, not_b2s1_singleton p ?_⟩
  intro hp
  have he : interior ({p} : Set (W seedOpen)) = {p} :=
    subset_antisymm interior_subset (singleton_subset_iff.mpr hp)
  have ho : IsOpen ({p} : Set (W seedOpen)) := he ▸ isOpen_interior
  have hc : Continuous seedBottom := by
    exact (ProperCobordism.bottom (seedOpen : Set Euclidean4)).continuous
  have hi : Injective seedBottom := by
    intro x y hxy
    exact congrArg (fun z : W seedOpen => z.val.1) hxy
  have he' : seedBottom ⁻¹' ({p} : Set (W seedOpen)) = {(0 : Euclidean4)} := by
    ext x
    change seedBottom x = seedBottom 0 ↔ x = 0
    exact hi.eq_iff
  have ho' := ho.preimage hc
  rw [he'] at ho'
  exact not_isOpen_singleton 0 ho'

end Poincare4D.B2S
