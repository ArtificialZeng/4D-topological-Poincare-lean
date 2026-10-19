import Poincare4D.CellNeighborhoodBasis
import Poincare4D.CellMoves
import Poincare4D.AvoidanceBaire

/-!
# Avoidance from actual local cell neighborhoods

The local input is `HasClopenCellBasis`: parameterized open Euclidean cells
with compact obstacle trace. Finite chart moves and a finite disjoint small
region cover turn this input into actual small supported homeomorphisms.
The Baire step then handles countably many compact obstacles.
-/

noncomputable section

open Set Metric Topology

namespace Poincare4D.TameAvoidance

open CellMoves HomeomorphismSpace AvoidanceBaire

universe u

section General

variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {A B O U : Set X}

omit [T2Space X] in
/-- Closed subsets inherit the explicit cell-neighborhood input: intersecting
the original compact chart trace with a closed set preserves compactness. -/
theorem hasClopenCellBasis_of_isClosed_subset (hA : HasClopenCellBasis A)
    (hB : IsClosed B) (hBA : B ⊆ A) : HasClopenCellBasis B := by
  intro p hp V hV hpV
  obtain ⟨φ, hφ, hpφ, hφV, hcompact⟩ := hA p (hBA hp) V hV hpV
  refine ⟨φ, hφ, hpφ, hφV, ?_⟩
  have heq : B ∩ range φ = B ∩ (A ∩ range φ) := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, hBA hx.1, hx.2⟩
    · exact fun hx => ⟨hx.1, hx.2.2⟩
  rw [heq]
  exact hcompact.inter_left hB

/-- Finitely many genuine chart moves clear the entire compact obstacle trace
inside an open region. Chart images may overlap; the finite local theorem
preserves all avoidance already achieved outside the current chart. -/
theorem exists_avoidance_in_open_region (hA : HasClopenCellBasis A)
    (hO : IsOpen O) (hAO : IsCompact (A ∩ O)) (hB : IsNowhereDense B) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ O, H x = x) ∧ Disjoint (H '' B) (A ∩ O) := by
  classical
  choose φ hφ hxφ hφO hcompact using fun x : ↥(A ∩ O) =>
    hA x x.property.1 O hO x.property.2
  obtain ⟨s, hcover⟩ := hAO.elim_finite_subcover
    (fun x : ↥(A ∩ O) => range (φ x)) (fun x => (hφ x).isOpen_range) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxφ ⟨x, hx⟩⟩)
  obtain ⟨H, hfix, havoid⟩ := exists_avoidance_of_finset_openEmbeddings
    s φ hφ hcompact hB
  refine ⟨H, ?_, havoid.mono_right ?_⟩
  · intro x hx
    apply hfix
    intro hxin
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp hxin
    exact hx (hφO i hi)
  · exact fun x hx => ⟨hx.1, hcover hx⟩

end General

section CompactMetric

variable {X : Type u} [MetricSpace X] [CompactSpace X]
variable {A B K U : Set X}

/-- A compact obstacle with actual clopen cell neighborhoods can be avoided by
an arbitrarily small supported homeomorphism. The displacement bound does not
accumulate over the number of charts: the final support regions are disjoint. -/
theorem exists_small_compact_avoidance (hA : IsCompact A)
    (hbasis : HasClopenCellBasis A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hB : IsNowhereDense B) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ U, H x = x) ∧ Disjoint (H '' B) A ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  classical
  let : TotallySeparatedSpace A := totallySeparatedSpace_of_hasClopenCellBasis hbasis
  obtain ⟨n, O, hOopen, hcover, hdisj, hdiam, hOU, htrace⟩ :=
    exists_finite_small_disjoint_open_cover hA hU hAU hε
  choose e hefix heavoid using fun i : Fin n =>
    exists_avoidance_in_open_region hbasis (hOopen i) (htrace i) hB
  obtain ⟨H, hHfix, hHavoid, hforward, hinverse⟩ :=
    exists_small_avoidance_of_disjoint_supports Finset.univ O hdisj e hefix
      (fun i _ => heavoid i) hε (by
        intro i _ x hx y hy
        exact (dist_le_diam_of_mem isBounded_of_compactSpace hx hy).trans_lt (hdiam i))
  have hUnion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), O i) = ⋃ i, O i := by simp
  rw [hUnion] at hHfix hHavoid
  have hAUnion : A ⊆ A ∩ ⋃ i, O i := fun x hx => ⟨hx, hcover hx⟩
  refine ⟨H, ?_, hHavoid.mono_right hAUnion, hforward, hinverse⟩
  intro x hx
  apply hHfix
  intro hxin
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxin
  exact hx (hOU i (subset_closure hi))

/-- The geometric construction proves individual density; density is no longer
an additional assumption for compact obstacles with this explicit basis. -/
theorem dense_avoidance_of_compact_basis (hA : IsCompact A)
    (hbasis : HasClopenCellBasis A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hK : IsCompact K) (hKN : IsNowhereDense K) :
    Dense (avoidanceSet U K A) := by
  apply dense_avoidanceSet_of_local_homeomorphs hK hKN
  intro B _ hBN δ hδ
  obtain ⟨H, hfix, havoid, hsmall, -⟩ :=
    exists_small_compact_avoidance hA hbasis hU hAU hBN hδ
  exact ⟨H, hfix, hsmall, havoid⟩

/-- For a countable family of compact obstacles, the proved local cell input
for each member suffices for dense simultaneous avoidance. -/
theorem dense_avoidance_iUnion_of_compact_basis {ι : Type*} [Countable ι]
    (A : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hbasis : ∀ i, HasClopenCellBasis (A i))
    (hU : IsOpen U) (hAU : ∀ i, A i ⊆ U)
    (hK : IsCompact K) (hKN : IsNowhereDense K) :
    Dense (avoidanceSet U K (⋃ i, A i)) := by
  exact dense_avoidanceSet_iUnion A hK hA fun i =>
    dense_avoidance_of_compact_basis (hA i) (hbasis i) hU (hAU i) hK hKN

/-- A sigma-compact obstacle with actual clopen cell neighborhoods has dense
supported avoidance. Each compact member inherits the basis by closedness. -/
theorem dense_avoidance_of_sigmaCompact_basis (hA : IsSigmaCompact A)
    (hbasis : HasClopenCellBasis A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hK : IsCompact K) (hKN : IsNowhereDense K) :
    Dense (avoidanceSet U K A) := by
  obtain ⟨C, hC, hCA⟩ := hA
  have hsub (n : ℕ) : C n ⊆ A := hCA ▸ subset_iUnion C n
  rw [← hCA]
  exact dense_avoidance_iUnion_of_compact_basis C hC
    (fun n => hasClopenCellBasis_of_isClosed_subset hbasis (hC n).isClosed (hsub n))
    hU (fun n => (hsub n).trans hAU) hK hKN

/-- The countable-family version produces an actual homeomorphism with both
forward and inverse displacement below the requested tolerance. -/
theorem exists_small_avoidance_iUnion_of_compact_basis {ι : Type*} [Countable ι]
    (A : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hbasis : ∀ i, HasClopenCellBasis (A i))
    (hU : IsOpen U) (hAU : ∀ i, A i ⊆ U)
    (hK : IsCompact K) (hKN : IsNowhereDense K) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ U, H x = x) ∧ Disjoint (H '' K) (⋃ i, A i) ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  exact exists_small_homeomorph_of_dense
    (dense_avoidance_iUnion_of_compact_basis A hA hbasis hU hAU hK hKN) hε

/-- The sigma-compact avoidance conclusion has no remaining movement or density
hypothesis: the explicit local cell basis supplies the geometric construction. -/
theorem exists_small_avoidance_of_sigmaCompact_basis (hA : IsSigmaCompact A)
    (hbasis : HasClopenCellBasis A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hK : IsCompact K) (hKN : IsNowhereDense K) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X ≃ₜ X,
      (∀ x ∉ U, H x = x) ∧ Disjoint (H '' K) A ∧
      (∀ x, dist (H x) x < ε) ∧ (∀ x, dist (H.symm x) x < ε) := by
  exact exists_small_homeomorph_of_dense
    (dense_avoidance_of_sigmaCompact_basis hA hbasis hU hAU hK hKN) hε

end CompactMetric

end Poincare4D.TameAvoidance
