import H2FC1TripleR3
import H2FC1SelectionR3
import H2FC1KernelBasisR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Matrix
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle (minusSide sideSet)
open H1.Handle.H1F (anchoredOriginalRealization)
open H1.Handle.I4X
open DifferentialGeometry.Topology

private theorem wall_relative_H3_subsingleton {X : Type} [TopologicalSpace X] (V : Set X)
    (h : ∀ k, Bijective (integralSingularHomologyMap k (singularSubspaceInclusion V))) :
    Subsingleton (integralRelativeHomology 3 V) := by
  have hz (z : integralRelativeHomology 3 V) : z = 0 := by
    have hd : integralRelativeConnecting 2 V z = 0 := by
      apply (h 2).1
      rw [map_zero]
      exact (integralRelative_exact_subspace 2 V).apply_apply_eq_zero z
    obtain ⟨a,rfl⟩ := (integralRelative_exact_relative 2 V z).mp hd
    obtain ⟨b,rfl⟩ := (h 3).2 a
    exact (integralRelative_exact_absolute 3 V).apply_apply_eq_zero b
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

/-- The whole initial pair has zero relative H3. This uses the actual
anchored H1 output and its bottom deformation. -/
theorem c1_initial_tail_H3_subsingleton_R3 (O : AnchoredOutput seed) :
    Subsingleton (integralRelativeHomology 3 (tailLower O.ends.raw 0)) := by
  let V := sideSet U (minusSide 0)
  have hv := wall_relative_H3_subsingleton V
    (c1_wall_map_bijective_R3 (anchoredOriginalRealization seed) (minusSide 0))
  have aux (T : Set (W U)) (hT : T = univ) :
      Subsingleton (integralRelativeHomology 3
        ({x | x.val ∈ frontier T ∪ (T ∩ V)} : Set T)) := by
    subst T
    let A : Set (univ : Set (W U)) := {x | x.val ∈ frontier (univ : Set (W U)) ∪ (univ ∩ V)}
    let e : (univ : Set (W U)) ≃ₜ W U :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x,mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    have he : MapsTo e A V := by intro x hx; simpa [A,e,frontier_univ] using hx
    have he' : MapsTo e.symm V A := by intro x hx; simpa [A,e,frontier_univ] using hx
    let eqv := (integralRelativeHomologyHomeomorphIso 3 e A V he he').toLinearEquiv
    exact eqv.injective.subsingleton
  rw [c1_tailLower_eq_minusBoundary_R3]
  exact aux _ O.ends.raw.zero

/-- Open geometric input. Identify the original compact relative H2 with
the kernel of a finite integer matrix. For example, a relative finite
chain model with no incoming degree-three boundary gives such a map. -/
def C1CompactKernelSupplyR3 (O : AnchoredOutput seed) : Prop :=
  ∀ n, 0 < n → ∃ a b : ℕ, ∃ A : Matrix (Fin a) (Fin b) ℤ,
    Nonempty (integralRelativeHomology 2
      ({x | x.val ∈ sideSet U (minusSide n)} : Set (compactSide (O.ends.raw.tail n)))
      ≃ₗ[ℤ] LinearMap.ker A.mulVecLin)

theorem c1_tail_basis_of_compact_kernel_R3 (O : AnchoredOutput seed)
    (h : C1CompactKernelSupplyR3 O) : C1TailBasisSupplyR3 O := by
  intro n
  by_cases hn : n = 0
  · subst n
    letI := c1_initial_tail_H3_subsingleton_R3 O
    exact ⟨0,⟨(Pi.basisFun ℤ (Fin 0)).map (LinearEquiv.ofSubsingleton _ _)⟩⟩
  · have hp := Nat.pos_of_ne_zero hn
    obtain ⟨_,_,A,⟨e⟩⟩ := h n hp
    obtain ⟨r,⟨b⟩⟩ := finite_matrix_kernel_basis_R3 A
    obtain ⟨t⟩ := c1_tail_H3_equiv_compact_H2_R3 O n hp
    exact ⟨r,⟨b.map (t.trans e).symm⟩⟩

theorem c1_select_windows_of_compact_kernel_R3 (O : AnchoredOutput seed)
    (h : C1CompactKernelSupplyR3 O) :
    ∃ w : Windows O, ∃ G : ∀ i, CarriedBasis w i,
      E1SelectionR2 w ∧ H6ConsecutiveWindows w ∧ C1Target w G :=
  c1_select_windows_of_tail_basis_R3 O (c1_tail_basis_of_compact_kernel_R3 O h)

end Poincare4D.H2F
