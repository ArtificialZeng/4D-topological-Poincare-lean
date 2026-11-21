import H2FC1CompactExcisionR3
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H1.Handle (minusSide sideSet)
open H1.Handle.I4X
open DifferentialGeometry.Topology

section Triple

variable {X : Type} [TopologicalSpace X] {V B : Set X}

private theorem wall_composite_bijective (hV : V ⊆ B)
    (wall : ∀ d, Bijective (integralSingularHomologyMap d (singularSubspaceInclusion V)))
    (d : ℕ) :
    Bijective ((integralSingularHomologyMap d (singularSubspaceInclusion B)).comp
      (integralSingularHomologyMap d (singularSubspaceInclusion (Subtype.val ⁻¹' V : Set B)))) := by
  let e := homeomorphPreimageVal hV
  have he : (singularSubspaceInclusion B).comp
      (singularSubspaceInclusion (Subtype.val ⁻¹' V : Set B)) =
      (singularSubspaceInclusion V).comp e.toHomotopyEquiv.toFun := by
    ext x
    rfl
  rw [← integralSingularHomologyMap_comp,he,integralSingularHomologyMap_comp]
  exact (wall d).comp (integralSingularHomologyHomotopyEquiv d e.toHomotopyEquiv).bijective

/-- The triple map is the original connecting map followed by the original
relative quotient. If the outer wall is homotopy-equivalent to the ambient
space, the two pair exact sequences show that this map is bijective. -/
theorem c1_triple_connecting_bijective_R3 (hV : V ⊆ B)
    (wall : ∀ d, Bijective (integralSingularHomologyMap d (singularSubspaceInclusion V)))
    (m : ℕ) :
    Bijective ((integralAbsoluteToRelative (m+1) (Subtype.val ⁻¹' V : Set B)).comp
      (integralRelativeConnecting (m+1) B)) := by
  let n := m+1
  let D : Set B := Subtype.val ⁻¹' V
  let j (d : ℕ) := integralSingularHomologyMap d (singularSubspaceInclusion B)
  let l (d : ℕ) := integralSingularHomologyMap d (singularSubspaceInclusion D)
  let δ := integralRelativeConnecting n B
  let q := integralAbsoluteToRelative n D
  have hinj (d : ℕ) : Injective (l d) := by
    intro x y eq
    apply (wall_composite_bijective hV wall d).1
    exact congrArg (j d) eq
  have hsurj (d : ℕ) : Surjective (j d) := by
    intro y
    obtain ⟨x,hx⟩ := (wall_composite_bijective hV wall d).2 y
    exact ⟨l d x,hx⟩
  have hδ : Injective δ := by
    apply (injective_iff_map_eq_zero δ).2
    intro y hy
    obtain ⟨a,ha⟩ := (integralRelative_exact_relative n B y).mp hy
    obtain ⟨b,rfl⟩ := hsurj (n+1) a
    rw [← ha]
    exact (integralRelative_exact_absolute (n+1) B).apply_apply_eq_zero b
  have hjδ (y : integralRelativeHomology (n+1) B) : j n (δ y) = 0 :=
    (integralRelative_exact_subspace n B).apply_apply_eq_zero y
  constructor
  · apply (injective_iff_map_eq_zero (q.comp δ)).2
    intro y hy
    change q (δ y) = 0 at hy
    obtain ⟨x,hx⟩ := (integralRelative_exact_absolute n D (δ y)).mp hy
    have hzero : x = 0 := by
      apply (wall_composite_bijective hV wall n).1
      change j n (l n x) = j n (l n 0)
      simp only [map_zero]
      rw [hx]
      exact hjδ y
    apply hδ
    rw [← hx,hzero,map_zero,map_zero]
  · intro y
    have hδy : integralRelativeConnecting m D y = 0 := by
      apply hinj m
      rw [map_zero]
      exact (integralRelative_exact_subspace m D).apply_apply_eq_zero y
    obtain ⟨z,hz⟩ := (integralRelative_exact_relative m D y).mp hδy
    obtain ⟨x,hx⟩ := (wall_composite_bijective hV wall n).2 (j n z)
    have hker : j n (z - l n x) = 0 := by
      rw [map_sub]
      change j n z - j n (l n x) = 0
      rw [show j n (l n x) = j n z from hx,sub_self]
    obtain ⟨u,hu⟩ := (integralRelative_exact_subspace n B (z-l n x)).mp hker
    refine ⟨u,?_⟩
    change q (δ u) = y
    rw [hu,map_sub]
    have hwall : q (l n x) = 0 :=
      (integralRelative_exact_absolute n D).apply_apply_eq_zero x
    rw [hwall,sub_zero]
    exact hz

private def rangeWallEquiv {V Y : Type} [TopologicalSpace V] [TopologicalSpace Y]
    (e : C(V,Y)) (r : C(Y,V)) (hr : r.comp e = ContinuousMap.id V)
    (H : (ContinuousMap.id Y).Homotopy (e.comp r)) : range e ≃ₕ Y where
  toFun := singularSubspaceInclusion (range e)
  invFun := ⟨fun y => ⟨e (r y),mem_range_self _⟩,
    (e.continuous.comp r.continuous).subtype_mk _⟩
  left_inv := ⟨{
    toFun := Prod.snd
    continuous_toFun := continuous_snd
    map_zero_left := by
      intro y
      apply Subtype.ext
      obtain ⟨v,hv⟩ := y.property
      change y.val = e (r y.val)
      rw [← hv]
      exact (congrArg e (DFunLike.congr_fun hr v)).symm
    map_one_left := fun _ => rfl }⟩
  right_inv := ⟨H.symm⟩

end Triple

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

theorem c1_wall_map_bijective_R3 (R : OriginalRealization U) (s : H1.Handle.Side) (k : ℕ) :
    Bijective (integralSingularHomologyMap k (singularSubspaceInclusion (sideSet U s))) := by
  cases s with
  | bottom =>
    exact (integralSingularHomologyHomotopyEquiv k
      (rangeWallEquiv (bottom (U : Set P)) R.bottom_retraction
        R.bottom_retracts R.bottom_deformation.toHomotopy)).bijective
  | top =>
    exact (integralSingularHomologyHomotopyEquiv k
      (rangeWallEquiv (top (U : Set P)) R.top_retraction
        R.top_retracts R.top_deformation.toHomotopy)).bijective

/-- The two actual closed-pair excisions and the triple map give the
degree-three tail group as the degree-two compact-side relative group. -/
theorem c1_tail_H3_equiv_compact_H2_R3 (O : AnchoredOutput seed) (n : ℕ) (hn : 0 < n) :
    Nonempty (integralRelativeHomology 3 (tailLower O.ends.raw n) ≃ₗ[ℤ]
      integralRelativeHomology 2
        ({x | x.val ∈ sideSet U (minusSide n)} : Set (compactSide (O.ends.raw.tail n)))) := by
  let X := O.ends.raw.tail n
  let V := sideSet U (minusSide n)
  let B := ambientBase n X
  obtain ⟨h,hexc⟩ := c1_tail_excision_R3 O 3 n hn
  let outer := LinearEquiv.ofBijective (integralRelativeHomologyMap 3 (singularSubspaceInclusion X) h) hexc
  let tripleMap := (integralAbsoluteToRelative 2 (Subtype.val ⁻¹' V : Set B)).comp
    (integralRelativeConnecting 2 B)
  have htriple : Bijective tripleMap :=
    c1_triple_connecting_bijective_R3 (show V ⊆ B from subset_union_left)
      (c1_wall_map_bijective_R3 (H1.Handle.H1F.anchoredOriginalRealization seed) (minusSide n)) 1
  let triple := LinearEquiv.ofBijective tripleMap htriple
  let inner := LinearEquiv.ofBijective
    (integralRelativeHomologyMap 2 (inc (compactSide X) B subset_union_right) (compactSide_maps n X))
    (c1_compact_excision_R3 O 2 n hn)
  exact ⟨outer.trans (triple.trans inner.symm)⟩

end Poincare4D.H2F
