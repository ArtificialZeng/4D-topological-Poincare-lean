import H345Joint
import H2FSanityR2

/-! INIT on the actual first B piece. H2 selects the whole pair at index
zero, and the original bottom deformation makes its relative H₃ vanish. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace ContinuousMap
open scoped Manifold ContDiff
namespace Poincare4D.H345

open OriginalCountableMorseDecomposition ProperCobordism Section10Skeleton H2F H2R5
open DifferentialGeometry.Topology


variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

abbrev Whole (U : Opens P) := (Set.univ : Set (W U))

abbrev WholeBottom (U : Opens P) : Set (Whole U) :=
  {x | x.val ∈ range (bottom (U : Set P))}

def wholeBottomEquiv (R : OriginalRealization U) : WholeBottom U ≃ₕ Whole U where
  toFun := singularSubspaceInclusion (WholeBottom U)
  invFun := ⟨fun y => ⟨⟨bottom (U : Set P) (R.bottom_retraction y.val), mem_univ _⟩,
    mem_range_self _⟩, by
      exact (((bottom (U : Set P)).continuous.comp
        (R.bottom_retraction.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  left_inv := ⟨{
    toFun := Prod.snd
    continuous_toFun := continuous_snd
    map_zero_left := by
      intro y
      apply Subtype.ext
      apply Subtype.ext
      change y.val.val = bottom (U : Set P) (R.bottom_retraction y.val.val)
      obtain ⟨p, hp⟩ := y.property
      rw [← hp]
      have h := DFunLike.congr_fun R.bottom_retracts p
      exact congrArg (bottom (U : Set P)) h.symm
    map_one_left := by intro y; rfl }⟩
  right_inv := ⟨{
    toFun := fun z => ⟨R.bottom_deformation.toHomotopy.symm (z.1, z.2.val), mem_univ _⟩
    continuous_toFun := (R.bottom_deformation.toHomotopy.symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := by
      intro y
      apply Subtype.ext
      exact R.bottom_deformation.toHomotopy.symm.map_zero_left y.val
    map_one_left := by
      intro y
      apply Subtype.ext
      exact R.bottom_deformation.toHomotopy.symm.map_one_left y.val }⟩

theorem wholeBottom_relative_subsingleton (R : OriginalRealization U) (n : ℕ) :
    Subsingleton (integralRelativeHomology (n+1) (WholeBottom U)) := by
  let A := WholeBottom U
  have hi : Injective (integralSingularHomologyMap n (singularSubspaceInclusion A)) :=
    (integralSingularHomologyHomotopyEquiv n (wholeBottomEquiv R)).injective
  have hs : Surjective (integralSingularHomologyMap (n+1) (singularSubspaceInclusion A)) :=
    (integralSingularHomologyHomotopyEquiv (n+1) (wholeBottomEquiv R)).surjective
  have hz (z : integralRelativeHomology (n+1) A) : z = 0 := by
    have hd : integralRelativeConnecting n A z = 0 := by
      apply hi
      simpa using (integralRelative_exact_subspace n A).apply_apply_eq_zero z
    obtain ⟨a,rfl⟩ := (integralRelative_exact_relative n A z).mp hd
    obtain ⟨b,rfl⟩ := hs a
    exact (integralRelative_exact_absolute (n+1) A).apply_apply_eq_zero b
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem initialTail_relative_subsingleton {R : OriginalRealization U} (E : ImprovedEnds R) :
    Subsingleton (integralRelativeHomology 3 (tailLower E 0)) := by
  unfold tailLower
  generalize hS : E.tail 0 = S
  rw [E.zero] at hS
  subst S
  simpa [frontier_univ, WholeBottom] using wholeBottom_relative_subsingleton R 2

theorem initLeaf_of_tailIndex_zero {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) (h : B.raw.tailIndex 0 = 0) : InitLeaf B := by
  unfold InitLeaf
  by_contra hn
  let j : Fin (B.core.raw.Bhandles 0).three := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hsub : Subsingleton (integralRelativeHomology 3 (tailLower O.ends.raw (B.raw.tailIndex 0))) := by
    rw [h]
    exact initialTail_relative_subsingleton O.ends.raw
  exact (B.raw.homology_basis 0).ne_zero j (hsub.elim _ _)

theorem initLeaf_of_h2_checks {seed : OriginalRealization U} {O : AnchoredOutput seed}
    {labels : Diagram106Labels} (F : FrameDataR2 O labels) (checked : VerifiedFrameR2 F) :
    InitLeaf (blueprintR2 F checked) :=
  initLeaf_of_tailIndex_zero _ (first_zero_of_e1R2 checked.e1Selection)

end Poincare4D.H345
