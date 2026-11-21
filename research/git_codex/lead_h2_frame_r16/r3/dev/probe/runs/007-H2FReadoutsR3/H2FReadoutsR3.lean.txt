import H2FFrameR3
import H3TargetR4

/-! INIT on the actual first B piece. H2 selects the whole pair at index
zero, and the original bottom deformation makes its relative H₃ vanish. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace ContinuousMap
open scoped Manifold ContDiff
namespace Poincare4D.H2F

open OriginalCountableMorseDecomposition ProperCobordism Section10Skeleton H2R5
open DifferentialGeometry.Topology


variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private abbrev Whole (U : Opens P) := (Set.univ : Set (W U))

private abbrev WholeBottom (U : Opens P) : Set (Whole U) :=
  {x | x.val ∈ range (bottom (U : Set P))}

private def wholeBottomEquiv (R : OriginalRealization U) : WholeBottom U ≃ₕ Whole U where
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

private theorem wholeBottom_relative_subsingleton (R : OriginalRealization U) (n : ℕ) :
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

private theorem initialTail_relative_subsingleton {R : OriginalRealization U} (E : ImprovedEnds R) :
    Subsingleton (integralRelativeHomology 3 (tailLower E 0)) := by
  unfold tailLower
  generalize hS : E.tail 0 = S
  rw [E.zero] at hS
  subst S
  simpa [frontier_univ, WholeBottom] using wholeBottom_relative_subsingleton R 2

private theorem initial_three_zero_of_tailIndex_R3 {R : OriginalRealization U} {O : H1.H1Output R}
    (B : BlueprintR21 O) (h : B.raw.tailIndex 0 = 0) : (B.raw.Bhandles 0).three = 0 := by
  by_contra hn
  let j : Fin (B.core.raw.Bhandles 0).three := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hsub : Subsingleton (integralRelativeHomology 3 (tailLower O.ends.raw (B.raw.tailIndex 0))) := by
    rw [h]
    exact initialTail_relative_subsingleton O.ends.raw
  exact (B.raw.homology_basis 0).ne_zero j (hsub.elim _ _)

variable {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}
  {L : Layout w} {S : SlabLayout L} {push : ∀ i, SlabPushR2 S i}
  {labels : Diagram106Labels}
variable (F : FrameDataR3 L S push labels) (h : VerifiedFrameR3 F)

/-- H345 INIT, ported from the whole-pair argument in H345Init.lean. -/
theorem frame_init_R3 : ((blueprintR3 F h).raw.Bhandles 0).three = 0 :=
  initial_three_zero_of_tailIndex_R3 _ (first_zero_of_e1R2 h.e1Selection)

theorem frame_h3_hypotheses_R3 (hclass : C3TargetR2 (blueprintR3 F h))
    (hmid : middleLevelRegularTarget (blueprintR3 F h)) : H3.Hypotheses (blueprintR3 F h) :=
  ⟨hclass, frame_morseProvenanceR3 F h, hmid, frame_slabConventionR3 F h⟩

theorem frame_B_trace_in_chunk_R3 (i : ℕ) (k : Fin ((blueprintR3 F h).raw.Bhandles i).three) :
    (blueprintR3 F h).BhandleTrace i k ⊆ ((blueprintR3 F h).raw.z i).carrier :=
  trace_in_chunkR21 _ i k

theorem frame_cores_eventually_disjoint_R3 (K : Set (W U)) (hK : IsCompact K) :
    ∃ N, ∀ i, N ≤ i → Disjoint K
      (((blueprintR3 F h).Bexport i).canonical.carrier ∪ ((blueprintR3 F h).Xexport i).canonical.carrier) :=
  (tailProvenanceR3 F h).eventually_disjoint K hK

theorem frame_core_bracket_R3 (i : ℕ) :
    ∃ a b, O.ends.raw.tail ((blueprintR3 F h).raw.tailIndex i) ⊆ O.ends.raw.tail a ∧
      O.ends.raw.tail b ⊆ O.ends.raw.tail ((blueprintR3 F h).raw.tailIndex i) ∧
      ((blueprintR3 F h).Bexport i).canonical.carrier ⊆
        O.ends.raw.tail a \ interior (O.ends.raw.tail b) :=
  inTailTarget5R21.bracket (frame_inTailR3 F h) i

theorem frame_even_Z_physical_faces_R3 (i : ℕ) (hi : i % 2 = 0) :
    let Z := (blueprintR3 F h).raw.z i
    Z.lower ∩ cylinderBoundary U = Z.carrier ∩ bottomFace U ∧
      Z.upper ∩ cylinderBoundary U = Z.carrier ∩ topFace U := by
  have h0 : w.first i % 2 = 0 := (first_parity_of_e1R2 h.e1Selection i).trans hi
  have H := frame_Z_orientation_R3 F h i
  exact ⟨by simpa [Windows.lowerEnd,h0] using H.lower_physical,
    by simpa [Windows.upperEnd,h0] using H.upper_physical⟩

end Poincare4D.H2F
