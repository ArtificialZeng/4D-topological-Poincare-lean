import H2FC1CompactLiftR3
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {seed : OriginalRealization U} {O : AnchoredOutput seed} {w : Windows O}

def C1ShellAtR3 (O : AnchoredOutput seed) (n m : ℕ) : Set (W U) :=
  O.ends.raw.tail n \ interior (O.ends.raw.tail m)

def C1ShellAtInclusionR3 (O : AnchoredOutput seed) (n m : ℕ) :
    C(C1ShellAtR3 O n m,O.ends.raw.tail n) :=
  inc _ _ sdiff_subset

def C1ShellAtLowerR3 (O : AnchoredOutput seed) (n m : ℕ) : Set (C1ShellAtR3 O n m) :=
  (C1ShellAtInclusionR3 O n m) ⁻¹' tailLower O.ends.raw n

def C1ShellAtMapR3 (O : AnchoredOutput seed) (n m : ℕ) :
    integralRelativeHomology 3 (C1ShellAtLowerR3 O n m) →ₗ[ℤ]
      integralRelativeHomology 3 (tailLower O.ends.raw n) :=
  integralRelativeHomologyMap 3 (C1ShellAtInclusionR3 O n m)
    (show MapsTo (C1ShellAtInclusionR3 O n m) (C1ShellAtLowerR3 O n m)
      (tailLower O.ends.raw n) from fun _ hx => hx)

/-- Cofinality gives actual lifts of a chosen class through every
sufficiently wide shell. The pair map is the frozen literal inclusion. -/
theorem c1_tail_class_eventually_lifts_R3 (O : AnchoredOutput seed) (n : ℕ)
    (a : integralRelativeHomology 3 (tailLower O.ends.raw n)) :
    ∃ M : ℕ, ∀ m, M ≤ m → ∃ c, C1ShellAtMapR3 O n m c = a := by
  let T := O.ends.raw.tail n
  let A := tailLower O.ends.raw n
  obtain ⟨K,hK,hKsupport⟩ := relative_H3_compact_lift_R3 A a
  let L : Set (W U) := Subtype.val '' K
  obtain ⟨M,hM⟩ := O.ends.raw.cofinal L (hK.image continuous_subtype_val)
  have antitoneTail : Antitone O.ends.raw.tail :=
    antitone_nat_of_succ_le (fun i => (O.ends.raw.nested i).trans interior_subset)
  refine ⟨M,?_⟩
  intro m hm
  let B : Set T := {x | x.val ∉ interior (O.ends.raw.tail m)}
  have hKB : K ⊆ B := by
    intro x hx hine
    exact (Set.disjoint_left.mp hM) (mem_image_of_mem Subtype.val hx)
      (antitoneTail hm (interior_subset hine))
  obtain ⟨b,hb⟩ := hKsupport B hKB
  let f : C(B,C1ShellAtR3 O n m) :=
    ⟨fun x => ⟨x.val.val,⟨x.val.property,x.property⟩⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (subspaceIntersection A B) (C1ShellAtLowerR3 O n m) := fun _ hx => hx
  have hg : MapsTo (C1ShellAtInclusionR3 O n m) (C1ShellAtLowerR3 O n m) A := fun _ hx => hx
  refine ⟨integralRelativeHomologyMap 3 f hf b,?_⟩
  change (integralRelativeHomologyMap 3 (C1ShellAtInclusionR3 O n m) hg)
    (integralRelativeHomologyMap 3 f hf b) = a
  rw [← LinearMap.comp_apply,← integralRelativeHomologyMap_comp]
  exact hb

/-- One threshold works for a finite collection of actual tail classes. -/
theorem c1_tail_finite_classes_eventually_lift_R3 (O : AnchoredOutput seed)
    (n r : ℕ) (v : Fin r → integralRelativeHomology 3 (tailLower O.ends.raw n)) :
    ∃ M : ℕ, ∀ m, M ≤ m → ∀ k, ∃ c, C1ShellAtMapR3 O n m c = v k := by
  classical
  choose cutoff hcutoff using fun k => c1_tail_class_eventually_lifts_R3 O n (v k)
  refine ⟨Finset.univ.sup cutoff,?_⟩
  intro m hm k
  exact hcutoff k m ((Finset.le_sup (f := cutoff) (Finset.mem_univ k)).trans hm)

/-- The named supply at the *already selected* middle cuts. The compact
lift theorem supplies the witnesses beyond a finite threshold. Their
placement in the fixed window remains a geometric condition. -/
def C1FixedWindowThresholdSupplyR3 (w : Windows O) (G : ∀ i, CarriedBasis w i) : Prop :=
  ∀ i, ∃ M : ℕ, M ≤ w.middle i ∧
    ∀ m, M ≤ m → ∀ k : Fin (G i).rank,
      ∃ c, C1ShellAtMapR3 O (w.first i) m c = (G i).basis k

theorem c1Target_of_fixed_window_threshold_R3 {G : ∀ i, CarriedBasis w i}
    (h : C1FixedWindowThresholdSupplyR3 w G) : C1Target w G := by
  intro i k
  obtain ⟨M,hi,hM⟩ := h i
  exact hM (w.middle i) hi k

end Poincare4D.H2F
