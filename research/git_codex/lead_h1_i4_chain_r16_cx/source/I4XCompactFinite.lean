import I4XTracePush
import H1I2R3SideLocal
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroHomologyMaps
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

theorem h0_finite_of_compact_locallyPathConnected (Z : Type)
    [TopologicalSpace Z] [CompactSpace Z] [LocallyPathConnectedSpace Z] :
    Module.Finite ℤ (integralSingularHomology 0 Z) := by
  classical
  have hcover : (univ : Set Z) ⊆ ⋃ z : Z, connectedComponent z :=
    fun z _ => mem_iUnion.mpr ⟨z, mem_connectedComponent⟩
  obtain ⟨T, hcover'⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Z => connectedComponent z) (fun _ => isOpen_connectedComponent) hcover
  let cls (z : Z) := integralZeroChainClass (integralVertexChain z)
  let G := T.image cls
  let D := Submodule.span ℤ (↑G : Set (integralSingularHomology 0 Z))
  have hcls (z : Z) : cls z ∈ D := by
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hcover' (mem_univ z))
    have hp : Joined w z :=
      (connectedComponent_eq_iff_joined w z).mp (connectedComponent_eq hzw)
    have he : cls w = cls z := integralZeroVertexClass_eq_of_joined hp
    rw [← he]
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
  refine ⟨⟨G, top_unique ?_⟩⟩
  intro a _
  obtain ⟨c, rfl⟩ := integralZeroChainClass_surjective a
  have hspan : Submodule.span ℤ (range (integralSingularChainBasis 0 Z)) ≤
      D.comap integralZeroChainClass := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, rfl⟩
    change integralZeroChainClass (integralSingularChainBasis 0 Z σ) ∈ D
    rw [integralSingularChainBasis_apply, integralSimplexChain_zero_vertex]
    exact hcls _
  rw [(integralSingularChainBasis 0 Z).span_eq] at hspan
  exact hspan (Submodule.mem_top (x := c))

private def sideCutHomeomorph {Z A : Type} [TopologicalSpace Z] [TopologicalSpace A]
    (j : C(A, Z)) (r : C(Z, A)) (hr : r.comp j = ContinuousMap.id A) (K : Set Z) :
    (j ⁻¹' K : Set A) ≃ₜ ({x : K | x.val ∈ range j} : Set K) where
  toFun x := ⟨⟨j x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  invFun y := ⟨r y.val.val, by
    obtain ⟨a, ha⟩ := y.property
    have he : r (j a) = a := DFunLike.congr_fun hr a
    change j (r y.val.val) ∈ K
    rw [← ha, he, ha]
    exact y.val.property⟩
  left_inv x := Subtype.ext (DFunLike.congr_fun hr x.val)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨a, ha⟩ := y.property
    have he : r (j a) = a := DFunLike.congr_fun hr a
    change j (r y.val.val) = y.val.val
    rw [← ha, he]
  continuous_toFun := ((j.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (r.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The compact side has the negative defining function of the same neat tail. -/
def compactSide_neat {X : Set (W U)} (N : NeatFrontier U X) : NeatFrontier U (compactSide X) := by
  have hlevel := neatLevelTarget_holds U X N
  have hi : interior X = {x | N.c < N.ρ x} := by
    apply Subset.antisymm
    · intro x hx
      have hm : x ∈ X := interior_subset hx
      rw [N.eq] at hm
      rcases (show N.c ≤ N.ρ x from hm).lt_or_eq with ht | he
      · exact ht
      · have hf : x ∈ frontier X := by rw [hlevel]; exact he.symm
        exact (hf.2 hx).elim
    · apply interior_maximal _ (isOpen_lt continuous_const N.smooth.continuous)
      intro x hx
      rw [N.eq]
      exact (show N.c < N.ρ x from hx).le
  refine ⟨-N.ρ, -N.c, N.smooth.neg, ?_, ?_, ?_, ?_⟩
  · ext x
    change x ∉ interior X ↔ -N.c ≤ -N.ρ x
    rw [hi]
    change (¬N.c < N.ρ x) ↔ -N.c ≤ -N.ρ x
    simp only [not_lt, neg_le_neg_iff]
  · intro x hx hc
    apply N.regular x (neg_injective hx)
    unfold Morse.IsCriticalPointAt
    apply neg_injective
    rw [neg_zero]
    simp only [Morse.IsCriticalPointAt, mfderiv_neg] at hc
    exact hc
  · intro x hx hc
    apply N.bottom_regular x (neg_injective hx)
    change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (-(fun p : P => N.ρ (bottom (U : Set P) p))) x = 0 at hc
    unfold Morse.IsCriticalPointAt
    apply neg_injective
    rw [neg_zero]
    simp only [mfderiv_neg] at hc
    exact hc
  · intro x hx hc
    apply N.top_regular x (neg_injective hx)
    change mfderiv 𝓘(ℝ, Euclidean4) 𝓘(ℝ) (-(fun p : U => N.ρ (top (U : Set P) p))) x = 0 at hc
    unfold Morse.IsCriticalPointAt
    apply neg_injective
    rw [neg_zero]
    simp only [mfderiv_neg] at hc
    exact hc

theorem compactSide_intersection_h0_finite (R : OriginalRealization U) (s : Side)
    {X : Set (W U)} (N : NeatFrontier U X) (hK : IsCompact (compactSide X)) :
    Module.Finite ℤ (integralSingularHomology 0
      ({x | x.val ∈ sideSet U s} : Set (compactSide X))) := by
  let K := compactSide X
  cases s with
  | bottom =>
    let j := bottom (U : Set P)
    have : CompactSpace (j ⁻¹' K : Set P) := isCompact_iff_compactSpace.mp
      (R.bottom_proper.isCompact_preimage hK)
    have : LocallyPathConnectedSpace (j ⁻¹' K : Set P) :=
      H1I2.bottom_tail_locallyPathConnected R (compactSide_neat N)
    have := h0_finite_of_compact_locallyPathConnected (j ⁻¹' K : Set P)
    let e := sideCutHomeomorph j R.bottom_retraction R.bottom_retracts K
    let l := integralSingularHomologyHomotopyEquiv 0 e.toHomotopyEquiv
    exact Module.Finite.of_surjective l.toLinearMap l.surjective
  | top =>
    let j := top (U : Set P)
    have : CompactSpace (j ⁻¹' K : Set U) := isCompact_iff_compactSpace.mp
      (R.top_proper.isCompact_preimage hK)
    have : LocallyPathConnectedSpace (j ⁻¹' K : Set U) :=
      H1I2.top_tail_locallyPathConnected R (compactSide_neat N)
    have := h0_finite_of_compact_locallyPathConnected (j ⁻¹' K : Set U)
    let e := sideCutHomeomorph j R.top_retraction R.top_retracts K
    let l := integralSingularHomologyHomotopyEquiv 0 e.toHomotopyEquiv
    exact Module.Finite.of_surjective l.toLinearMap l.surjective

def CompactSideAbsoluteFiniteLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    Module.Finite ℤ (integralSingularHomology 1 (compactSide X))

theorem compactPairFinite_of_absolute (R : OriginalRealization U)
    (habs : CompactSideAbsoluteFiniteLeaf R) : CompactPairFiniteLeaf R := by
  intro d m n h X N input
  let V : Set (compactSide X) := {x | x.val ∈ sideSet U (minusSide n)}
  have := habs d m n h X N input
  have : Module.Finite ℤ (integralSingularHomology 0 V) :=
    compactSide_intersection_h0_finite R (minusSide n) N
      (compactSide_compact_of_upper_tail R h input.deep)
  change Module.Finite ℤ (integralRelativeHomology 1 V)
  let f := integralAbsoluteToRelative 1 V
  let δ := integralRelativeConnecting 0 V
  let _ : Module ℤ (LinearMap.range δ) := (LinearMap.range δ).module
  let g := δ.rangeRestrict
  let incl : (LinearMap.range δ) →ₗ[ℤ] (integralSingularHomology 0 V) :=
    (LinearMap.range δ).subtype
  have hinj : Injective incl := fun _ _ e => Subtype.ext e
  have : Module.Finite ℤ (LinearMap.range δ) := Module.Finite.of_injective incl hinj
  have hex : Function.Exact f g := by
    intro x
    change δ.rangeRestrict x = 0 ↔ x ∈ range f
    rw [(integralRelative_exact_relative 0 V x).symm]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  exact Module.Finite.of_exact hex δ.surjective_rangeRestrict

end Poincare4D.H1.Handle.I4X
