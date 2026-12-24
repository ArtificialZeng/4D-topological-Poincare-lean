import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.MicrobundlePullback
import Mathlib.Topology.UnitInterval

noncomputable section

/-! Finite interval subdivisions obtained from the actual local microbundle charts. -/

noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing.Microbundle

open Set Topology TopologicalSpace
open scoped ContinuousMap unitInterval

universe u v w u'

variable {E : Type v} [TopologicalSpace E] [Zero E]
  {B : Type u} [TopologicalSpace B] {A : Type u'} [TopologicalSpace A]
  {T : Type w} [TopologicalSpace T]

/-- A chart containing the entire pulled-back section gives a genuine trivial germ. -/
theorem pullback_isTrivial_of_chart (ξ : Microbundle E B T) (f : C(A, B))
    (e : OpenPartialHomeomorph T (B × E))
    (hp : ∀ z ∈ e.source, (e z).1 = ξ.projection z)
    (hs : ∀ a, ξ.sectionMap (f a) ∈ e.source)
    (hz : ∀ a, e (ξ.sectionMap (f a)) = (f a, 0)) :
    (pullback ξ f).IsTrivial := by
  let c := (pullbackChart ξ (trivial E B) f e hp).trans
    (pullbackTrivialHomeomorph f).toOpenPartialHomeomorph
  refine ⟨{ chart := c
            section_mem_source := ?_
            map_section := ?_
            projection_eq := ?_ }⟩
  · intro a
    exact ⟨hs a, mem_univ _⟩
  · intro a
    apply Prod.ext (pullbackChart_first ξ (trivial E B) f e hp _)
    change (pullbackChart ξ (trivial E B) f e hp _).val.2.2 = 0
    rw [pullbackChart_second ξ (trivial E B) f e hp _ (hs a)]
    exact congrArg Prod.snd (hz a)
  · intro z _
    exact pullbackChart_first ξ (trivial E B) f e hp z

/-- The actual inclusion of one closed time-piece over an open base neighbourhood. -/
def intervalPieceInclusion (V : Opens B) (s t : unitInterval) :
    C(V × Icc s t, B × unitInterval) :=
  ⟨fun p ↦ (p.1.val, p.2.val),
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩

/-- Near every base point a microbundle over `B × I` has a finite subdivision into
closed time-pieces whose actual pullbacks are trivial. The subdivision is eventually `1`;
repeated partition points are allowed, including the degenerate final pieces. -/
theorem exists_local_finite_interval_trivializations
    (ξ : Microbundle E (B × unitInterval) T) (b : B) :
    ∃ V : Opens B, b ∈ V ∧ ∃ t : ℕ → unitInterval,
      t 0 = 0 ∧ Monotone t ∧ (∃ N, ∀ n ≥ N, t n = 1) ∧
      ∀ n, (pullback ξ (intervalPieceInclusion V (t n) (t (n + 1)))).IsTrivial := by
  classical
  have hrect (τ : unitInterval) :
      ∃ (V : Opens B) (J : Opens unitInterval)
        (e : OpenPartialHomeomorph T ((B × unitInterval) × E)),
        b ∈ V ∧ τ ∈ J ∧
        (∀ z ∈ e.source, (e z).1 = ξ.projection z) ∧
        (∀ p ∈ (V : Set B) ×ˢ (J : Set unitInterval), ξ.sectionMap p ∈ e.source) ∧
        (∀ p ∈ (V : Set B) ×ˢ (J : Set unitInterval), e (ξ.sectionMap p) = (p, 0)) := by
    obtain ⟨O, e, hO, hs, _, hp, hz, _⟩ := ξ.localChart (b, τ)
    obtain ⟨V, J, hV, hJ, hb, hτ, hsub⟩ := isOpen_prod_iff.mp O.isOpen b τ hO
    exact ⟨⟨V, hV⟩, ⟨J, hJ⟩, e, hb, hτ, hp,
      fun p h ↦ hs p (hsub h), fun p h ↦ hz p (hsub h)⟩
  choose V J e hb hτ hp hs hz using hrect
  have hcover : univ ⊆ ⋃ τ, (J τ : Set unitInterval) := by
    intro τ _
    exact mem_iUnion.mpr ⟨τ, hτ τ⟩
  obtain ⟨s, hcover⟩ := isCompact_univ.elim_finite_subcover
    (fun τ ↦ (J τ : Set unitInterval)) (fun τ ↦ (J τ).isOpen) hcover
  let V₀ : Opens B := ⟨⋂ τ ∈ s, (V τ : Set B),
    isOpen_biInter_finset fun τ _ ↦ (V τ).isOpen⟩
  have hb₀ : b ∈ V₀ := by
    exact mem_iInter.mpr fun τ ↦ mem_iInter.mpr fun _ ↦ hb τ
  have hV₀ (i : s) : (V₀ : Set B) ⊆ V i.val := by
    intro x hx
    exact mem_iInter.mp (mem_iInter.mp hx i.val) i.property
  have hcover' : univ ⊆ ⋃ i : s, (J i.val : Set unitInterval) := by
    intro τ hτ
    obtain ⟨i, hi, hJ⟩ := mem_iUnion₂.mp (hcover hτ)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hJ⟩
  obtain ⟨t, ht0, hmono, hfinal, hpiece⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i : s ↦ (J i.val).isOpen) hcover'
  refine ⟨V₀, hb₀, t, ht0, hmono, hfinal, ?_⟩
  intro n
  obtain ⟨i, hi⟩ := hpiece n
  apply pullback_isTrivial_of_chart ξ _ (e i.val) (hp i.val)
  · intro p
    exact hs i.val _ ⟨hV₀ i p.1.property, hi p.2.property⟩
  · intro p
    exact hz i.val _ ⟨hV₀ i p.1.property, hi p.2.property⟩

end PunctureSmoothing.Microbundle
