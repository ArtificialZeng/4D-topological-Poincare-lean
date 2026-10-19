import Poincare4D.PunctureLocalPrerequisites
import Mathlib.Topology.TietzeExtension

/-! Actual extensions for maps carried by a full Euclidean chart, and local
ambient extensions near each point of a closed domain. These are local
construction lemmas, not an ANE, CW-type, or contractibility assumption. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.TopologicalChartExtension

open Set Topology
open scoped ContinuousMap

universe u v

/-- A map into a single actual full Euclidean chart extends from a closed
set in a normal space, and the entire extension stays in that same chart. -/
theorem exists_extension_in_full_chart
    {n : ℕ} {X : Type u} [TopologicalSpace X]
    {Z : Type v} [TopologicalSpace Z] [NormalSpace Z]
    (φ : EuclideanSpace ℝ (Fin n) → X) (hφ : IsOpenEmbedding φ)
    {A : Set Z} (hA : IsClosed A) (f : C(A, X))
    (hf : ∀ a, f a ∈ range φ) :
    ∃ G : C(Z, X), range G ⊆ range φ ∧ ∀ a : A, G a.val = f a := by
  let : TietzeExtension.{v, 0} (EuclideanSpace ℝ (Fin n)) :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin n => ℝ))
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ range φ := hφ.isEmbedding.toHomeomorph
  let fRange : C(A, range φ) :=
    ⟨fun a => ⟨f a, hf a⟩, f.continuous.subtype_mk _⟩
  let lift : C(A, EuclideanSpace ℝ (Fin n)) :=
    (e.symm : C(_, _)).comp fRange
  obtain ⟨g, hg⟩ := lift.exists_restrict_eq hA
  refine ⟨(⟨φ, hφ.continuous⟩ : C(_, X)).comp g, ?_, ?_⟩
  · rintro x ⟨z, rfl⟩
    exact ⟨g z, rfl⟩
  · intro a
    have hga := congrArg (fun q : C(A, EuclideanSpace ℝ (Fin n)) => q a) hg
    change g a.val = e.symm ⟨f a, hf a⟩ at hga
    change φ (g a.val) = f a
    rw [hga]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨f a, hf a⟩)

/-- The same construction retains the bundled restriction equation. -/
theorem exists_restrict_eq_in_full_chart
    {n : ℕ} {X : Type u} [TopologicalSpace X]
    {Z : Type v} [TopologicalSpace Z] [NormalSpace Z]
    (φ : EuclideanSpace ℝ (Fin n) → X) (hφ : IsOpenEmbedding φ)
    {A : Set Z} (hA : IsClosed A) (f : C(A, X))
    (hf : ∀ a, f a ∈ range φ) :
    ∃ G : C(Z, X), range G ⊆ range φ ∧ G.restrict A = f := by
  obtain ⟨G, hG, he⟩ := exists_extension_in_full_chart φ hφ hA f hf
  exact ⟨G, hG, by ext a; exact he a⟩

/-- Around any point of a closed domain, construct an actual whole-ambient
map agreeing on a closed neighborhood trace. A prescribed target open
neighborhood contains the full range of the extension. -/
theorem exists_local_extension_in_target_neighborhood
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Z : Type v} [TopologicalSpace Z] [NormalSpace Z] [T1Space Z]
    {A : Set Z} (hA : IsClosed A) (f : C(A, X)) (a : A)
    {U : Set X} (hU : IsOpen U) (haU : f a ∈ U) :
    ∃ V : Set Z, IsOpen V ∧ a.val ∈ V ∧
      ∃ φ : EuclideanSpace ℝ (Fin n) → X,
        IsOpenEmbedding φ ∧ φ 0 = f a ∧ range φ ⊆ U ∧
        ∃ G : C(Z, X), range G ⊆ range φ ∧
          ∀ b : A, b.val ∈ closure V → G b.val = f b := by
  obtain ⟨_, _, _, _, _, _, φ, hφ, hφa, hφU, _⟩ :=
    PunctureCWBridge.exists_precompact_contractible_chart_neighborhood
      (n := n) (f a) hU haU
  have hpre : IsOpen (f ⁻¹' range φ) := hφ.isOpen_range.preimage f.continuous
  obtain ⟨O, hOo, hO⟩ := isOpen_induced_iff.mp hpre
  have haO : a.val ∈ O := by
    have h : a ∈ f ⁻¹' range φ := ⟨0, hφa⟩
    rwa [← hO] at h
  obtain ⟨V, hVo, haV, hVO⟩ := normal_exists_closure_subset
    (isClosed_singleton : IsClosed ({a.val} : Set Z)) hOo (singleton_subset_iff.mpr haO)
  let K : Set Z := A ∩ closure V
  have hK : IsClosed K := hA.inter isClosed_closure
  let fK : C(K, X) := f.comp
    ⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hfK (z : K) : fK z ∈ range φ := by
    have hz : (⟨z.val, z.property.1⟩ : A) ∈ Subtype.val ⁻¹' O := hVO z.property.2
    rw [hO] at hz
    exact hz
  obtain ⟨G, hG, he⟩ := exists_extension_in_full_chart φ hφ hK fK hfK
  refine ⟨V, hVo, haV (mem_singleton a.val), φ, hφ, hφa, hφU, G, hG, ?_⟩
  intro b hb
  exact he ⟨b.val, b.property, hb⟩

theorem exists_local_extension
    {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {Z : Type v} [TopologicalSpace Z] [NormalSpace Z] [T1Space Z]
    {A : Set Z} (hA : IsClosed A) (f : C(A, X)) (a : A) :
    ∃ V : Set Z, IsOpen V ∧ a.val ∈ V ∧
      ∃ G : C(Z, X), ∀ b : A, b.val ∈ V → G b.val = f b := by
  obtain ⟨V, hVo, haV, _, _, _, _, G, _, he⟩ :=
    exists_local_extension_in_target_neighborhood (n := n) hA f a isOpen_univ (mem_univ _)
  exact ⟨V, hVo, haV, G, fun b hb => he b (subset_closure hb)⟩

/-- The original benchmark puncture supplies its actual open-subset atlas.
The normality and T1 hypotheses belong only to the extension-test ambient Z. -/
theorem exists_local_extension_to_puncture
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (p : M)
    {Z : Type v} [TopologicalSpace Z] [NormalSpace Z] [T1Space Z]
    {A : Set Z} (hA : IsClosed A) (f : C(A, ({p}ᶜ : Set M))) (a : A) :
    ∃ V : Set Z, IsOpen V ∧ a.val ∈ V ∧
      ∃ G : C(Z, ({p}ᶜ : Set M)), ∀ b : A, b.val ∈ V → G b.val = f b := by
  let := PunctureCWBridge.punctureChartedSpace p
  exact exists_local_extension (n := 4) hA f a

end Poincare4D.TopologicalChartExtension

#print axioms Poincare4D.TopologicalChartExtension.exists_extension_in_full_chart
#print axioms Poincare4D.TopologicalChartExtension.exists_restrict_eq_in_full_chart
#print axioms Poincare4D.TopologicalChartExtension.exists_local_extension_in_target_neighborhood
#print axioms Poincare4D.TopologicalChartExtension.exists_local_extension
#print axioms Poincare4D.TopologicalChartExtension.exists_local_extension_to_puncture
