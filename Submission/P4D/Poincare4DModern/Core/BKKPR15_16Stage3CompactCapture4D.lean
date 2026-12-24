import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePoints4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A compactness estimate for capturing new Whitney intersections in a
prescribed union of open local charts. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter

/-- If the zero-width coincidences of two continuous maps on compact
parameter domains all belong to an open capture region, then the sufficiently
thin-width coincidences do as well. The second scalar coordinate is fixed. -/
theorem stage3_compact_capture
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    {A : Set X} {B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    {f : X → Z} {g : Y → Z} (hf : ContinuousOn f A) (hg : ContinuousOn g B)
    {φ ψ : X → ℝ} (hφ : ContinuousOn φ A) (hψ : ContinuousOn ψ A)
    {U : Set (X × Y)} (hU : IsOpen U)
    (hzero : ∀ x ∈ A, ∀ y ∈ B, φ x = 0 → ψ x = 0 → f x = g y → (x,y) ∈ U) :
    ∃ ε > 0, ∀ x ∈ A, ∀ y ∈ B, |φ x| ≤ ε → ψ x = 0 → f x = g y → (x,y) ∈ U := by
  classical
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let emb : A × B → X × Y := fun p => (p.1.1, p.2.1)
  have hemb : Continuous emb :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  let FF : A × B → Z := fun p => f p.1.1
  let GG : A × B → Z := fun p => g p.2.1
  let Φ : A × B → ℝ := fun p => φ p.1.1
  let Ψ : A × B → ℝ := fun p => ψ p.1.1
  have hFF : Continuous FF := (continuousOn_iff_continuous_restrict.mp hf).comp continuous_fst
  have hGG : Continuous GG := (continuousOn_iff_continuous_restrict.mp hg).comp continuous_snd
  have hΦ : Continuous Φ := (continuousOn_iff_continuous_restrict.mp hφ).comp continuous_fst
  have hΨ : Continuous Ψ := (continuousOn_iff_continuous_restrict.mp hψ).comp continuous_fst
  let D : Set (A × B) := ({p | FF p = GG p} ∩ {p | Ψ p = 0}) ∩ (emb ⁻¹' U)ᶜ
  have hDclosed : IsClosed D :=
    ((isClosed_eq hFF hGG).inter (isClosed_eq hΨ continuous_const)).inter (hU.preimage hemb).isClosed_compl
  have hDcompact : IsCompact D := hDclosed.isCompact
  have hΦpos : ∀ p ∈ D, 0 < |Φ p| := by
    intro p hp
    apply abs_pos.mpr
    intro hz
    exact hp.2 (hzero p.1.1 p.1.2 p.2.1 p.2.2 hz hp.1.2 hp.1.1)
  by_cases hne : D.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hDcompact.exists_isMinOn hne hΦ.abs.continuousOn
    refine ⟨|Φ p| / 2, half_pos (hΦpos p hp), ?_⟩
    intro x hx y hy hε hψz heq
    by_contra hnot
    let q : A × B := (⟨x,hx⟩,⟨y,hy⟩)
    have hq : q ∈ D := ⟨⟨heq,hψz⟩,hnot⟩
    have hle : |Φ p| ≤ |φ x| := hmin hq
    linarith [hΦpos p hp]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy _ hψz heq
    by_contra hnot
    exact hne ⟨(⟨x,hx⟩,⟨y,hy⟩),⟨⟨heq,hψz⟩,hnot⟩⟩

#print axioms stage3_compact_capture
end Poincare4DModern.Core
