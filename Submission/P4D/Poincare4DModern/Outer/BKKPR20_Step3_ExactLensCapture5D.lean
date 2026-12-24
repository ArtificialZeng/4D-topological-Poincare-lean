import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact local capture of two actual spherical sheets by shrinking the
parabolic Whitney collar. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- With a relative open parameterization of a closed sheet, removing any
open parameter patch leaves a closed ambient set. -/
theorem step3_isClosed_sheet_diff_open_patch
    {M : Type*} [TopologicalSpace M] {S : Set M} (hS : IsClosed S)
    (a : Euc 2 → M) (ha : Set.range a ⊆ S)
    (he : Topology.IsOpenEmbedding (fun u => (⟨a u, ha ⟨u,rfl⟩⟩ : S)))
    (U : Set (Euc 2)) (hU : IsOpen U) : IsClosed (S \ a '' U) := by
  let e : Euc 2 → S := fun u => ⟨a u,ha ⟨u,rfl⟩⟩
  have ho : IsOpen (e '' U) := he.isOpenMap U hU
  have hcl : IsClosed ((e '' U)ᶜ : Set S) := ho.isClosed_compl
  have hEq : Subtype.val '' ((e '' U)ᶜ : Set S) = S \ a '' U := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y.2,?_⟩
      rintro ⟨u,hu,hue⟩
      exact hy ⟨u,hu,Subtype.ext hue⟩
    · rintro ⟨hx,hnot⟩
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      rintro ⟨u,hu,hue⟩
      exact hnot ⟨u,hu,congrArg Subtype.val hue⟩
  rw [← hEq]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ hcl

section Lens

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- A thin constructed collar can be shrunk to exclude every unwanted
intersection with either embedded original sheet. The strip match on an
open parameter neighborhood is enough, because the bad parts of the
closed spheres are closed in the ambient manifold. -/
theorem exists_step3_exact_lensCapture
    {A B : Set M} {a b : Euc 2 → M}
    (hA : IsClosed A) (hB : IsClosed B)
    (ha : Set.range a ⊆ A) (hb : Set.range b ⊆ B)
    (haopen : Topology.IsOpenEmbedding (fun u => (⟨a u,ha ⟨u,rfl⟩⟩ : A)))
    (hbopen : Topology.IsOpenEmbedding (fun u => (⟨b u,hb ⟨u,rfl⟩⟩ : B)))
    {ρ : ℝ} (hρ : 0 < ρ) {Φ : Euc4 → M}
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ
      (Metric.thickening ρ parabLensBdry4D))
    (hinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = a (WithLp.toLp 2 ![s,t]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = b (WithLp.toLp 2 ![t,s]))
    (hboundaryA : ∀ z ∈ parabLensBdry4D, Φ z ∈ A →
      ∃ s : ℝ, |s| ≤ 1 ∧ Φ z = a (WithLp.toLp 2 ![s,(0:ℝ)]))
    (hboundaryB : ∀ z ∈ parabLensBdry4D, Φ z ∈ B →
      ∃ s : ℝ, |s| ≤ 1 ∧ Φ z = b (WithLp.toLp 2 ![(0:ℝ),s])) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D, Φ z ∈ A → z ∈ Set.range parabSheetF) ∧
      (∀ z ∈ Metric.thickening ρ' parabLensBdry4D, Φ z ∈ B → z ∈ Set.range parabSheetG) := by
  let AF : Set (Euc 2) := {p | |p 0| < 1+ρ/4 ∧ |p 1| < ρ/4} ∩
    parabSheetF ⁻¹' Metric.thickening ρ parabLensBdry4D
  let AG : Set (Euc 2) := {p | |p 1| < 1+ρ/4 ∧ |p 0| < ρ/4} ∩
    parabSheetG ⁻¹' Metric.thickening ρ parabLensBdry4D
  have hAFo : IsOpen AF :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const)).inter
      (Metric.isOpen_thickening.preimage parabSheetF_contDiff.continuous)
  have hAGo : IsOpen AG :=
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.abs continuous_const)).inter
      (Metric.isOpen_thickening.preimage parabSheetG_contDiff.continuous)
  let badA := A \ a '' AF
  let badB := B \ b '' AG
  have hbadA : IsClosed badA := step3_isClosed_sheet_diff_open_patch hA a ha haopen AF hAFo
  have hbadB : IsClosed badB := step3_isClosed_sheet_diff_open_patch hB b hb hbopen AG hAGo
  let O := Metric.thickening ρ parabLensBdry4D ∩ Φ ⁻¹' (badA ∪ badB)ᶜ
  have hO : IsOpen O := hsm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening
    (hbadA.union hbadB).isOpen_compl
  have hbdry : parabLensBdry4D ⊆ O := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hρ _ hz,?_⟩
    rintro (hA' | hB')
    · obtain ⟨s,hs,he⟩ := hboundaryA z hz hA'.1
      apply hA'.2
      have hmem : (WithLp.toLp 2 ![s,(0:ℝ)] : Euc 2) ∈ AF := by
        refine ⟨⟨by change |s| < _; linarith,
          by change |(0:ℝ)| < _; rw [abs_zero]; positivity⟩,
          Metric.self_subset_thickening hρ parabLensBdry4D ?_⟩
        exact ⟨rfl,rfl,hs,Or.inl rfl⟩
      exact ⟨_, hmem, he.symm⟩
    · obtain ⟨s,hs,he⟩ := hboundaryB z hz hB'.1
      apply hB'.2
      have hmem : (WithLp.toLp 2 ![(0:ℝ),s] : Euc 2) ∈ AG := by
        refine ⟨⟨by change |s| < _; linarith,
          by change |(0:ℝ)| < _; rw [abs_zero]; positivity⟩,
          Metric.self_subset_thickening hρ parabLensBdry4D ?_⟩
        exact ⟨rfl,rfl,hs,Or.inr rfl⟩
      exact ⟨_, hmem, he.symm⟩
  obtain ⟨d,hd,hdO⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hO hbdry
  let ρ' := min ρ d
  have hsub : Metric.thickening ρ' parabLensBdry4D ⊆ O :=
    (Metric.thickening_mono (min_le_right ρ d) _).trans hdO
  refine ⟨ρ',lt_min hρ hd,min_le_left _ _,?_,?_⟩
  · intro z hz hza
    obtain ⟨hzρ,havoid⟩ := hsub hz
    have hm : Φ z ∈ a '' AF := by
      by_contra h
      exact havoid (Or.inl ⟨hza,h⟩)
    obtain ⟨p,hp,hpeq⟩ := hm
    have hpEq : (WithLp.toLp 2 ![p 0,p 1] : Euc 2) = p := by
      ext i; fin_cases i <;> rfl
    have hmatch := hF (p 0) (p 1) hp.1.1.le hp.1.2
    rw [hpEq] at hmatch
    exact ⟨p,hinj hp.2 hzρ (hmatch.trans hpeq)⟩
  · intro z hz hzb
    obtain ⟨hzρ,havoid⟩ := hsub hz
    have hm : Φ z ∈ b '' AG := by
      by_contra h
      exact havoid (Or.inr ⟨hzb,h⟩)
    obtain ⟨p,hp,hpeq⟩ := hm
    have hpEq : (WithLp.toLp 2 ![p 0,p 1] : Euc 2) = p := by
      ext i; fin_cases i <;> rfl
    have hmatch := hG (p 0) (p 1) hp.1.1.le hp.1.2
    rw [hpEq] at hmatch
    exact ⟨p,hinj hp.2 hzρ (hmatch.trans hpeq)⟩

end Lens
#print axioms step3_isClosed_sheet_diff_open_patch
#print axioms exists_step3_exact_lensCapture

end Poincare4DModern.Outer
