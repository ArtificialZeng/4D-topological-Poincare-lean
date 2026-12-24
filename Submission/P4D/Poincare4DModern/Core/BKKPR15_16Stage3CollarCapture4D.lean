import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local collar capture from the actual ambient guiding arcs and the
locally finite original core family. Every core point in a sufficiently
small neighborhood of one Whitney circle is on its two prescribed sheets,
with parameter in the prescribed open neighborhoods of the arcs. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ActualCapture
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

/-- Local finiteness and compactness separate the actual Whitney circle
from *all* other parts of the original sheet family, simultaneously.
The open parameter neighborhoods can be arbitrarily small; no unproved
ambient tubular-neighborhood geometry is needed to obtain this capture. -/
theorem exists_open_collar_capture (k : D.κ)
    {U_F : Set ClosedD2} {U_G : Set SphereS2}
    (hFopen : IsOpen U_F) (hGopen : IsOpen U_G)
    (hFarc : Set.range (D.α k) ⊆ U_F)
    (hGarc : Set.range (D.β k) ⊆ U_G) :
    ∃ V : Set M, IsOpen V ∧ D.image k ⊆ V ∧
      (∀ i (x : ClosedD2), (S.F₁ i).core x ∈ V → i = (D.pair k).disc ∧ x ∈ U_F) ∧
      (∀ i (u : SphereS2), (S.G₁ i).core u ∈ V → i = (D.pair k).sphere ∧ u ∈ U_G) := by
  classical
  let Fbad : ι → Set ClosedD2 := fun i => {x | i ≠ (D.pair k).disc ∨ x ∉ U_F}
  let Gbad : ι → Set SphereS2 := fun i => {x | i ≠ (D.pair k).sphere ∨ x ∉ U_G}
  let A : ι → Set M := fun i => (S.F₁ i).core '' Fbad i ∪ (S.G₁ i).core '' Gbad i
  have hFc (i : ι) : IsClosed (Fbad i) := by
    by_cases hi : i = (D.pair k).disc
    · have heq : Fbad i = U_Fᶜ := by ext x; simp [Fbad,hi]
      rw [heq]; exact hFopen.isClosed_compl
    · simp [Fbad,hi]
  have hGc (i : ι) : IsClosed (Gbad i) := by
    by_cases hi : i = (D.pair k).sphere
    · have heq : Gbad i = U_Gᶜ := by ext x; simp [Gbad,hi]
      rw [heq]; exact hGopen.isClosed_compl
    · simp [Gbad,hi]
  have hA_cpt (i : ι) : IsCompact (A i) :=
    (((hFc i).isCompact).image (S.F₁ i).core.continuous).union
      (((hGc i).isCompact).image (S.G₁ i).core.continuous)
  have hA_lf : LocallyFinite A :=
    S.FG_lf.subset fun i =>
      Set.union_subset_union
        ((Set.image_subset_range _ _).trans (S.F₁ i).range_core_subset)
        ((Set.image_subset_range _ _).trans (S.G₁ i).range_core_subset)
  have hClosed : IsClosed (⋃ i, A i) := hA_lf.isClosed_iUnion (fun i => (hA_cpt i).isClosed)
  refine ⟨(⋃ i, A i)ᶜ,hClosed.isOpen_compl,?_,?_,?_⟩
  · intro q hq hbad
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hbad
    rcases hq with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;>
      rcases hi with ⟨x,hx,heq⟩ | ⟨x,hx,heq⟩
    · have hh := D.discArc_core_hit heq.symm
      have hlabel := congrArg Prod.fst hh
      have hparam : D.α k s = x := congrArg Prod.snd hh
      exact hx.elim (fun h => h hlabel.symm)
        (fun h => h (hparam ▸ hFarc ⟨s,rfl⟩))
    · obtain ⟨b,_,hh⟩ := D.discArc_sphereCore_hit heq.symm
      have hlabel := congrArg Prod.fst hh
      have hparam : (D.pair k).spherePoint b = x := congrArg Prod.snd hh
      exact hx.elim (fun h => h hlabel.symm)
        (fun h => h (hparam ▸ hGarc ⟨endParam b,D.β_end k b⟩))
    · obtain ⟨b,_,hh⟩ := D.sphereArc_discCore_hit heq.symm
      have hlabel := congrArg Prod.fst hh
      have hparam : (D.pair k).discPoint b = x := congrArg Prod.snd hh
      exact hx.elim (fun h => h hlabel.symm)
        (fun h => h (hparam ▸ hFarc ⟨endParam b,D.α_end k b⟩))
    · have hh := D.sphereArc_core_hit heq.symm
      have hlabel := congrArg Prod.fst hh
      have hparam : D.β k s = x := congrArg Prod.snd hh
      exact hx.elim (fun h => h hlabel.symm)
        (fun h => h (hparam ▸ hGarc ⟨s,rfl⟩))
  · intro i x hx
    by_contra h
    push Not at h
    exact hx (Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,by
      change i ≠ (D.pair k).disc ∨ x ∉ U_F
      by_cases hi : i = (D.pair k).disc
      · exact Or.inr (h hi)
      · exact Or.inl hi,rfl⟩⟩)
  · intro i x hx
    by_contra h
    push Not at h
    exact hx (Set.mem_iUnion.mpr ⟨i,Or.inr ⟨x,by
      change i ≠ (D.pair k).sphere ∨ x ∉ U_G
      by_cases hi : i = (D.pair k).sphere
      · exact Or.inr (h hi)
      · exact Or.inl hi,rfl⟩⟩)

end Stage3MixedWhitneyArcs
end ActualCapture

#print axioms Stage3MixedWhitneyArcs.exists_open_collar_capture
end Poincare4DModern.Core
