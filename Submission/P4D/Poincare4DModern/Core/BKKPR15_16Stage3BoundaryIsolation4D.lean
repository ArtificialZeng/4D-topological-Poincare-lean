import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3FramedWhitneyCarriers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Isolation of the compact Whitney boundary neighborhoods after the
Whitney cores are chosen. Their interiors may meet each other, but no
other Whitney core may meet a chosen boundary curve. This lemma reserves
positive-width clean collar neighborhoods and thins the normal Whitney
carriers there, without changing any Whitney core. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Isolation

variable {M : Type*} [MetricSpace M] {κ : Type*}

/-- Starting from locally finite pairwise disjoint neighborhoods of
the boundary curves, shrink them simultaneously to avoid every other
compact Whitney core. The original control bounds are preserved by
containment, and local finiteness is preserved. -/
theorem stage3_exists_isolated_boundary_neighborhoods
    {B N W : κ → Set M}
    (hB : ∀ k, IsCompact (B k)) (hN : ∀ k, IsCompact (N k))
    (hB_sub : ∀ k, B k ⊆ interior (N k))
    (hN_pw : Pairwise (Disjoint on N)) (hN_lf : LocallyFinite N)
    (hW : ∀ k, IsCompact (W k)) (hW_lf : LocallyFinite W)
    (hB_W : ∀ k l, k ≠ l → Disjoint (B k) (W l)) :
    ∃ N' : κ → Set M,
      (∀ k, IsCompact (N' k)) ∧
      (∀ k, B k ⊆ interior (N' k)) ∧
      (∀ k, N' k ⊆ interior (N k)) ∧
      Pairwise (Disjoint on N') ∧ LocallyFinite N' ∧
      (∀ k l, k ≠ l → Disjoint (N' k) (W l)) := by
  classical
  let F (k : κ) : Set M := ⋃ l : {l : κ // l ≠ k}, W l.1
  have hFcl (k : κ) : IsClosed (F k) := by
    exact (hW_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : κ // l ≠ k} => (hW l.1).isClosed)
  have hBopen (k : κ) : B k ⊆ interior (N k) ∩ (F k)ᶜ := by
    intro x hx
    refine ⟨hB_sub k hx,?_⟩
    intro h
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
    exact Set.disjoint_left.mp (hB_W k l.1 l.2.symm) hx hl
  choose a ha hsub using (fun k => (hB k).exists_cthickening_subset_open
    (isOpen_interior.inter (hFcl k).isOpen_compl) (hBopen k))
  let N' (k : κ) : Set M := Metric.cthickening (a k) (B k)
  have hN'_sub (k : κ) : N' k ⊆ interior (N k) := (hsub k).trans Set.inter_subset_left
  refine ⟨N', ?_, ?_, hN'_sub, ?_, ?_, ?_⟩
  · intro k
    exact (hN k).of_isClosed_subset Metric.isClosed_cthickening ((hN'_sub k).trans interior_subset)
  · intro k
    refine (Metric.self_subset_thickening (ha k) (B k)).trans ?_
    exact interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening
  · intro k l hne
    exact (hN_pw hne).mono ((hN'_sub k).trans interior_subset) ((hN'_sub l).trans interior_subset)
  · exact hN_lf.subset (fun k => (hN'_sub k).trans interior_subset)
  · intro k l hne
    apply Set.disjoint_left.mpr
    intro x hxN hxW
    exact (hsub k hxN).2 (Set.mem_iUnion.mpr ⟨⟨l,hne.symm⟩,hxW⟩)

end Isolation

section Thickness

variable {M : Type*} [MetricSpace M] {d : ℕ} {κ : Type*}

/-- Uniformly thicken each compact parameter carrier within its given
smooth domain, while avoiding the entire locally finite collection of
other boundary neighborhoods. The core image stays unchanged. This
applies to the model Whitney lens and its full normal map. -/
theorem stage3_exists_relative_carrier_thickness
    {L : Set (Euc d)} (hL : IsCompact L)
    {N : κ → Set M}
    (hN : ∀ k, IsCompact (N k)) (hNlf : LocallyFinite N)
    (Φ : κ → Euc d → M) (a : κ → ℝ) (ha : ∀ k, 0 < a k)
    (hΦ : ∀ k, ContinuousOn (Φ k) (Metric.thickening (a k) L))
    (hdisj : ∀ k l, k ≠ l → Disjoint (Φ k '' L) (N l)) :
    ∃ τ : κ → ℝ,
      (∀ k, 0 < τ k) ∧ (∀ k, τ k < a k) ∧
      (∀ k, IsCompact (Φ k '' Metric.cthickening (τ k) L)) ∧
      (∀ k, Φ k '' L ⊆ Φ k '' Metric.cthickening (τ k) L) ∧
      (∀ k l, k ≠ l → Disjoint (Φ k '' Metric.cthickening (τ k) L) (N l)) := by
  classical
  let F (k : κ) : Set M := ⋃ l : {l : κ // l ≠ k}, N l.1
  have hFcl (k : κ) : IsClosed (F k) := by
    exact (hNlf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : κ // l ≠ k} => (hN l.1).isClosed)
  let U (k : κ) : Set (Euc d) := Metric.thickening (a k) L ∩ (Φ k) ⁻¹' (F k)ᶜ
  have hUopen (k : κ) : IsOpen (U k) :=
    (hΦ k).isOpen_inter_preimage Metric.isOpen_thickening (hFcl k).isOpen_compl
  have hLU (k : κ) : L ⊆ U k := by
    intro x hx
    refine ⟨Metric.self_subset_thickening (ha k) L hx,?_⟩
    intro hF
    obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hF
    exact Set.disjoint_left.mp (hdisj k l.1 l.2.symm) ⟨x,hx,rfl⟩ hl
  choose b hb hsub using (fun k => hL.exists_cthickening_subset_open (hUopen k) (hLU k))
  let τ (k : κ) : ℝ := min (b k) (a k) / 2
  have hτ (k : κ) : 0 < τ k := by
    dsimp [τ]
    exact half_pos (lt_min (hb k) (ha k))
  have hτa (k : κ) : τ k < a k := by
    dsimp [τ]
    linarith [min_le_right (b k) (a k), ha k]
  have hτb (k : κ) : τ k ≤ b k := by
    dsimp [τ]
    linarith [min_le_left (b k) (a k), hb k]
  have hCsub (k : κ) : Metric.cthickening (τ k) L ⊆ U k :=
    (Metric.cthickening_mono (hτb k) L).trans (hsub k)
  refine ⟨τ,hτ,hτa,?_,?_,?_⟩
  · intro k
    exact hL.cthickening.image_of_continuousOn ((hΦ k).mono ((hCsub k).trans Set.inter_subset_left))
  · intro k
    exact Set.image_mono (Metric.self_subset_cthickening _)
  · intro k l hne
    apply Set.disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hx
    exact (hCsub k hz).2 (Set.mem_iUnion.mpr ⟨⟨l,hne.symm⟩,hx⟩)

end Thickness

#print axioms stage3_exists_isolated_boundary_neighborhoods
#print axioms stage3_exists_relative_carrier_thickness

end Poincare4DModern.Core
