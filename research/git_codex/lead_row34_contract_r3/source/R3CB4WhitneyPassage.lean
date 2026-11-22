import R3CB4WhitneyDisk
import FiniteWhitneyCancellation

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped BigOperators
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34
open Thm51Rows34.R2 (Plane)
open CoreReembedding.FiniteWhitneyCancellation (BoundaryData)

/-- Perform the weak, possibly singular passage with the accepted boundary
normal data. The conclusion records every target point on the cleared set,
so it tracks incidences on all its sheets outside the sphere patch. -/
theorem weak_passage_exact_incidence {A X : Type*} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace X] {K : Set X} {f : C(A,X)} (D : BoundaryData K f) :
    ∃ (g : C(A,X)) (H : f.Homotopy g) (C : Set A), IsCompact C ∧ C ⊆ range D.patch ∧
      (∀ t x, x ∉ C → H (t,x) = f x) ∧
      ∀ x y, y ∈ K → (g x = y ↔ x ∉ range D.patch ∧ f x = y) := by
  obtain ⟨C,hC,hsub,H,hzero,hfixed,_,hread⟩ := D.exists_move
  let g : C(A,X) := H.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  let h : f.Homotopy g :=
    { toContinuousMap := H.comp
        ⟨fun p => ((p.1 : ℝ),p.2), (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
      map_zero_left := fun x => hzero 0 x le_rfl
      map_one_left := fun _ => rfl }
  refine ⟨g,h,C,hC,hsub,fun t x hx => hfixed t.val x hx,fun x y hy => ⟨?_,?_⟩⟩
  · intro he
    obtain ⟨hx,_⟩ := (hread x).mp (he.symm ▸ hy)
    exact ⟨hx,(hfixed 1 x (fun hc => hx (hsub hc))).symm.trans he⟩
  · rintro ⟨hx,he⟩
    exact (hfixed 1 x (fun hc => hx (hsub hc))).trans he

private theorem card_add_two_le_of_two_omitted {m n : ℕ} (f : Fin m → Fin n)
    (hf : Injective f) {i j : Fin n} (hij : i ≠ j)
    (hi : ∀ k, f k ≠ i) (hj : ∀ k, f k ≠ j) : m + 2 ≤ n := by
  let g : Option (Option (Fin m)) → Fin n
    | none => i
    | some none => j
    | some (some k) => f k
  have hg : Injective g := by
    intro a b h
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b) <;>
      simp only [g] at h <;> first
      | rfl
      | exact (hij h).elim
      | exact (hij h.symm).elim
      | exact (hi _ h).elim
      | exact (hi _ h.symm).elim
      | exact (hj _ h).elim
      | exact (hj _ h.symm).elim
      | simp [hf h]
  simpa [Nat.add_assoc] using Fintype.card_le_of_injective g hg

namespace B4CancellingPair
variable {Q : LevelTree} {E : Row3Geometry Q} {S : B4Configuration E} (P : B4CancellingPair S)
variable (S' : B4Configuration E)

/-- Deleting the two marked parameter pairs and creating no ordered sheet
incidences anywhere lowers the full weight by at least two. The count also
covers repeated physical points with different parameters. -/
theorem weight_add_two_le_of_incidence_deletion
    (hold : ∀ a b x z, S'.dual a x = S'.core b z → S.dual a x = S.core b z)
    (hi : S'.dual P.dualPort (P.intersections.first P.positive) ≠
      S'.core P.corePort (P.intersections.second P.positive))
    (hj : S'.dual P.dualPort (P.intersections.first P.negative) ≠
      S'.core P.corePort (P.intersections.second P.negative)) :
    S'.weight + 2 ≤ S.weight := by
  classical
  let inclusion (a b : PortIndex Q 1) (k : Fin (S'.intersections a b).count) :
      Fin (S.intersections a b).count :=
    ((S.intersections a b).complete _ _ |>.mp
      (hold a b _ _ ((S'.intersections a b).transverse k).incidence)).choose
  have read (a b : PortIndex Q 1) (k : Fin (S'.intersections a b).count) :
      (S.intersections a b).first (inclusion a b k) = (S'.intersections a b).first k ∧
      (S.intersections a b).second (inclusion a b k) = (S'.intersections a b).second k :=
    ((S.intersections a b).complete _ _ |>.mp
      (hold a b _ _ ((S'.intersections a b).transverse k).incidence)).choose_spec.1
  have inj (a b : PortIndex Q 1) : Injective (inclusion a b) := by
    intro k l he
    have h₁ := (read a b k).1.symm.trans (he ▸ (read a b l).1)
    have h₂ := (read a b k).2.symm.trans (he ▸ (read a b l).2)
    obtain ⟨m,_,hu⟩ := ((S'.intersections a b).complete _ _).mp
      ((S'.intersections a b).transverse k).incidence
    exact (hu k ⟨rfl,rfl⟩).trans (hu l ⟨h₁.symm,h₂.symm⟩).symm
  have hcount (a b : PortIndex Q 1) :
      (S'.intersections a b).count ≤ (S.intersections a b).count := by
    simpa using Fintype.card_le_of_injective (inclusion a b) (inj a b)
  have omitted (i : Fin P.intersections.count)
      (h : S'.dual P.dualPort (P.intersections.first i) ≠
        S'.core P.corePort (P.intersections.second i))
      (k : Fin (S'.intersections P.dualPort P.corePort).count) :
      inclusion P.dualPort P.corePort k ≠ i := by
    intro e
    have he := read P.dualPort P.corePort k
    rw [e] at he
    exact h (by rw [he.1,he.2]; exact ((S'.intersections _ _).transverse k).incidence)
  have hactive := card_add_two_le_of_two_omitted _ (inj P.dualPort P.corePort)
    P.distinct (omitted P.positive hi) (omitted P.negative hj)
  have hsum (a : PortIndex Q 1) :
      (∑ b : PortIndex Q 1, (S'.intersections a b).count) ≤
        ∑ b : PortIndex Q 1, (S.intersections a b).count :=
    Finset.sum_le_sum fun b _ => hcount a b
  rw [B4Configuration.weight,B4Configuration.weight]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ P.dualPort),
    ← Finset.sum_erase_add (f := fun a => ∑ b : PortIndex Q 1, (S.intersections a b).count)
      _ (Finset.mem_univ P.dualPort)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ P.corePort),
    ← Finset.sum_erase_add (f := fun b => (S.intersections P.dualPort b).count)
      _ (Finset.mem_univ P.corePort)]
  have hrows := Finset.sum_le_sum (s := Finset.univ.erase P.dualPort) (fun a _ => hsum a)
  have hcols := Finset.sum_le_sum (s := Finset.univ.erase P.corePort)
    (fun b _ => hcount P.dualPort b)
  omega

end B4CancellingPair
end Poincare4D.Row34R3
