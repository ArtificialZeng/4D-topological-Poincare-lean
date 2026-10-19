import PoincareLib.Topology.CWComplex.Construction.CWCellExtension

/-! Compatible maps on every finite skeleton paste by the actual CW weak topology.
The proof uses the closed characteristic disks and the relative base; it does
not assume continuity of the limit map or a finite-dimensional CW structure. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped Topology

namespace Poincare4D.CWLimitPasting

open _root_.Topology.RelCWComplex

universe u v

theorem exists_limit
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [TopologicalSpace Y]
    (C D : Set X) [_root_.Topology.RelCWComplex C D]
    (F : ∀ n : ℕ, C(↥(skeletonLT C (n : ℕ∞)), Y))
    (hF : ∀ (n : ℕ) (x : ↥(skeletonLT C (n : ℕ∞))),
      F (n + 1) ⟨x.val, skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.property⟩ = F n x) :
    ∃ G : C(C, Y), ∀ (n : ℕ) (x : ↥(skeletonLT C (n : ℕ∞))),
      G ⟨x.val, (skeletonLT C (n : ℕ∞)).subset_complex x.property⟩ = F n x := by
  classical
  have hle (n m : ℕ) (hnm : n ≤ m) :
      ∀ x : ↥(skeletonLT C (n : ℕ∞)),
        F m ⟨x.val, skeletonLT_mono (by exact_mod_cast hnm) x.property⟩ = F n x := by
    induction m, hnm using Nat.le_induction with
    | base => intro x; rfl
    | succ m hnm ih =>
      intro x
      exact (hF m ⟨x.val, skeletonLT_mono (by exact_mod_cast hnm) x.property⟩).trans (ih x)
  have hcover (x : C) : ∃ n : ℕ, x.val ∈ skeletonLT C (n : ℕ∞) := by
    apply Set.mem_iUnion.mp
    rw [iUnion_skeletonLT_eq_complex]
    exact x.property
  choose level hlevel using hcover
  let g (x : C) : Y := F (level x) ⟨x.val, hlevel x⟩
  have hagree (n : ℕ) (x : ↥(skeletonLT C (n : ℕ∞))) :
      g ⟨x.val, (skeletonLT C (n : ℕ∞)).subset_complex x.property⟩ = F n x := by
    let y : C := ⟨x.val, (skeletonLT C (n : ℕ∞)).subset_complex x.property⟩
    let m := max (level y) n
    exact (hle (level y) m (Nat.le_max_left _ _) ⟨y.val, hlevel y⟩).symm.trans
      (hle n m (Nat.le_max_right _ _) x)
  have hg : Continuous g := by
    apply Poincare.Topology.continuous_of_cw_disks C D g
    · intro n j
      have hmap (z : closedBall (0 : Fin n → ℝ) 1) :
          map n j z ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
        change map n j z ∈ (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set X)
        simpa only [ENat.natCast_add, ENat.natCast_one] using
          (closedCell_subset_skeletonLT n j ⟨z, z.property, rfl⟩)
      have hc : Continuous (fun z : closedBall (0 : Fin n → ℝ) 1 =>
          (⟨map n j z, hmap z⟩ : ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞)))) :=
        ((continuousOn n j).domRestrict).subtype_mk _
      exact ((F (n + 1)).continuous.comp hc).congr
        (fun z => (hagree (n + 1) ⟨map n j z, hmap z⟩).symm)
    · have hc : Continuous (fun z : D =>
          (⟨z.val, (skeletonLT C 0).base_subset z.property⟩ : ↥(skeletonLT C 0))) :=
        continuous_subtype_val.subtype_mk _
      exact ((F 0).continuous.comp hc).congr
        (fun z => (hagree 0 ⟨z.val, (skeletonLT C 0).base_subset z.property⟩).symm)
  exact ⟨⟨g, hg⟩, hagree⟩

end Poincare4D.CWLimitPasting
