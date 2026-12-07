import Poincare4DModern.Core.OAI_SwarmSep_AsymBalance4D

/-! Balanced parallel smooth contraction on a finite family of disjoint
height-one contraction packages.  Both the individual control sets and
mutual full-frame disjointness are retained.  The construction of the
disjoint input packages is not part of this theorem. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- Actual balanced parallel contraction, once the stage-and-selected-cap
packages are pairwise disjoint.  The smoothing neighborhoods are chosen
simultaneously, so they do not create new inter-copy intersections. -/
theorem sepFinite_parallelBalancedContractA
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} {n : ℕ}
    (b : Fin n → FramedDiskBoundary M K)
    (S : ∀ i, SmoothModelSurfaceStage4D (b i))
    (A : ∀ i (j : Fin (S i).toThickened.genus), SmoothCap4D ((S i).toThickened.basisA j))
    (hAopen : ∀ i j, Disjoint ((A i j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S i).toThickened.thickening)
    (hApw : ∀ i, Pairwise (fun j l : Fin (S i).toThickened.genus =>
      Disjoint (range (A i j).disc.framing) (range (A i l).disc.framing)))
    (hSign : ∀ i j (x y : ClosedD2), x ≠ y → (A i j).disc.core x = (A i j).disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D (A i j).disc)
        (discCoreMap4D (A i j).disc) x.1 y.1 ≠ 0)
    (hFin : ∀ i j, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      (A i j).disc.core p.1 = (A i j).disc.core p.2}.Finite)
    (hTriple : ∀ i j (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (A i j).disc.core x = (A i j).disc.core y → (A i j).disc.core x ≠ (A i j).disc.core z)
    (U : Fin n → Set M) (hUo : ∀ i, IsOpen (U i))
    (hUK : ∀ i, Disjoint (U i) K)
    (hSub : ∀ i, (S i).toThickened.thickening ∪ (⋃ j, range (A i j).disc.framing) ⊆ U i)
    (hPw : Pairwise (fun i l : Fin n =>
      Disjoint ((S i).toThickened.thickening ∪ (⋃ j, range (A i j).disc.framing))
        ((S l).toThickened.thickening ∪ (⋃ j, range (A l j).disc.framing)))) :
    ∃ (D : ∀ i, SmoothCap4D (b i)) (r_col : Fin n → ℝ),
      (∀ i, r_col i < 1) ∧
      (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ →
        (D i).disc.framing p = (S i).baseMap (handleToEuc4 p)) ∧
      (∀ i, range (D i).disc.framing ⊆ U i) ∧
      Pairwise (fun i l : Fin n => Disjoint (range (D i).disc.framing) (range (D l).disc.framing)) ∧
      (∀ i (x y : ClosedD2), x ≠ y → (D i).disc.core x = (D i).disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D (D i).disc)
          (discCoreMap4D (D i).disc) x.1 y.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (D i).disc.core p.1 = (D i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (D i).disc.core x = (D i).disc.core y → (D i).disc.core x ≠ (D i).disc.core z) ∧
      (∀ i, discSelfInterSignSum orient (D i).disc = 0) := by
  classical
  let L (i : Fin n) := (S i).toThickened.thickening ∪ (⋃ j, range (A i j).disc.framing)
  have hLc (i : Fin n) : IsCompact (L i) := by
    apply (S i).toThickened.isCompact_thickening.union
    exact isCompact_iUnion fun j => isCompact_range (A i j).disc.framing.continuous
  obtain ⟨W,hWo,hLW,_,hWpw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_compact L univ isOpen_univ hLc
      (fun _ => subset_univ _) hPw
  let V (i : Fin n) := U i ∩ W i
  have hVo (i : Fin n) : IsOpen (V i) := (hUo i).inter (hWo i)
  have hLV (i : Fin n) : L i ⊆ V i := fun x hx => ⟨hSub i hx,hLW i hx⟩
  have hVpw : Pairwise (fun i l : Fin n => Disjoint (V i) (V l)) :=
    fun _ _ h => (hWpw h).mono inter_subset_right inter_subset_right
  have htor (i : Fin n) (j : Fin (S i).toThickened.genus) :
      (S i).torusMap j '' modelPuncturedTorus4D ⊆ V i := by
    intro x hx
    apply hLV i
    left
    rw [(S i).thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
  choose D rc hrc hcoll hRange _hOpen hS hF hT hB using fun i =>
    asymmetricContractSurfaceStageA_balanced orient (S i) (A i)
      (hAopen i) (hApw i) (hSign i) (hFin i) (hTriple i)
      (V i) (hVo i) (htor i) ((hUK i).mono_left inter_subset_left)
  have hDV (i : Fin n) : range (D i).disc.framing ⊆ V i :=
    (hRange i).trans (union_subset (hLV i) Subset.rfl)
  exact ⟨D,rc,hrc,hcoll,fun i => (hDV i).trans inter_subset_left,
    fun i l h => (hVpw h).mono (hDV i) (hDV l),hS,hF,hT,hB⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepFinite_parallelBalancedContractA
