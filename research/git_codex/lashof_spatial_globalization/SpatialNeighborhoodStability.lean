import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic

/-! Lashof printed p306(5): locally finite chartwise shrinking preserves one
actual open source neighborhood. No manifold smoothing or global extension is
assumed; the exterior-preservation hypothesis must be supplied by the geometry. -/
set_option autoImplicit false
open Set Topology Filter

namespace LashofSpatialGlobalization

variable {M : Type*} [TopologicalSpace M]

/-- A decreasing sequence of open source domains has an open intersection when
each successive loss is confined to a locally finite family of chart carriers. -/
theorem isOpen_iInter_of_locally_finite_shrinking
    (U : ℕ → Set M) (hU : LocallyFinite U)
    (V : ℕ → TopologicalSpace.Opens M)
    (hmono : Antitone (fun n => (V n : Set M)))
    (houtside : ∀ n, (V n : Set M) \ U n ⊆ V (n+1)) :
    IsOpen (⋂ n, (V n : Set M)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨T,hTx,hfin⟩ := hU x
  obtain ⟨N,hN⟩ := hfin.bddAbove
  have hstable : ∀ n, N+1 ≤ n → ∀ y ∈ T, y ∈ V (N+1) → y ∈ V n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ _ hy => hy
    | @succ k hk ih =>
      intro y hyT hyV
      apply houtside k
      refine ⟨ih y hyT hyV,?_⟩
      intro hyU
      have hb : k ≤ N := hN ⟨y,hyU,hyT⟩
      omega
  apply mem_of_superset (inter_mem
    ((V (N+1)).isOpen.mem_nhds (mem_iInter.mp hx (N+1))) hTx)
  intro y hy
  apply mem_iInter.mpr
  intro n
  by_cases hn : n ≤ N+1
  · exact hmono hn hy.1
  · exact hstable n (by omega) y hy.2 hy.1

/-- The common physical neighborhood is actually produced and works for every
stage, hence for all parameters of any stagewise uniform germ agreement. -/
theorem exists_uniform_spatial_neighborhood
    (U : ℕ → Set M) (hU : LocallyFinite U)
    (V : ℕ → TopologicalSpace.Opens M)
    (hmono : Antitone (fun n => (V n : Set M)))
    (houtside : ∀ n, (V n : Set M) \ U n ⊆ V (n+1))
    (X : Set M) (hX : ∀ n, X ⊆ V n) :
    ∃ W : TopologicalSpace.Opens M,
      X ⊆ W ∧ (∀ n, W ≤ V n) ∧ (W : Set M) = ⋂ n, (V n : Set M) := by
  let W : TopologicalSpace.Opens M :=
    ⟨⋂ n, (V n : Set M),isOpen_iInter_of_locally_finite_shrinking U hU V hmono houtside⟩
  exact ⟨W,(fun x hx => mem_iInter.mpr (fun n => hX n hx)),
    (fun n _ hx => mem_iInter.mp hx n),rfl⟩

/-- A nonempty physical example with a genuine loss at the first stage:
V₀=ℝ, Vₙ=ℝ\{0} thereafter, and the protected singleton {1} survives in the
produced common open neighborhood. -/
theorem nontrivial_spatial_shrink_example :
    ∃ W : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ W ∧ (0 : ℝ) ∉ W := by
  let U : ℕ → Set ℝ := fun n => if n = 0 then {0} else ∅
  let V : ℕ → TopologicalSpace.Opens ℝ := fun n =>
    if n = 0 then ⊤ else ⟨({0} : Set ℝ)ᶜ,isClosed_singleton.isOpen_compl⟩
  have hU : LocallyFinite U := by
    intro x
    refine ⟨univ,univ_mem,Set.Finite.subset (Set.finite_singleton 0) ?_⟩
    intro n hn
    by_contra h
    have hn0 : n ≠ 0 := by simpa only [Set.mem_singleton_iff] using h
    simp [U,hn0] at hn
  have hm : Antitone (fun n => (V n : Set ℝ)) := by
    intro a b hab x hx
    by_cases ha : a = 0
    · simp [V,ha]
    · have hb : b ≠ 0 := by omega
      simpa [V,ha,hb] using hx
  have ho : ∀ n, (V n : Set ℝ) \ U n ⊆ V (n+1) := by
    intro n x hx
    have hn : n+1 ≠ 0 := by omega
    by_cases h : n = 0
    · simpa [V,U,h,hn] using hx.2
    · simpa [V,h,hn] using hx.1
  have hX : ∀ n, ({1} : Set ℝ) ⊆ V n := by
    intro n x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    by_cases hn : n = 0 <;> simp [V,hn]
  obtain ⟨W,hW,hWV,_⟩ := exists_uniform_spatial_neighborhood U hU V hm ho {1} hX
  refine ⟨W,hW (by simp),?_⟩
  intro hzero
  have h := hWV 1 hzero
  simp [V] at h

end LashofSpatialGlobalization
