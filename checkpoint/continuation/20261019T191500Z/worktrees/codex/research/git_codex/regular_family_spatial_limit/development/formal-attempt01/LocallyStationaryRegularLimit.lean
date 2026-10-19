import RegularFamilySpatialGluing
import Mathlib.Topology.LocallyFinite

/-! Actual total-regular limits of locally stationary partial spatial stages.
The spatial stage geometry supplies local uniform stationarity; no global
family, convergence, injectivity or smooth atlas is an input. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily)

namespace LashofSpatialPasting

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q]

/-- Compatible tails on actual spatial neighborhoods yield a global regular
family, preserving the complete tail uniformly in the parameter. -/
theorem exists_of_locally_stationary
    (V : ℕ → TopologicalSpace.Opens M) (f : ∀ n, RegularFamily P (V n) Q)
    (hlocal : ∀ x : M, ∃ (W : TopologicalSpace.Opens M), x ∈ W ∧
      ∃ (N : ℕ) (hWN : W ≤ V N), ∀ n, N ≤ n →
        ∃ hWn : W ≤ V n, ∀ (p : P) (y : W),
          (f n).eval (p,⟨y.val,hWn y.property⟩) =
          (f N).eval (p,⟨y.val,hWN y.property⟩)) :
    ∃ F : RegularFamily P M Q,
      ∀ x : M, ∃ (W : TopologicalSpace.Opens M), x ∈ W ∧
        ∃ N : ℕ, ∀ n, N ≤ n → ∃ hWn : W ≤ V n,
          ∀ (p : P) (y : W), F.eval (p,y.val) =
            (f n).eval (p,⟨y.val,hWn y.property⟩) := by
  classical
  choose W hx N hWN htail using hlocal
  let g : ∀ x : M, RegularFamily P (W x) Q := fun x => restrictOpen (f (N x)) (hWN x)
  have hcompat : ∀ i j (p : P) (x : M) (hi : x ∈ W i) (hj : x ∈ W j),
      (g i).eval (p,⟨x,hi⟩) = (g j).eval (p,⟨x,hj⟩) := by
    intro i j p x hi hj
    obtain ⟨him, ei⟩ := htail i (max (N i) (N j)) (le_max_left _ _)
    obtain ⟨hjm, ej⟩ := htail j (max (N i) (N j)) (le_max_right _ _)
    exact (ei p ⟨x,hi⟩).symm.trans (ej p ⟨x,hj⟩)
  let hcover : ∀ x : M, ∃ i, x ∈ W i := fun x => ⟨x,hx x⟩
  refine ⟨glue W g hcompat hcover,?_⟩
  intro x
  refine ⟨W x,hx x,N x,?_⟩
  intro n hn
  obtain ⟨hWn,he⟩ := htail x n hn
  refine ⟨hWn,fun p y => ?_⟩
  exact (glue_eval W g hcompat hcover x p y).trans (he p y).symm

/-- Locally finite successive supports produce uniform eventual stationarity;
the bounded index is independent of the parameter and all points of W. -/
theorem locally_stationary_of_locally_finite_supports
    (U : ℕ → Set M) (hU : LocallyFinite U)
    (f : ℕ → RegularFamily P M Q)
    (hstep : ∀ n (p : P) (x : M), x ∉ U n →
      (f (n+1)).eval (p,x) = (f n).eval (p,x)) :
    ∀ x : M, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧
      ∃ N : ℕ, ∀ n, N ≤ n → ∀ (p : P) (y : W),
        (f n).eval (p,y.val) = (f N).eval (p,y.val) := by
  intro x
  obtain ⟨T,hTx,hfin⟩ := hU x
  obtain ⟨N,hN⟩ := hfin.bddAbove
  obtain ⟨W,hWT,hW,hx⟩ := mem_nhds_iff.mp hTx
  refine ⟨⟨W,hW⟩,hx,N+1,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | @succ k hk ih =>
    intro p y
    have hy : y.val ∉ U k := by
      intro hy
      have hb : k ≤ N := hN ⟨y.val,hy,hWT y.property⟩
      omega
    exact (hstep k p y.val hy).trans (ih p y)

/-- A genuine global total-regular limit for locally finite modifications. -/
theorem exists_limit_of_locally_finite_supports
    (U : ℕ → Set M) (hU : LocallyFinite U)
    (f : ℕ → RegularFamily P M Q)
    (hstep : ∀ n (p : P) (x : M), x ∉ U n →
      (f (n+1)).eval (p,x) = (f n).eval (p,x)) :
    ∃ F : RegularFamily P M Q,
      ∀ x : M, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧
        ∃ N : ℕ, ∀ n, N ≤ n → ∀ (p : P) (y : W),
          F.eval (p,y.val) = (f n).eval (p,y.val) := by
  have hs := locally_stationary_of_locally_finite_supports U hU f hstep
  let V : ℕ → TopologicalSpace.Opens M := fun _ => ⊤
  let g : ∀ n, RegularFamily P (V n) Q := fun n => (f n).restrict ⊤
  have hlocal : ∀ x : M, ∃ (W : TopologicalSpace.Opens M), x ∈ W ∧
      ∃ (N : ℕ) (hWN : W ≤ V N), ∀ n, N ≤ n →
        ∃ hWn : W ≤ V n, ∀ (p : P) (y : W),
          (g n).eval (p,⟨y.val,hWn y.property⟩) =
          (g N).eval (p,⟨y.val,hWN y.property⟩) := by
    intro x
    obtain ⟨W,hx,N,he⟩ := hs x
    exact ⟨W,hx,N,le_top,fun n hn => ⟨le_top,he n hn⟩⟩
  obtain ⟨F,hF⟩ := exists_of_locally_stationary V g hlocal
  refine ⟨F,?_⟩
  intro x
  obtain ⟨W,hx,N,he⟩ := hF x
  exact ⟨W,hx,N,fun n hn => (he n hn).choose_spec⟩

/-- A nonempty instance really consumes the locally finite limit producer. -/
theorem identity_limit_example :
    ∃ F : RegularFamily ℝ ℝ ℝ, ∀ p x, F.eval (p,x) = x := by
  let U : ℕ → Set ℝ := fun _ => ∅
  have hU : LocallyFinite U := by
    intro x
    refine ⟨univ,Filter.univ_mem,?_⟩
    simpa [U] using (finite_empty : (∅ : Set ℕ).Finite)
  let f : ℕ → RegularFamily ℝ ℝ ℝ := fun _ => RegularFamily.identity ℝ ℝ
  obtain ⟨F,hF⟩ := exists_limit_of_locally_finite_supports U hU f (fun _ _ _ _ => rfl)
  refine ⟨F,fun p x => ?_⟩
  obtain ⟨W,hx,N,he⟩ := hF x
  exact he N le_rfl p ⟨x,hx⟩

end LashofSpatialPasting
