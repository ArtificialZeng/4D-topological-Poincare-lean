import LocallyStationaryRegularLimit

noncomputable section
set_option autoImplicit false
open Set Topology
open LashofHandleContract (RegularFamily)

namespace LashofSpatialPasting

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q]

/-- Locally finite modifications of PARTIAL regular families yield the local
tail-domain inclusion and equality needed for genuine spatial gluing. -/
theorem partial_stationary_of_locally_finite_changes
    (V : ℕ → TopologicalSpace.Opens M) (f : ∀ n, RegularFamily P (V n) Q)
    (T : ℕ → Set M) (hT : LocallyFinite T)
    (hdom : ∀ n (x : M), x ∉ T n → x ∈ V n → x ∈ V (n+1))
    (hstep : ∀ n (p : P) (x : M) (hx : x ∈ V n) (hy : x ∈ V (n+1)),
      x ∉ T n → (f (n+1)).eval (p,⟨x,hy⟩) = (f n).eval (p,⟨x,hx⟩))
    (hcover : ∀ (x : M) (N : ℕ), ∃ n, N ≤ n ∧ x ∈ V n) :
    ∀ x : M, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧
      ∃ (N : ℕ) (hWN : W ≤ V N), ∀ n, N ≤ n →
        ∃ hWn : W ≤ V n, ∀ (p : P) (y : W),
          (f n).eval (p,⟨y.val,hWn y.property⟩) =
          (f N).eval (p,⟨y.val,hWN y.property⟩) := by
  intro x
  obtain ⟨A,hAx,hfin⟩ := hT x
  obtain ⟨B,hB⟩ := hfin.bddAbove
  obtain ⟨O,hOA,hO,hxO⟩ := mem_nhds_iff.mp hAx
  obtain ⟨N,hBN,hxN⟩ := hcover x (B+1)
  let W : TopologicalSpace.Opens M := ⟨O,hO⟩ ⊓ V N
  have hWN : W ≤ V N := inf_le_right
  have havoid : ∀ n, N ≤ n → ∀ y : W, y.val ∉ T n := by
    intro n hn y hy
    have hb : n ≤ B := hB ⟨y.val,hy,hOA y.property.1⟩
    omega
  refine ⟨W,⟨hxO,hxN⟩,N,hWN,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact ⟨hWN,fun _ _ => rfl⟩
  | @succ k hk ih =>
    obtain ⟨hWk,heq⟩ := ih
    have hWsucc : W ≤ V (k+1) := by
      intro y hy
      exact hdom k y (havoid k hk ⟨y,hy⟩) (hWk hy)
    refine ⟨hWsucc,fun p y => ?_⟩
    exact (hstep k p y.val (hWk y.property) (hWsucc y.property)
      (havoid k hk y)).trans (heq p y)

/-- The limit is produced from actual partial stages and their supported
successive changes, without an assumed local stationarity certificate. -/
theorem exists_partial_limit_of_locally_finite_changes
    (V : ℕ → TopologicalSpace.Opens M) (f : ∀ n, RegularFamily P (V n) Q)
    (T : ℕ → Set M) (hT : LocallyFinite T)
    (hdom : ∀ n (x : M), x ∉ T n → x ∈ V n → x ∈ V (n+1))
    (hstep : ∀ n (p : P) (x : M) (hx : x ∈ V n) (hy : x ∈ V (n+1)),
      x ∉ T n → (f (n+1)).eval (p,⟨x,hy⟩) = (f n).eval (p,⟨x,hx⟩))
    (hcover : ∀ (x : M) (N : ℕ), ∃ n, N ≤ n ∧ x ∈ V n) :
    ∃ F : RegularFamily P M Q,
      ∀ x : M, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧
        ∃ N : ℕ, ∀ n, N ≤ n → ∃ hWn : W ≤ V n,
          ∀ (p : P) (y : W), F.eval (p,y.val) =
            (f n).eval (p,⟨y.val,hWn y.property⟩) :=
  exists_of_locally_stationary V f
    (partial_stationary_of_locally_finite_changes V f T hT hdom hstep hcover)

/-- Increasing protected cores covering the original source supply the
arbitrarily-late coverage needed for partial-stage globalization. -/
theorem exists_partial_limit_of_protected_exhaustion
    (V : ℕ → TopologicalSpace.Opens M) (f : ∀ n, RegularFamily P (V n) Q)
    (T K : ℕ → Set M) (hT : LocallyFinite T) (hK : Monotone K)
    (hKV : ∀ n, K n ⊆ V n) (hcover : ∀ x : M, ∃ n, x ∈ K n)
    (hdom : ∀ n (x : M), x ∉ T n → x ∈ V n → x ∈ V (n+1))
    (hstep : ∀ n (p : P) (x : M) (hx : x ∈ V n) (hy : x ∈ V (n+1)),
      x ∉ T n → (f (n+1)).eval (p,⟨x,hy⟩) = (f n).eval (p,⟨x,hx⟩)) :
    ∃ F : RegularFamily P M Q,
      ∀ x : M, ∃ W : TopologicalSpace.Opens M, x ∈ W ∧
        ∃ N : ℕ, ∀ n, N ≤ n → ∃ hWn : W ≤ V n,
          ∀ (p : P) (y : W), F.eval (p,y.val) =
            (f n).eval (p,⟨y.val,hWn y.property⟩) := by
  apply exists_partial_limit_of_locally_finite_changes V f T hT hdom hstep
  intro x N
  obtain ⟨j,hx⟩ := hcover x
  exact ⟨max N j,le_max_left _ _,hKV _ (hK (le_max_right _ _) hx)⟩

/-- A genuinely partial-stage example: every finite domain is a bounded
open interval; globalization is obtained through the protected-core theorem. -/
theorem expanding_interval_example :
    ∃ F : RegularFamily ℝ ℝ ℝ, ∀ p x, F.eval (p,x) = x := by
  let V : ℕ → TopologicalSpace.Opens ℝ := fun n =>
    ⟨Metric.ball 0 ((n : ℝ)+1), Metric.isOpen_ball⟩
  let f : ∀ n, RegularFamily ℝ (V n) ℝ := fun n =>
    (RegularFamily.identity ℝ ℝ).restrict (V n)
  let T : ℕ → Set ℝ := fun _ => ∅
  let K : ℕ → Set ℝ := fun n => Metric.closedBall 0 (n : ℝ)
  have hT : LocallyFinite T := by
    intro x
    refine ⟨univ,Filter.univ_mem,?_⟩
    simp [T]
  have hK : Monotone K := by
    intro i j hij
    exact Metric.closedBall_subset_closedBall (by exact_mod_cast hij)
  have hKV : ∀ n, K n ⊆ V n := by
    intro n x hx
    change dist x 0 ≤ (n : ℝ) at hx
    change dist x 0 < (n : ℝ)+1
    exact lt_of_le_of_lt hx (by simp)
  have hcover : ∀ x : ℝ, ∃ n, x ∈ K n := by
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    refine ⟨n,?_⟩
    simpa [K,Metric.mem_closedBall,dist_zero_right] using hn.le
  have hdom : ∀ n (x : ℝ), x ∉ T n → x ∈ V n → x ∈ V (n+1) := by
    intro n x _ hx
    change dist x 0 < (n : ℝ)+1 at hx
    change dist x 0 < ((n+1 : ℕ) : ℝ)+1
    exact lt_of_lt_of_le hx (by simp)
  obtain ⟨F,hF⟩ := exists_partial_limit_of_protected_exhaustion V f T K hT hK hKV
    hcover hdom (fun _ _ _ _ _ _ => rfl)
  refine ⟨F,fun p x => ?_⟩
  obtain ⟨W,hx,N,he⟩ := hF x
  obtain ⟨hWn,heq⟩ := he N le_rfl
  exact heq p ⟨x,hx⟩

end LashofSpatialPasting
