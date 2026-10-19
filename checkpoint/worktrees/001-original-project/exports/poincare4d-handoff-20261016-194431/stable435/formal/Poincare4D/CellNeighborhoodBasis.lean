import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
An explicit local cell-neighborhood input for zero-dimensional shrinking.
This property records actual Euclidean open embeddings with compact obstacle
trace. It does not assume any avoidance homeomorphism or shrinking theorem.
For a compact obstacle, a tame closed-cell neighborhood with boundary disjoint
from the obstacle supplies this input through its interior parameterization.
-/

namespace Poincare4D

open Set Metric Topology TopologicalSpace
open scoped Topology

/-- A compact trace of the obstacle can be isolated in an arbitrarily small
parameterized open four-cell. -/
def HasClopenCellBasis {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ p ∈ A, ∀ U : Set X, IsOpen U → p ∈ U →
    ∃ φ : EuclideanSpace ℝ (Fin 4) → X,
      IsOpenEmbedding φ ∧ p ∈ range φ ∧ range φ ⊆ U ∧ IsCompact (A ∩ range φ)

/-- The local cell condition supplies genuine clopen separation in the obstacle
subspace. In particular the zero-dimensional input is proved, not postulated. -/
theorem totallySeparatedSpace_of_hasClopenCellBasis
    {X : Type*} [MetricSpace X] {A : Set X} (h : HasClopenCellBasis A) :
    TotallySeparatedSpace A := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  have hxy' : (x : X) ≠ y := fun heq => hxy (Subtype.ext heq)
  obtain ⟨φ, hφ, hxφ, hφU, hcompact⟩ :=
    h x x.property (ball (x : X) (dist (x : X) y)) isOpen_ball
      (mem_ball_self (dist_pos.mpr hxy'))
  let V : Set A := Subtype.val ⁻¹' range φ
  have hVclosed : IsClosed V := by
    have heq : (Subtype.val ⁻¹' (A ∩ range φ) : Set A) = V := by
      ext a
      simp only [V, mem_preimage, mem_inter_iff, a.property, true_and]
    rw [← heq]
    exact hcompact.isClosed.preimage continuous_subtype_val
  refine ⟨V, ⟨hVclosed, hφ.isOpen_range.preimage continuous_subtype_val⟩,
    hxφ, ?_⟩
  intro hy
  have hdist := mem_ball.mp (hφU hy)
  exact (lt_irrefl (dist (x : X) y)) (by simpa only [dist_comm] using hdist)

/-- A compact zero-dimensional obstacle has a finite disjoint open cover by
arbitrarily small regions. Closures stay inside the prescribed open set and
each region has a compact trace in the obstacle. -/
theorem exists_finite_small_disjoint_open_cover
    {X : Type*} [MetricSpace X] {A U : Set X} (hA : IsCompact A)
    [TotallyDisconnectedSpace A] (hU : IsOpen U) (hAU : A ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ O : Fin n → Set X,
      (∀ i, IsOpen (O i)) ∧ A ⊆ ⋃ i, O i ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) ∧
      (∀ i, diam (O i) < ε) ∧ (∀ i, closure (O i) ⊆ U) ∧
      ∀ i, IsCompact (A ∩ O i) := by
  classical
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let f : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let S : Set (X × X) := {p | dist p.1 p.2 < ε / 8}
  have hSopen : IsOpen S := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
  have hSneigh : S ∈ 𝓝ˢ (diagonal X) := by
    apply hSopen.mem_nhdsSet.mpr
    rintro ⟨x, y⟩ hxy
    change x = y at hxy
    simpa [S, hxy] using (by positivity : 0 < ε / 8)
  obtain ⟨n, D, hDne, hDsmall, hDcover, hDdisj⟩ :=
    f.exists_disjoint_nonempty_clopen_cover_of_mem_nhds_diagonal hSneigh
  have hDnonempty (i : Fin n) : (D i : Set A).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    apply hDne i
    apply SetLike.coe_injective
    simpa using hempty
  choose a ha using hDnonempty
  let C : Fin n → Set X := fun i => Subtype.val '' (D i : Set A)
  have hCcompact (i : Fin n) : IsCompact (C i) :=
    (D i).isClosed.isCompact.image continuous_subtype_val
  have hCne (i : Fin n) : (C i).Nonempty := ⟨a i, a i, ha i, rfl⟩
  have hCA (i : Fin n) : C i ⊆ A := by
    rintro x ⟨z, _, rfl⟩
    exact z.property
  have hCdisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have hwz : w = z := Subtype.ext heq
    subst w
    have hbad : z ∈ (⊥ : Clopens A) := (hDdisj hij).le_bot ⟨hz, hw⟩
    exact hbad
  have hCcover : A ⊆ ⋃ i, C i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hDcover (mem_univ (⟨x, hx⟩ : A)))
    exact mem_iUnion.mpr ⟨i, ⟨x, hx⟩, hi, rfl⟩
  have hCball (i : Fin n) : C i ⊆ ball (a i : X) (ε / 4) := by
    rintro x ⟨z, hz, rfl⟩
    have h := hDsmall i z hz (a i) (ha i)
    change dist (z : X) (a i) < ε / 8 at h
    exact mem_ball.mpr (h.trans (by linarith))
  choose V hVopen hCV hVU using fun i : Fin n =>
    normal_exists_closure_subset (hCcompact i).isClosed hU ((hCA i).trans hAU)
  let O : Fin n → Set X := fun i =>
    (V i ∩ ball (a i : X) (ε / 4)) ∩
      {x | ∀ j, i ≠ j → infDist x (C i) < infDist x (C j)}
  have hOopen (i : Fin n) : IsOpen (O i) := by
    apply ((hVopen i).inter isOpen_ball).inter
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hCO (i : Fin n) : C i ⊆ O i := by
    intro x hx
    refine ⟨⟨hCV i hx, hCball i hx⟩, ?_⟩
    intro j hij
    rw [infDist_zero_of_mem hx]
    exact ((hCcompact j).isClosed.notMem_iff_infDist_pos (hCne j)).mp
      (fun hxj => Set.disjoint_left.mp (hCdisj hij) hx hxj)
  have hOdisj : Pairwise (fun i j => Disjoint (O i) (O j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (lt_asymm (hx.2 j hij)) (hy.2 i hij.symm)
  have htrace (i : Fin n) : A ∩ O i = C i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hCcover hx.1)
      by_cases hij : i = j
      · simpa only [hij] using hj
      · have hdist := hx.2.2 j hij
        rw [infDist_zero_of_mem hj] at hdist
        exact False.elim ((not_lt_of_ge infDist_nonneg) hdist)
    · exact fun x hx => ⟨hCA i hx, hCO i hx⟩
  refine ⟨n, O, hOopen, ?_, hOdisj, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCcover hx)
    exact mem_iUnion.mpr ⟨i, hCO i hi⟩
  · intro i
    apply (diam_le_of_forall_dist_le (by positivity : 0 ≤ ε / 2) ?_).trans_lt
      (by linarith : ε / 2 < ε)
    intro x hx y hy
    calc
      dist x y ≤ dist x (a i : X) + dist (a i : X) y := dist_triangle _ _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (mem_ball.mp hx.1.2).le
        (by simpa only [dist_comm] using (mem_ball.mp hy.1.2).le)
      _ = ε / 2 := by ring
  · intro i
    exact (closure_mono (fun x hx => hx.1.1)).trans (hVU i)
  · intro i
    rw [htrace i]
    exact hCcompact i

end Poincare4D
