import NegativeTubePieces
import ActualRetainedComplementIntervals
import AffineExcursionClock
import ExcursionFeetInjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualRetainedTubePieces
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalDisjointEndTubes
  RegularArcSubtube ActualOriginalTransverseEndTubes
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The COMPLETE actual retained-complement intervals of one fixed tube.
Unlike scalar negative intervals, these include every removed positive raw
island. Only the cores are asserted outside S, not the whole normal boxes. -/
structure RetainedTubePieces (f : M → ℝ) (a : ℝ) (S V : Set M)
    {D : Set M} {p q : M} (T : RegularArcTube D p q) where
  count : ℕ
  positive : 0 < count
  left : Fin count → ℝ
  right : Fin count → ℝ
  bounds : ∀ i, 0 < left i ∧ left i < right i ∧ right i < 1
  retained_feet : ∀ i, T.center (left i) ∈ S ∧ T.center (right i) ∈ S
  level_feet : ∀ i, f (T.center (left i)) = a ∧ f (T.center (right i)) = a
  signs : ∀ i, deriv (fun t => f (T.center t)) (left i) < 0 ∧
    0 < deriv (fun t => f (T.center t)) (right i)
  separated : ∀ i j, i < j → right i < left j
  exact_outside : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ T.center t ∉ S} =
    ⋃ i : Fin count, Ioo (left i) (right i)
  parent_range : tubeRange T ⊆ V

/-- Deterministic original-chart restriction with no new radius or normal
coordinates. -/
def RetainedTubePieces.piece {f : M → ℝ} {a : ℝ} {S V D : Set M} {p q : M}
    {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T) (i : Fin B.count) :
    RegularArcTube D (T.center (B.left i)) (T.center (B.right i)) :=
  subTube T (B.left i) (B.right i) (B.bounds i).1.le
    (B.bounds i).2.1 (B.bounds i).2.2.le

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] in
theorem RetainedTubePieces.piece_radius {f : M → ℝ} {a : ℝ} {S V D : Set M}
    {p q : M} {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T)
    (i : Fin B.count) : (B.piece i).radius = T.radius := rfl

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] in
theorem RetainedTubePieces.piece_map {f : M → ℝ} {a : ℝ} {S V D : Set M}
    {p q : M} {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T)
    (i : Fin B.count) (z : ClosedArcTubeDomain T.radius) :
    arcTubeMap 𝓘(ℝ, Euclidean4) (B.piece i).chart T.radius z =
      T.chart (affineTime (B.left i) (B.right i) z.1.val, z.2.val) := rfl

theorem RetainedTubePieces.piece_range_parent {f : M → ℝ} {a : ℝ} {S V D : Set M}
    {p q : M} {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T)
    (i : Fin B.count) : tubeRange (B.piece i) ⊆ tubeRange T :=
  tubeRange_subTube_subset T _ _ (B.bounds i).1.le (B.bounds i).2.1
    (B.bounds i).2.2.le

theorem RetainedTubePieces.piece_range {f : M → ℝ} {a : ℝ} {S V D : Set M}
    {p q : M} {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T)
    (i : Fin B.count) : tubeRange (B.piece i) ⊆ V :=
  (B.piece_range_parent i).trans B.parent_range

theorem RetainedTubePieces.pieces_disjoint {f : M → ℝ} {a : ℝ} {S V D : Set M}
    {p q : M} {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T) :
    Pairwise fun i j => Disjoint (tubeRange (B.piece i)) (tubeRange (B.piece j)) :=
  pairwise_disjoint_subTube_ranges T B.left B.right (fun i => (B.bounds i).1.le)
    (fun i => (B.bounds i).2.1) (fun i => (B.bounds i).2.2.le) B.separated

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
theorem RetainedTubePieces.outside_on_original_interval
    {f : M → ℝ} {a : ℝ} {S V D : Set M} {p q : M}
    {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T)
    (i : Fin B.count) {t : ℝ} (ht : t ∈ Ioo (B.left i) (B.right i)) :
    T.center t ∉ S := by
  have hm : t ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ T.center t ∉ S} := by
    rw [B.exact_outside]
    exact mem_iUnion.mpr ⟨i, ht⟩
  exact hm.2

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] in
/-- Every actual normalized open core point is outside the ACTUAL retained
set. No claim about the remaining normal coordinates is made. -/
theorem RetainedTubePieces.piece_core_outside
    {f : M → ℝ} {a : ℝ} {S V D : Set M} {p q : M}
    {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T)
    (i : Fin B.count) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (B.piece i).center t ∉ S := by
  apply B.outside_on_original_interval i
  have hm : excursionClock (B.left i) (B.right i) t ∈
      excursionClock (B.left i) (B.right i) '' Ioo (0 : ℝ) 1 :=
    mem_image_of_mem _ ht
  rw [excursionClock_image_Ioo (B.bounds i).2.1] at hm
  exact hm

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] in
/-- Exact original level and retained feet on each normalized closed core. -/
theorem RetainedTubePieces.piece_feet
    {f : M → ℝ} {a : ℝ} {S V D : Set M} {p q : M}
    {T : RegularArcTube D p q} (B : RetainedTubePieces f a S V T) (i : Fin B.count) :
    (B.piece i).center 0 ∈ S ∧ (B.piece i).center 1 ∈ S ∧
    f ((B.piece i).center 0) = a ∧ f ((B.piece i).center 1) = a := by
  simpa only [(B.piece i).initial, (B.piece i).terminal] using
    And.intro (B.retained_feet i).1
      (And.intro (B.retained_feet i).2 (B.level_feet i))

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] in
/-- DS130 supplies the actual chain-rule signs after the SAME affine clock;
these are signs of the original f, never of a masked surrogate scalar. -/
theorem RetainedTubePieces.piece_derivative_signs
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ, ℝ) ∞ f)
    {a : ℝ} {S V D : Set M} {p q : M} {T : RegularArcTube D p q}
    (B : RetainedTubePieces f a S V T) (i : Fin B.count) :
    deriv (fun t => f ((B.piece i).center t)) 0 < 0 ∧
    0 < deriv (fun t => f ((B.piece i).center t)) 1 := by
  have hφ : ContDiff ℝ 1 (fun t => f (T.center t)) :=
    (hf.comp T.smooth).contDiff.of_le (by norm_num)
  exact ⟨deriv_excursionReparam_zero_neg hφ (B.bounds i).2.1 (B.signs i).1,
    deriv_excursionReparam_one_pos hφ (B.bounds i).2.1 (B.signs i).2⟩

omit [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] in
/-- Convert produced COMPLETE interval data and an actual exterior point into
positive subtubes. This is an intermediate data interface only. -/
theorem exists_retained_tube_pieces_from_intervals
    {f : M → ℝ} {a : ℝ} {S V D : Set M} {p q : M}
    (T : RegularArcTube D p q) (hrange : tubeRange T ⊆ V)
    (N : ℕ) (l r : Fin N → ℝ)
    (hprops : ∀ i, 0 < l i ∧ l i < r i ∧ r i < 1 ∧
      T.center (l i) ∈ S ∧ T.center (r i) ∈ S ∧
      f (T.center (l i)) = a ∧ f (T.center (r i)) = a ∧
      deriv (fun s => f (T.center s)) (l i) < 0 ∧
      0 < deriv (fun s => f (T.center s)) (r i))
    (hsep : ∀ i j, i < j → r i < l j)
    (hunion : {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ T.center t ∉ S} =
      ⋃ i : Fin N, Ioo (l i) (r i))
    (houtside : ∃ t ∈ Ioo (0 : ℝ) 1, T.center t ∉ S) :
    Nonempty (RetainedTubePieces f a S V T) := by
  have hN : 0 < N := by
    obtain ⟨t, ht, hout⟩ := houtside
    have hm : t ∈ ⋃ i : Fin N, Ioo (l i) (r i) := by
      rw [← hunion]
      exact ⟨⟨ht.1.le, ht.2.le⟩, hout⟩
    obtain ⟨i, _⟩ := mem_iUnion.mp hm
    exact Nat.zero_lt_of_lt i.is_lt
  exact ⟨⟨N, hN, l, r,
    fun i => ⟨(hprops i).1, (hprops i).2.1, (hprops i).2.2.1⟩,
    fun i => ⟨(hprops i).2.2.2.1, (hprops i).2.2.2.2.1⟩,
    fun i => ⟨(hprops i).2.2.2.2.2.1, (hprops i).2.2.2.2.2.2.1⟩,
    fun i => ⟨(hprops i).2.2.2.2.2.2.2.1, (hprops i).2.2.2.2.2.2.2.2⟩,
    hsep, hunion, hrange⟩⟩

/-- Full simultaneous family on the SAME pushed original tubes. -/
structure RetainedTubeFamily {f : M → ℝ} {a : ℝ} {N : ℕ} {D : Set M}
    {p q : Fin N → M} {γ : Fin N → ℝ → M} {V : Fin N → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    (B : TransverseTubeFamily f a D p q γ V T) (S : Set M) where
  pieces : ∀ i, RetainedTubePieces f a S (V i)
    ((B.push i).outgoing (B.regions i).2.2)

/-- Actual disjointness includes pieces of the same parent as well as pieces
of different original parents. -/
theorem RetainedTubeFamily.disjoint
    {f : M → ℝ} {a : ℝ} {N : ℕ} {D S : Set M}
    {p q : Fin N → M} {γ : Fin N → ℝ → M} {V : Fin N → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T} (C : RetainedTubeFamily B S) :
    Pairwise fun (x y : Σ i : Fin N, Fin (C.pieces i).count) =>
      Disjoint (tubeRange ((C.pieces x.1).piece x.2))
        (tubeRange ((C.pieces y.1).piece y.2)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  by_cases hij : i = j
  · subst j
    apply (C.pieces i).pieces_disjoint
    intro hkl
    apply hne
    cases hkl
    rfl
  · exact (B.outgoing_disjoint hij).mono ((C.pieces i).piece_range_parent k)
      ((C.pieces j).piece_range_parent l)

/-- Exact SAME original chart, normal labels, radius and actual ambient push. -/
theorem RetainedTubeFamily.original_map
    {f : M → ℝ} {a : ℝ} {N : ℕ} {D S : Set M}
    {p q : Fin N → M} {γ : Fin N → ℝ → M} {V : Fin N → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T}
    (C : RetainedTubeFamily B S) (i : Fin N) (k : Fin (C.pieces i).count)
    (z : ClosedArcTubeDomain (T i).radius) :
    arcTubeMap 𝓘(ℝ, Euclidean4) ((C.pieces i).piece k).chart (T i).radius z =
      (B.push i).ambient ((T i).chart
        (affineTime ((C.pieces i).left k) ((C.pieces i).right k) z.1.val, z.2.val)) := rfl

theorem RetainedTubeFamily.original_center
    {f : M → ℝ} {a : ℝ} {N : ℕ} {D S : Set M}
    {p q : Fin N → M} {γ : Fin N → ℝ → M} {V : Fin N → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T}
    (C : RetainedTubeFamily B S) (i : Fin N) (k : Fin (C.pieces i).count) (t : ℝ) :
    ((C.pieces i).piece k).center t = (B.push i).ambient
      (γ i (affineTime ((C.pieces i).left k) ((C.pieces i).right k) t)) := by
  change (B.push i).ambient ((T i).center _) = (B.push i).ambient (γ i _)
  rw [B.original_center i]

/-- DeepSeek DS131 is consumed on the SAME outgoing cores; no global desired
foot-injectivity or new neighbourhood certificate is supplied. -/
theorem RetainedTubeFamily.feet_injective
    {f : M → ℝ} {a : ℝ} {N : ℕ} {D S : Set M}
    {p q : Fin N → M} {γ : Fin N → ℝ → M} {V : Fin N → Set M}
    {T : ∀ i, RegularArcTube D (p i) (q i)}
    {B : TransverseTubeFamily f a D p q γ V T}
    (C : RetainedTubeFamily B S) :
    Injective (foot
      (fun i => ((B.push i).outgoing (B.regions i).2.2).center)
      (fun i => (C.pieces i).count) (fun i => (C.pieces i).left)
      (fun i => (C.pieces i).right)) := by
  apply foot_injective
  · exact fun i u => ((C.pieces i).bounds u).2.1
  · exact fun i u v huv => (C.pieces i).separated u v huv
  · exact fun i u => ((C.pieces i).bounds u).1.le
  · exact fun i u => ((C.pieces i).bounds u).2.2.le
  · exact fun i => ((B.push i).outgoing (B.regions i).2.2).center_inj
  · intro i j hij
    exact (B.outgoing_disjoint hij).mono
      (by rintro _ ⟨t, ht, rfl⟩; exact center_mem_tubeRange _ ht)
      (by rintro _ ⟨t, ht, rfl⟩; exact center_mem_tubeRange _ ht)

end Poincare4D.ActualRetainedTubePieces
