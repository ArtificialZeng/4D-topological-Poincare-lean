import H1Target

/-!
# H1: band provenance gives the point-set fields of `ImprovedEnds`

PROVED. `nested`, `compact_complement`, `cofinal`, `original_comparison`,
`frontier_compact` and `control` (Freedman's y1–y4) follow from `BandProvenance`,
closedness and `R.control`. No improvement is constructed.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem level_strictMono (R : OriginalRealization U) : StrictMono R.inputs.level :=
  strictMono_nat_of_lt_succ fun n => (R.inputs.lower n).trans (R.inputs.upper n)

theorem function_continuous (R : OriginalRealization U) : Continuous R.function :=
  R.data.smooth.continuous

theorem mem_exhaustion (R : OriginalRealization U) (n : ℕ) (x : W U) :
    x ∈ R.exhaustion n ↔ R.function x ≤ R.inputs.level n := by
  rw [R.exhaustion_eq n]; rfl

theorem stepControl_mono {X A B : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {i : C(A,X)} {j : C(B,X)} {H J : C(unitInterval × X, X)}
    {K K' L L' : Set X} (hK : K' ⊆ K) (hL : L ⊆ L')
    (h : ProperEndExhaustion.StepControl i j H J K L) :
    ProperEndExhaustion.StepControl i j H J K' L' := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t x hx hk
    exact h1 t x (fun hl => hx (hL hl)) (hK hk)
  · intro t x hx hk
    exact h2 t x (fun hl => hx (hL hl)) (hK hk)
  · intro x γ hγ
    obtain ⟨F,hF⟩ := h3 x γ (fun t hl => hγ t (hL hl))
    exact ⟨F, fun t hk => hF t (hK hk)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := h4 x γ (fun t hl => hγ t (hL hl))
    exact ⟨F, fun t hk => hF t (hK hk)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := h5 x γ (fun t hl => hγ t (hL hl))
    exact ⟨F, fun t hk => hF t (hK hk)⟩

namespace BandProvenance
variable {R : OriginalRealization U} {T : ℕ → Set (W U)} (B : BandProvenance R T)
include B

theorem le_lo (n : ℕ) : n ≤ B.lo n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := B.lo_lt n
    have h2 := B.lt_hi n
    have h3 := B.hi_lt n
    omega

/-- Every point of `T n` lies strictly above the lower level of its band. -/
theorem above {n : ℕ} (hn : 0 < n) {x : W U} (hx : x ∈ T n) :
    R.inputs.level (B.lo n) < R.function x := by
  by_contra h
  have hx' : x ∈ T n \ band R (B.lo n) (B.hi n) := ⟨hx, fun hb => h hb.1⟩
  rw [B.outside n hn] at hx'
  exact h (lt_of_lt_of_le (level_strictMono R (B.lo_lt n)) hx'.1)

/-- Everything at or above the upper level of the band lies in `T n`. -/
theorem deep {n : ℕ} (hn : 0 < n) {x : W U}
    (hx : R.inputs.level (B.hi n) ≤ R.function x) : x ∈ T n := by
  have hx' : x ∈ originalTail R (B.src n) \ band R (B.lo n) (B.hi n) :=
    ⟨le_trans (level_strictMono R (B.lt_hi n)).le hx, fun hb => not_lt.mpr hx hb.2⟩
  rw [← B.outside n hn] at hx'
  exact hx'.1

theorem exhaustion_disjoint {n m : ℕ} (hn : 0 < n) (hm : m ≤ B.lo n) :
    (R.exhaustion m : Set (W U)) ⊆ (T n)ᶜ := by
  intro x hx hT
  have h1 := (mem_exhaustion R m x).mp hx
  have h2 := B.above hn hT
  exact absurd (lt_of_lt_of_le h2 (h1.trans ((level_strictMono R).monotone hm))) (lt_irrefl _)

theorem closure_compl_subset {n : ℕ} (hn : 0 < n) :
    closure (T n)ᶜ ⊆ (R.exhaustion (B.hi n) : Set (W U)) := by
  refine closure_minimal ?_ (R.exhaustion.isCompact _).isClosed
  intro x hx
  rw [mem_exhaustion]
  by_contra h
  exact hx (B.deep hn (not_le.mp h).le)

theorem nested (hz : T 0 = univ) (n : ℕ) : T (n+1) ⊆ interior (T n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hz, interior_univ]; exact subset_univ _
  · have hopen : IsOpen {x : W U | R.inputs.level (B.lo (n+1)) < R.function x} :=
      isOpen_lt continuous_const (function_continuous R)
    refine fun x hx => interior_maximal ?_ hopen (B.above (Nat.succ_pos n) hx)
    intro y hy
    exact B.deep hn (((level_strictMono R) (B.hi_lt n)).le.trans (le_of_lt hy))

theorem compact_complement (hz : T 0 = univ) (n : ℕ) : IsCompact (closure (T n)ᶜ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hz, compl_univ, closure_empty]; exact isCompact_empty
  · exact (R.exhaustion.isCompact _).of_isClosed_subset isClosed_closure (B.closure_compl_subset hn)

theorem original_comparison (n : ℕ) : ∃ m, T m ⊆ (R.exhaustion n : Set (W U))ᶜ :=
  ⟨n+1, fun _ hx hK => B.exhaustion_disjoint (Nat.succ_pos n)
    ((Nat.le_succ n).trans (B.le_lo (n+1))) hK hx⟩

theorem cofinal (K : Set (W U)) (hK : IsCompact K) : ∃ n, Disjoint K (T n) := by
  obtain ⟨m,hm⟩ := R.exhaustion.exists_superset_of_isCompact hK
  obtain ⟨k,hk⟩ := B.original_comparison m
  exact ⟨k, disjoint_left.mpr fun x hx hT => hk hT (hm hx)⟩

theorem frontier_compact (hz : T 0 = univ) (n : ℕ) : IsCompact (frontier (T n)) :=
  (B.compact_complement hz n).of_isClosed_subset isClosed_frontier
    (by rw [frontier_eq_closure_inter_closure]; exact inter_subset_right)

/-- Freedman's y1–y4 for consecutive protected tails, from `R.control`. -/
theorem control (hz : T 0 = univ) (n : ℕ) :
    ProperEndExhaustion.StepControl (bottom (U : Set P)) (top (U : Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap R.top_deformation.toHomotopy.toContinuousMap
      (closure (T n)ᶜ) (closure (T (n+1))ᶜ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine stepControl_mono ?_ ?_ (R.control 0)
    · rw [hz, compl_univ, closure_empty]; exact empty_subset _
    · exact (B.exhaustion_disjoint (Nat.succ_pos 0) (B.le_lo 1)).trans subset_closure
  · refine stepControl_mono (B.closure_compl_subset hn) ?_ (R.control (B.hi n))
    exact (B.exhaustion_disjoint (Nat.succ_pos n) (B.hi_lt n)).trans subset_closure

end BandProvenance
end Poincare4D.H1
