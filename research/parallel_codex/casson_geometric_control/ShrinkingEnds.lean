import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Homeomorph.Lemmas

/-! The end-identification step of geometric control: compatible infinite
branches through disjoint shrinking compact regions are exactly their limit
points, with the product-cylinder topology. No geometric region, shrinking
bound, or Casson-handle recognition is manufactured by this theorem. -/
noncomputable section
set_option autoImplicit false
namespace ShrinkingEnds
open Set Metric Topology Filter Function
universe u
variable {width : ℕ → ℕ}

def branchSet (parent : ∀ n, Fin (width (n+1)) → Fin (width n)) :
    Set (∀ n, Fin (width n)) :=
  {s | ∀ n, parent n (s (n+1)) = s n}

abbrev Branch (parent : ∀ n, Fin (width (n+1)) → Fin (width n)) := branchSet parent

theorem isClosed_branchSet (parent : ∀ n, Fin (width (n+1)) → Fin (width n)) :
    IsClosed (branchSet parent) := by
  simp only [branchSet,ofPred_forall]
  apply isClosed_iInter
  intro n
  exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply (n+1)))
    (continuous_apply n)

instance compactSpace_branch (parent : ∀ n, Fin (width (n+1)) → Fin (width n)) :
    CompactSpace (Branch parent) :=
  isCompact_iff_compactSpace.mp (isClosed_branchSet parent).isCompact

/-- Concrete compact regions and their geometric control. These hypotheses
contain no limit map, homeomorphism, or recognition conclusion. -/
structure Scheme (X : Type u) [MetricSpace X]
    (parent : ∀ n, Fin (width (n+1)) → Fin (width n)) where
  region : ∀ n, Fin (width n) → Set X
  compact : ∀ n v, IsCompact (region n v)
  nonempty : ∀ n v, (region n v).Nonempty
  nested : ∀ n v, region (n+1) v ⊆ region n (parent n v)
  disjoint : ∀ n, Pairwise (fun v w => Disjoint (region n v) (region n w))
  shrinking : ∀ ε > 0, ∃ n, ∀ v, ∀ x ∈ region n v, ∀ y ∈ region n v, dist x y < ε

namespace Scheme
variable {X : Type u} [MetricSpace X]
variable {parent : ∀ n, Fin (width (n+1)) → Fin (width n)}
variable (S : Scheme X parent)

def limitSet : Set X := ⋂ n, ⋃ v, S.region n v

theorem nonempty_branch_intersection (b : Branch parent) :
    (⋂ n, S.region n (b.val n)).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro n
    simpa only [b.property n] using S.nested n (b.val (n+1))
  · exact fun n => S.nonempty n (b.val n)
  · exact S.compact 0 (b.val 0)
  · exact fun n => (S.compact n (b.val n)).isClosed

def point (b : Branch parent) : X := (S.nonempty_branch_intersection b).choose

theorem point_mem (b : Branch parent) (n : ℕ) : S.point b ∈ S.region n (b.val n) :=
  mem_iInter.mp (S.nonempty_branch_intersection b).choose_spec n

theorem point_unique (b : Branch parent) {x : X}
    (hx : ∀ n, x ∈ S.region n (b.val n)) : x = S.point b := by
  by_contra hne
  obtain ⟨n,hn⟩ := S.shrinking (dist x (S.point b)) (dist_pos.mpr hne)
  exact (lt_irrefl _) (hn (b.val n) x (hx n) (S.point b) (S.point_mem b n))

theorem continuous_point : Continuous S.point := by
  apply Metric.continuous_iff'.mpr
  intro b ε hε
  obtain ⟨n,hn⟩ := S.shrinking ε hε
  have hc : Continuous (fun q : Branch parent => q.val n) :=
    (continuous_apply n).comp continuous_subtype_val
  have he : ∀ᶠ q : Branch parent in 𝓝 b, q.val n = b.val n :=
    (isOpen_discrete {b.val n}).preimage hc |>.mem_nhds rfl
  filter_upwards [he] with q hq
  exact hn (b.val n) (S.point q) (hq ▸ S.point_mem q n) (S.point b) (S.point_mem b n)

theorem injective_point : Injective S.point := by
  intro b c h
  apply Subtype.ext
  funext n
  by_contra hne
  exact disjoint_left.mp (S.disjoint n hne) (S.point_mem b n) (h.symm ▸ S.point_mem c n)

def realization (b : Branch parent) : S.limitSet :=
  ⟨S.point b,mem_iInter.mpr (fun n => mem_iUnion.mpr ⟨b.val n,S.point_mem b n⟩)⟩

theorem surjective_realization : Surjective S.realization := by
  intro x
  have hx (n : ℕ) : ∃ v, x.val ∈ S.region n v := mem_iUnion.mp (mem_iInter.mp x.property n)
  let v (n : ℕ) : Fin (width n) := (hx n).choose
  have hv (n : ℕ) : x.val ∈ S.region n (v n) := (hx n).choose_spec
  have hp (n : ℕ) : parent n (v (n+1)) = v n := by
    by_contra hne
    exact disjoint_left.mp (S.disjoint n hne) (S.nested n (v (n+1)) (hv (n+1))) (hv n)
  let b : Branch parent := ⟨v,hp⟩
  refine ⟨b,Subtype.ext ?_⟩
  exact (S.point_unique b hv).symm

/-- The limit map is a genuine homeomorphism, not just a set bijection.
The source is the compact closed subspace of the product of finite levels. -/
def homeomorph : Branch parent ≃ₜ S.limitSet :=
  (Equiv.ofBijective S.realization
    ⟨fun _ _ h => S.injective_point (congrArg Subtype.val h),S.surjective_realization⟩).toHomeomorphOfContinuousClosed
      (S.continuous_point.subtype_mk _) (S.continuous_point.subtype_mk _).isClosedMap

theorem homeomorph_mem (b : Branch parent) (n : ℕ) :
    (S.homeomorph b : X) ∈ S.region n (b.val n) := S.point_mem b n

theorem isClosed_limitSet : IsClosed S.limitSet :=
  isClosed_iInter fun n => (isCompact_iUnion fun v => S.compact n v).isClosed

theorem point_mem_iff (b : Branch parent) (n : ℕ) (v : Fin (width n)) :
    S.point b ∈ S.region n v ↔ b.val n = v := by
  constructor
  · intro h
    by_contra hne
    exact disjoint_left.mp (S.disjoint n hne) (S.point_mem b n) h
  · intro h
    exact h ▸ S.point_mem b n

/-- Strict nesting gives ambient neighbourhoods of each realized end, which
is stronger than continuity only on the limit set. -/
theorem point_mem_interior
    (hstrict : ∀ n v, S.region (n+1) v ⊆ interior (S.region n (parent n v)))
    (b : Branch parent) (n : ℕ) : S.point b ∈ interior (S.region n (b.val n)) := by
  have h := hstrict n (b.val (n+1)) (S.point_mem b (n+1))
  simpa only [b.property n] using h

end Scheme
end ShrinkingEnds
