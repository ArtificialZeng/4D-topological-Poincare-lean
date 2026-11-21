import R10FUnarySource

/-! A compact readout from finite-stage relations. Both continuity and
injectivity are consequences of finite checks on the shrinking relations. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

structure FiniteReads (X Y : Type) [TopologicalSpace X] [MetricSpace Y] where
  graph : ℕ → Set (X × Y)
  closed : ∀ n, IsClosed (graph n)
  nested : Antitone graph
  total : ∀ n x, ∃ y, (x, y) ∈ graph n
  small : ∀ x ε, 0 < ε → ∃ n, ∀ y z, (x,y) ∈ graph n → (x,z) ∈ graph n → dist y z < ε
  separates : ∀ x x', x ≠ x' → ∃ n, ∀ y, (x,y) ∈ graph n → (x',y) ∉ graph n

namespace FiniteReads

variable {X Y : Type} [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y]
    (R : FiniteReads X Y)

def fiber (n : ℕ) (x : X) : Set Y := {y | (x,y) ∈ R.graph n}

theorem fiber_closed (n : ℕ) (x : X) : IsClosed (R.fiber n x) :=
  (R.closed n).preimage (continuous_const.prodMk continuous_id)

theorem exists_unique_read (x : X) : ∃! y, ∀ n, (x,y) ∈ R.graph n := by
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R.fiber n x) (fun n _ hz => R.nested (Nat.le_succ n) hz)
    (fun n => R.total n x) ((R.fiber_closed 0 x).isCompact) (fun n => R.fiber_closed n x)
  refine ⟨y, fun n => mem_iInter.mp hy n, ?_⟩
  intro z hz
  by_contra hne
  obtain ⟨n, hn⟩ := R.small x (dist z y) (dist_pos.mpr hne)
  exact (lt_irrefl (dist z y)) (hn z y (hz n) (mem_iInter.mp hy n))

def readPoint (x : X) : Y := Classical.choose (R.exists_unique_read x)

theorem readPoint_mem (n : ℕ) (x : X) : (x, R.readPoint x) ∈ R.graph n :=
  (Classical.choose_spec (R.exists_unique_read x)).1 n

theorem readPoint_eq (x : X) {y : Y} (hy : ∀ n, (x,y) ∈ R.graph n) :
    R.readPoint x = y :=
  ((Classical.choose_spec (R.exists_unique_read x)).2 y hy).symm

theorem readPoint_injective : Function.Injective R.readPoint := by
  intro x x' he
  by_contra hne
  obtain ⟨n, hn⟩ := R.separates x x' hne
  exact hn _ (R.readPoint_mem n x) (he ▸ R.readPoint_mem n x')

def read : C(X,Y) := by
  refine ⟨R.readPoint, continuous_of_isClosed_graph ?_⟩
  have heq : R.readPoint.graph = ⋂ n, R.graph n := by
    ext ⟨x,y⟩
    change R.readPoint x = y ↔ (x,y) ∈ ⋂ n, R.graph n
    exact ⟨fun h => mem_iInter.mpr (fun n => h ▸ R.readPoint_mem n x),
      fun h => R.readPoint_eq x (fun n => mem_iInter.mp h n)⟩
  rw [heq]
  exact isClosed_iInter R.closed

theorem read_closedEmbedding [CompactSpace X] : IsClosedEmbedding R.read :=
  R.read.continuous.isClosedEmbedding R.readPoint_injective

/-- If a finite mark is kept in the graph at every subsequent stage,
it is read exactly by the compact map. -/
theorem read_of_cofinal (x : X) (y : Y) (m : ℕ)
    (h : ∀ n, m ≤ n → (x,y) ∈ R.graph n) : R.read x = y :=
  R.readPoint_eq x fun n => R.nested (le_max_right m n) (h (max m n) (le_max_left m n))

/-- Actual test input: every stage of the readout fixes one whole compact space. -/
def fixedOn (X : Type) [MetricSpace X] : FiniteReads X X where
  graph _ := id.graph
  closed _ := isClosed_diagonal
  nested := fun _ _ _ => subset_rfl
  total _ x := ⟨x,rfl⟩
  small := by
    intro x ε he
    refine ⟨0, ?_⟩
    intro y z hy hz
    change x = y at hy
    change x = z at hz
    rwa [← hy, ← hz, dist_self]
  separates := by
    intro x x' hn
    refine ⟨0, ?_⟩
    intro y hy hz
    exact hn (hy.trans hz.symm)

theorem fixedOn_read (y : Y) : (fixedOn Y).read y = y :=
  (fixedOn Y).readPoint_eq y (fun _ => rfl)

end FiniteReads

end Poincare4D.R10F.R41
