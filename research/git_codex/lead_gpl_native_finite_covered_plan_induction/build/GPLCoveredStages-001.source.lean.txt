import GPLCoveredStageStatements
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {K : OriginalIncidenceCover P} {cores : OriginalIncidenceCores K}
  {F₀ : PreparedCoreFamily P P cores.protectedCore}
  {upper δ₀ ε : ℝ} {j : ℕ}

/-- A budget from the positive closed-core gap, the protected family's gap
and the requested tolerance. The original cover gap bounds every plan. -/
def chooseCoveredPlanBudget (cores : OriginalIncidenceCores K)
    (F₀ : PreparedCoreFamily P P cores.protectedCore) (upper : ℝ) (hu : 0 < upper) :
    CoveredPlanBudget cores F₀ upper := by
  let r := min cores.δ (min F₀.δ upper)
  have hr : 0 < r := lt_min cores.positive (lt_min F₀.positive hu)
  have h₁ : r ≤ cores.δ := min_le_left _ _
  have h₂ : r ≤ F₀.δ := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : r ≤ upper := (min_le_right _ _).trans (min_le_right _ _)
  have hs : r / 2 < r := by linarith
  exact ⟨r / 2, half_pos hr, hs.trans_le h₁, hs.trans_le h₂,
    fun i => hs.trans_le (h₁.trans (cores.within_cover.trans (K.within_plans i))),
    hs.trans_le h₃⟩

theorem CoveredPlanBudget.ε_pos (d : CoveredPlanBudget cores F₀ upper) : 0 < d.ε :=
  div_pos d.positive (by positivity)

theorem CoveredPlanBudget.prefix_lt (d : CoveredPlanBudget cores F₀ upper)
    {j : ℕ} (hj : j ≤ K.n) : (j : ℝ) * d.ε < d.B := by
  have h : (j : ℝ) ≤ (K.n : ℝ) := by exact_mod_cast hj
  have hn : 0 < (K.n : ℝ) + 1 := by positivity
  calc
    (j : ℝ) * d.ε ≤ (K.n : ℝ) * d.ε := mul_le_mul_of_nonneg_right h d.ε_pos.le
    _ < ((K.n : ℝ) + 1) * d.ε := mul_lt_mul_of_pos_right (by linarith) d.ε_pos
    _ = d.B := by
      unfold CoveredPlanBudget.ε
      field_simp

/-- At stage zero the native Problem and marked maps are literally original. -/
def CoveredPlanStage.initial (cores : OriginalIncidenceCores K)
    (F₀ : PreparedCoreFamily P P cores.protectedCore) (ε : ℝ) :
    CoveredPlanStage cores F₀.δ ε 0 where
  j_le := Nat.zero_le _
  map := f
  immersion := S
  problem := P
  state := CumulativeWindowState.initial P
  protectedFamily := F₀
  processed := fun i => Fin.elim0 i
  protected_gap := rfl
  processed_gap := fun i => Fin.elim0 i
  forward_bound := by
    let : MetricSpace M.Space := D.metric
    intro y
    change dist y y ≤ ((0 : ℕ) : ℝ) * ε
    simp
  inverse_bound := by
    let : MetricSpace M.Space := D.metric
    intro y
    change dist y y ≤ ((0 : ℕ) : ℝ) * ε
    simp
  support_prefix := by simp [CumulativeWindowState.initial]

/-- Disjoint sum of the protected indices and a dependent disjoint union
of the indices of all processed core families. -/
def CoveredPlanStage.TileIndex (V : CoveredPlanStage cores δ₀ ε j) : Type :=
  Fin V.protectedFamily.n ⊕ (Σ i : Fin j, Fin (V.processed i).n)

instance (V : CoveredPlanStage cores δ₀ ε j) : Fintype V.TileIndex :=
  inferInstanceAs (Fintype (Fin V.protectedFamily.n ⊕ (Σ i : Fin j, Fin (V.processed i).n)))

def CoveredPlanStage.tileCount (V : CoveredPlanStage cores δ₀ ε j) : ℕ :=
  Fintype.card V.TileIndex

def CoveredPlanStage.tileEquiv (V : CoveredPlanStage cores δ₀ ε j) :
    V.TileIndex ≃ Fin V.tileCount :=
  Fintype.equivFin V.TileIndex

def CoveredPlanStage.tileAt (V : CoveredPlanStage cores δ₀ ε j) :
    V.TileIndex → PreparedTile V.immersion T D
  | Sum.inl i => V.protectedFamily.tile i
  | Sum.inr p => (V.processed p.1).tile p.2

def CoveredPlanStage.inputs (V : CoveredPlanStage cores δ₀ ε j) :
    Fin V.tileCount → PreparedTile V.immersion T D :=
  V.tileAt ∘ V.tileEquiv.symm

def CoveredPlanStage.protectedIndex (V : CoveredPlanStage cores δ₀ ε j) :
    Fin V.protectedFamily.n → Fin V.tileCount :=
  fun i => V.tileEquiv (Sum.inl i)

def CoveredPlanStage.processedIndex (V : CoveredPlanStage cores δ₀ ε j) (i : Fin j) :
    Fin (V.processed i).n → Fin V.tileCount :=
  fun k => V.tileEquiv (Sum.inr ⟨i, k⟩)

theorem CoveredPlanStage.inputs_protected (V : CoveredPlanStage cores δ₀ ε j)
    (i : Fin V.protectedFamily.n) :
    V.inputs (V.protectedIndex i) = V.protectedFamily.tile i := by
  exact congrArg V.tileAt (V.tileEquiv.symm_apply_apply (show V.TileIndex from Sum.inl i))

theorem CoveredPlanStage.inputs_processed (V : CoveredPlanStage cores δ₀ ε j)
    (i : Fin j) (k : Fin (V.processed i).n) :
    V.inputs (V.processedIndex i k) = (V.processed i).tile k := by
  exact congrArg V.tileAt (V.tileEquiv.symm_apply_apply (show V.TileIndex from Sum.inr ⟨i, k⟩))

/-- A selected actual step advances the dependent state, transferring all
the old families and adding the one at the literal next original index. -/
def CoveredPlanStage.advance (V : CoveredPlanStage cores δ₀ ε j) (hj : j < K.n)
    (W : PlannedSardStep (K.plan ⟨j, hj⟩) V.state V.inputs ((j : ℝ) * ε) ε)
    (Fnew : PreparedCoreFamily P W.refreshed.problem (cores.core ⟨j, hj⟩))
    (hnew : Fnew.δ = (K.plan ⟨j, hj⟩).δ) :
    CoveredPlanStage cores δ₀ ε (j + 1) where
  j_le := Nat.succ_le_of_lt hj
  map := moved (W.family.lift W.v 1) V.map
  immersion := W.immersion
  problem := W.refreshed.problem
  state := W.cumulative
  protectedFamily := V.protectedFamily.after_step W V.protectedIndex V.inputs_protected
  processed := Fin.lastCases Fnew
    (fun i => (V.processed i).after_step W (V.processedIndex i) (V.inputs_processed i))
  protected_gap := V.protected_gap
  processed_gap := by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.lastCases_last]
      exact hnew
    · rw [Fin.lastCases_castSucc]
      exact V.processed_gap k
  forward_bound := by
    intro y
    have h := W.cumulative_small y
    rw [Nat.cast_succ]
    linarith [W.step_requested]
  inverse_bound := by
    intro y
    have h := W.cumulative_inverse_small y
    rw [Nat.cast_succ]
    linarith [W.step_requested]
  support_prefix := by
    rw [W.support_union, V.support_prefix]
    ext y
    constructor
    · intro hy
      rcases hy with hy | hy
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨i.castSucc, hi⟩
      · exact mem_iUnion.mpr ⟨Fin.last j, hy⟩
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      revert hi
      refine Fin.lastCases (fun h => Or.inr h) (fun k h => Or.inl (mem_iUnion.mpr ⟨k,h⟩)) i

end Poincare4D.GPL.Global
