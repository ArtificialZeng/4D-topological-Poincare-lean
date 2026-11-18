import GPLPlannedCoreTiles
import GPLProtectedCoreTiles

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space} {C : CommonCapture P x}
  {L : FixedChartPlan C} {R : CumulativeWindowState P Q} {K : Set M.Space}

private theorem original_gap_of_marked_hit (R : MarkedWindowRefresh P Q) {δ : ℝ}
    (hmove : ∀ y, D.metric.dist (R.H y) y < δ) (a : A) (b : B)
    (h : f' a = g b) : D.metric.dist (M.into (f a)) (M.into (g b)) < δ := by
  let : MetricSpace M.Space := D.metric
  have hy : R.H (M.into (f a)) = M.into (g b) :=
    (R.point a).symm.trans (congrArg M.into h)
  change dist (M.into (f a)) (M.into (g b)) < δ
  rw [dist_comm, ← hy]
  exact hmove _

/-- Any sufficiently small actual marked hit on this stationary core
has its literal parameters in one of the family's prepared records. -/
theorem PreparedCoreFamily.covers_marked_hit (F : PreparedCoreFamily P Q K)
    (R : MarkedWindowRefresh P Q) (hmove : ∀ y, D.metric.dist (R.H y) y < F.δ)
    (a : A) (b : B) (hb : M.into (g b) ∈ K) (hab : f' a = g b) :
    ∃ i, (F.tile i).carries a b :=
  F.covers a b hb (original_gap_of_marked_hit R hmove a b hab)

/-- Carry a core family forward using the actual refreshed tiles of a later
step. The index map allows the step to preserve other core families too. -/
def PreparedCoreFamily.after_step {n : ℕ} {I : Fin n → PreparedTile S' T D} {b ε : ℝ}
    (F : PreparedCoreFamily P Q K) (W : PlannedSardStep L R I b ε)
    (idx : Fin F.n → Fin n) (hidx : ∀ i, I (idx i) = F.tile i) :
    PreparedCoreFamily P W.refreshed.problem K where
  n := F.n
  tile := fun i => W.tiles (idx i)
  δ := F.δ
  positive := F.positive
  covers := by
    intro a b hb hnear
    obtain ⟨i, hi⟩ := F.covers a b hb hnear
    refine ⟨i, ?_⟩
    have hs := W.tiles_same (idx i)
    rw [hidx i] at hs
    obtain ⟨hpairs, hsecond, hcenter, _, _⟩ := hs
    have hchart : W.immersion.source.chart (W.tiles (idx i)).first.center =
        S'.source.chart (F.tile i).first.center := by
      rw [W.refreshed.same_source, hcenter]
    change (W.tiles (idx i)).carries a b
    unfold PreparedTile.carries at hi ⊢
    rwa [hchart, hsecond, hpairs]

/-- The same actual preservation input also gives native transversality of
every later terminal hit on a core. -/
theorem PreparedCoreFamily.transverse_after_step {n : ℕ} {I : Fin n → PreparedTile S' T D}
    {b ε : ℝ} (F : PreparedCoreFamily P Q K) (W : PlannedSardStep L R I b ε)
    (idx : Fin F.n → Fin n) (hidx : ∀ i, I (idx i) = F.tile i)
    (hmove : ∀ y, D.metric.dist (W.cumulative.mark.H y) y < F.δ)
    (a : A) (b : B) (hb : M.into (g b) ∈ K) (hab : moved (W.family.lift W.v 1) f' a = g b) :
    TransverseAt W.immersion T a b := by
  have hnear := original_gap_of_marked_hit W.cumulative.mark hmove a b hab
  obtain ⟨i, hi⟩ := F.covers a b hb hnear
  have hs := (W.stability W.v W.vector_small).2 (idx i)
  rw [hidx i] at hs
  have hn := (F.tile i).native_of_preserves W.family.variation W.v hs
  rw [W.family.lift_terminal W.v] at hn
  let u := S'.source.chart (F.tile i).first.center
  let w := T.source.chart (F.tile i).second.center
  have h := hn W.immersion W.refreshed.same_source (u a, w b) hi.2.2
  change (moved (W.family.lift W.v 1) f' (u.symm (u a)) = g (w.symm (w b)) →
    TransverseAt W.immersion T (u.symm (u a)) (w.symm (w b))) at h
  rw [u.left_inv hi.1, w.left_inv hi.2.1] at h
  exact h hab

/-- Combine the original closed-core localization with all current families.
A common displacement tolerance below the finitely many family gaps suffices. -/
theorem OriginalIncidenceCores.covers_current_hit {O : OriginalIncidenceCover P}
    (cores : OriginalIncidenceCores O) (F₀ : PreparedCoreFamily P Q cores.protectedCore)
    (F : ∀ i, PreparedCoreFamily P Q (cores.core i))
    (R₀ : MarkedWindowRefresh P Q) {δ : ℝ}
    (hδ : δ ≤ cores.δ) (hδ₀ : δ ≤ F₀.δ) (hδF : ∀ i, δ ≤ (F i).δ)
    (hmove : ∀ y, D.metric.dist (R₀.H y) y < δ) (a : A) (b : B) (hab : f' a = g b) :
    (∃ j, (F₀.tile j).carries a b) ∨ ∃ i j, ((F i).tile j).carries a b := by
  rcases cores.localizes_hit R₀ (fun y => (hmove y).trans_le hδ) a b hab with h₀ | ⟨i, hi⟩
  · exact Or.inl (F₀.covers_marked_hit R₀ (fun y => (hmove y).trans_le hδ₀) a b h₀ hab)
  · obtain ⟨j, hj⟩ := (F i).covers_marked_hit R₀ (fun y => (hmove y).trans_le (hδF i)) a b hi hab
    exact Or.inr ⟨i, j, hj⟩

end Poincare4D.GPL.Global
