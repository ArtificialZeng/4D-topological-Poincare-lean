import H1HandleTargetR21

/-!
# Handle sub-leaf r2.1 — PROVED re-exports
* HA0a ∧ HA0b ∧ HA0c ⇒ HA0 (r2.1); HA0 (r2.1) ∧ HA1 (r2.1) ∧ HA2a ∧ HA2b ⇒ `handleNeatTargetR2 U .attach`.
* `improveTarget_of_geometryIf`; I4 with the explicit Q4 hypothesis `stagesMeetFrontier R`.
* `improveTargets_of_splitR21`: all five leaves from I1, HA0a–c, HA1, HA2a, HA2b, the weak geometry
  statements and `stagesMeetFrontier R`.
Original theorem INCOMPLETE.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem handleModelExistsTargetR21_of_split (ha : handleCollarTarget U) (hb : handleTubularTarget U)
    (hc : handleNormalFormTarget U) : handleModelExistsTargetR21 U := by
  intro X N j S hd O hO hcore
  obtain ⟨C⟩ := ha X N j S hd O hO hcore
  obtain ⟨T⟩ := hb X N j S hd O C
  exact hc X N j S hd O C T

theorem handleNeatTargetR2_attach_of_splitR21 (h0 : handleModelExistsTargetR21 U)
    (h1 : handleNeatModelTargetR21 U) (h2a : modelRetractTarget) (h2b : handleGlueTarget U) :
    handleNeatTargetR2 U .attach := by
  intro X N j S hd O hO hc
  obtain ⟨M⟩ := h0 X N j S hd O hO hc
  obtain ⟨hcl, ⟨NY⟩⟩ := h1 X N j S O M
  obtain ⟨Res, -⟩ := h2b h2a X N j S O M.toHandleModel hcl NY
  exact ⟨Res⟩

/-- The r2 HA1 (over models without inverse) implies the r2.1 HA1. -/
theorem handleNeatModelTargetR21_of_R2 (h : handleNeatModelTarget U) : handleNeatModelTargetR21 U :=
  fun X N j S O M => h X N j S O M.toHandleModel

theorem minusSide_congr {m n : ℕ} (h : m % 2 = n % 2) : minusSide m = minusSide n := by
  unfold minusSide; rw [h]

/-- PROVED: geometry with an input condition, plus the condition on all stage tails, gives the
leaf. The condition may depend on the index only through its parity. -/
theorem improveTarget_of_geometryIf (R : OriginalRealization U) (k : ℕ) (C : ℕ → Set (W U) → Prop)
    (prog : Program U) (hrun : Runs prog)
    (hpar : ∀ m n X, m % 2 = n % 2 → C m X → C n X)
    (hC : ∀ (T : ProtectedTails R) (m : ℕ), 0 < m → C m (T.tail m))
    (hG : improvementGeometryIf R k C prog) : improveTarget R k := by
  intro T hT
  obtain ⟨d, hG⟩ := hG
  have key : ∀ n, ∃ Y : Set (W U), ∃ b : ℕ, T.provenance.hi (n + 2*d) ≤ b ∧
      (0 < n → IsClosed Y ∧ Nonempty (NeatFrontier U Y) ∧
        Y \ band R (T.provenance.lo (n + 2*d) - d) b =
          T.tail (n + 2*d) \ band R (T.provenance.lo (n + 2*d) - d) b ∧
        InvUpTo (k+1) n Y) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨univ, _, le_rfl, fun h => absurd h (lt_irrefl 0)⟩
    · have hs : 0 < n + 2*d := by omega
      have hlo : n + 2*d ≤ T.provenance.lo (n + 2*d) := T.provenance.le_lo _
      have hm : T.provenance.lo (n + 2*d) - d + d = T.provenance.lo (n + 2*d) := by omega
      obtain ⟨b, hb, hp⟩ := hG (T.provenance.lo (n + 2*d) - d) n hn (T.tail (n + 2*d))
        (T.neat _ hs) (T.closed _) ((hT _ hs).congr_parity (by omega))
        (hpar _ _ _ (by omega) (hC T _ hs))
        (fun x hx => by
          change R.inputs.level (T.provenance.lo (n + 2*d) - d + d) < R.function x
          rw [hm]; exact T.provenance.above hs hx)
        (T.provenance.hi (n + 2*d)) (fun x hx => T.provenance.deep hs hx)
      obtain ⟨Y, NY, hc, ho, hI⟩ := hrun _ _ _ _ hp
      exact ⟨Y, b, hb, fun _ => ⟨hc, ⟨NY⟩, ho, hI⟩⟩
  choose Y b hb hY using key
  refine ⟨{
    sel := fun n => n + 2*d
    sel_strict := fun x y hxy => by dsimp; omega
    sel_parity := fun n => by omega
    tail := Y
    a := fun n => T.provenance.lo (n + 2*d) - d
    b := b
    a_le := fun n => Nat.sub_le _ _
    le_b := hb
    a_unbounded := fun c => ⟨c, fun n hn => by
      have := T.provenance.le_lo (n + 2*d); omega⟩
    closed := fun n hn => (hY n hn).1
    neat := fun n hn => Classical.choice (hY n hn).2.1
    outside := fun n hn => (hY n hn).2.2.1 }, fun n hn => (hY n hn).2.2.2⟩

theorem improvementGeometryIf_mono {R : OriginalRealization U} {k : ℕ} {C : ℕ → Set (W U) → Prop}
    {p p' : Program U} (hpp : ∀ B X N Q, p B X N Q → p' B X N Q)
    (h : improvementGeometryIf R k C p) : improvementGeometryIf R k C p' := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d, fun m n hn X N hX hI hc hlo h' hhi => ?_⟩
  obtain ⟨b, hb, hp⟩ := hd m n hn X N hX hI hc hlo h' hhi
  exact ⟨b, hb, hpp _ _ _ _ hp⟩

/-- The r2 I4 statement (no Q4 hypothesis) implies the r2.1 one. -/
theorem i4GeometryR21_of_R2 (R : OriginalRealization U) (h : i4GeometryR2 R) : i4GeometryR21 R := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, fun m n hn X N hX hI _ hlo h' hhi => hd m n hn X N hX hI hlo h' hhi⟩

theorem improveTarget_three_of_R21 (R : OriginalRealization U) (hC : stagesMeetFrontier R)
    (hG : i4GeometryR21 R) : improveTarget R 3 :=
  improveTarget_of_geometryIf R 3 _ _ (runs_seqR2 _)
    (fun m n X h hX => by
      show ComponentsMeetFrontier U (minusSide n) X
      rw [← minusSide_congr h]; exact hX) hC hG

theorem improveTarget_three_of_WR21 (R : OriginalRealization U) (h : handleNeatTargetR2 U .attach)
    (hC : stagesMeetFrontier R) (hG : i4GeometryWR21 R) : improveTarget R 3 :=
  improveTarget_three_of_R21 R hC (improvementGeometryIf_mono (seqR2_of_seqW h _) hG)

/-- ALL FIVE LEAVES, r2.1: I1, HA0a–c, HA1 (r2.1), HA2a, HA2b, the weak I2/I3/I5 geometry, the
weak r2.1 I4 geometry and the Q4 condition. -/
theorem improveTargets_of_splitR21 (R : OriginalRealization U) (h0 : improveTarget R 0)
    (ha : handleCollarTarget U) (hb : handleTubularTarget U) (hc : handleNormalFormTarget U)
    (h1 : handleNeatModelTargetR21 U) (h2a : modelRetractTarget) (h2b : handleGlueTarget U)
    (g2 : i2GeometryW R) (g3 : i3GeometryW R) (g4 : i4GeometryWR21 R) (g5 : i5GeometryW R)
    (hC : stagesMeetFrontier R) : ∀ k, k < 5 → improveTarget R k := by
  have h := handleNeatTargetR2_attach_of_splitR21 (handleModelExistsTargetR21_of_split ha hb hc) h1 h2a h2b
  intro k hk
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact improveTarget_one_of_W R h g2
  | 2, _ => exact improveTarget_two_of_W R h g3
  | 3, _ => exact improveTarget_three_of_WR21 R h hC g4
  | 4, _ => exact improveTarget_four_of_W R h g5

end Poincare4D.H1.Handle
