import I4TRankStep

/-!
# LEAD-R17-H1-I4S2: placement-free rank tracking and a per-class route-B leaf

* `h2GenBound_drop_of_kill_surjective`: for ANY subtraction batch (any placements), if the
  trace quotient is surjective and kills a member of a spanning set, the generator bound
  drops by one.  (The R16 drop lemma was proved only for one interior two-handle.)
* `I4Stage2ClassKillStep R` (NEW, open, per-class form for route B): every class of an
  admissible tail is killed by one allowed step in the fixed band whose trace quotient is
  surjective and whose results are again admissible.  No spanning set appears.
* `rank_drop_step_of_class_kill_step`: it implies `I4Stage2RankDropStep R`, hence (by
  `i4Stage2ArchFreeR23_of_rank_drop_step`) the frozen Stage 2 target.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Rank decrease for an arbitrary subtraction batch, from kill + surjectivity. -/
theorem h2GenBound_drop_of_kill_surjective (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract} {O : Set (W U)}
    (Res : HandleResultR2 X N .subtract S O) (hK : IsCompact (frontier Res.tail)) {r : ℕ}
    (s : Finset (integralRelativeHomology 2 (minusBoundary n X))) (hs : s.card ≤ r + 1)
    (hspan : Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) = ⊤)
    {g : integralRelativeHomology 2 (minusBoundary n X)} (hg : g ∈ s)
    (hsurj : Surjective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested)))
    (hkill : integralRelativeHomologyMap 2 (ContinuousMap.id X)
        (subset_minusBoundary_traceMinus n Res.nested) g = 0) :
    H2GenBound n r Res.tail := by
  let e := LinearEquiv.ofBijective _
    (i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hK)
  let q₀ := integralRelativeHomologyMap 2 (ContinuousMap.id X)
    (subset_minusBoundary_traceMinus n Res.nested)
  let q := e.symm.toLinearMap.comp q₀
  have hq : Surjective q := e.symm.surjective.comp hsurj
  have hgq : q g = 0 := by
    change e.symm (q₀ g) = 0
    rw [show q₀ g = 0 from hkill, map_zero]
  exact finite_span_drop_of_surjective q hq s hs hspan hg hgq

/-- The admissible state without the rank bound. -/
def Stage2Core (R : OriginalRealization U) (m n b₂ : ℕ) (Y : Set (W U)) : Prop :=
  IsClosed Y ∧ Y ⊆ {x | R.inputs.level m < R.function x} ∧ InvUpTo 3 n Y ∧
    ComponentsMeetFrontier U (minusSide n) Y ∧ FrontierComponentsMeetSide U (minusSide n) Y ∧
    Stage2BandState R m n b₂ Y

/-- Per-class route-B leaf (NEW, open): every class is killed by one allowed step
(any placement, any disjoint batch) in the fixed band, with surjective trace quotient,
and every result is again admissible. -/
def I4Stage2ClassKillStep (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    Stage2Core R m n b₂ X → (∃ r, H2GenBound n r X) →
    ∀ g : integralRelativeHomology 2 (minusBoundary n X),
      ∃ (j : ℕ) (S : Fin j → HandleSiteR2 X N .subtract),
        (∀ i, i4AllowedR22 .subtract (S i).placement (S i).k) ∧
        Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) ∧
        ∃ O : Set (W U), IsOpen O ∧ (∀ i, (S i).disk ⊆ O) ∧ O ⊆ band R m b₂ ∧
          ∀ Res : HandleResultR2 X N .subtract S O,
            Surjective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
              (subset_minusBoundary_traceMinus n Res.nested)) ∧
            integralRelativeHomologyMap 2 (ContinuousMap.id X)
              (subset_minusBoundary_traceMinus n Res.nested) g = 0 ∧
            Stage2Core R m n b₂ Res.tail

/-- The per-class leaf implies the rank-drop residue. -/
theorem rank_drop_step_of_class_kill_step (R : OriginalRealization U)
    (hKill : I4Stage2ClassKillStep R) : I4Stage2RankDropStep R := by
  classical
  intro m n b₂ k hn X N hS hSub
  obtain ⟨hX, hAbove, hInv, hMeet, hFront, hState, s, hs, hspan⟩ := hS
  have he : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h =>
    hSub ((h2GenBound_zero_iff n X).mp ⟨s, by simp [h], hspan⟩))
  obtain ⟨g, hg⟩ := he
  obtain ⟨j, S, hall, hdisj, O, hO, hSO, hOB, hRes⟩ :=
    hKill m n b₂ hn X N ⟨hX, hAbove, hInv, hMeet, hFront, hState⟩ ⟨k + 1, s, hs, hspan⟩ g
  refine ⟨.subtract, ⟨j, S, hall, hdisj, O, hO, hSO, hOB, fun Res => ?_⟩⟩
  obtain ⟨hsurj, hkg, hX', hAb', hInv', hMeet', hFront', hNext⟩ := hRes Res
  have hK : IsCompact (frontier Res.tail) := by
    obtain ⟨b', _, _, hdeep', _, _⟩ := hNext
    exact isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b') hdeep')
  exact ⟨hX', hAb', hInv', hMeet', hFront', hNext,
    h2GenBound_drop_of_kill_surjective n N Res hK s hs hspan hg hsurj hkg⟩

/-- Hence the frozen target from the per-class leaf. -/
theorem i4Stage2ArchFreeR23_of_class_kill_step (R : OriginalRealization U)
    (hKill : I4Stage2ClassKillStep R) : I4Stage2ArchFreeR23 R :=
  i4Stage2ArchFreeR23_of_rank_drop_step R (rank_drop_step_of_class_kill_step R hKill)

end Poincare4D.H1.Handle.I4T
