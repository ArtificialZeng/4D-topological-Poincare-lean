import I4SRankDrop
import I4CReductionR23
import I4CFrontierCount

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The band information needed at each stage of the fixed-upper-bound
induction. The source band may increase while the output band stays fixed. -/
def Stage2BandState (R : OriginalRealization U) (m n b₂ : ℕ) (X : Set (W U)) : Prop :=
  ∃ b₁ : ℕ, b₁ ≤ b₂ ∧ frontier X ⊆ band R m b₁ ∧ originalTail R b₁ ⊆ X ∧
    I4ArchFree (minusSide n) X ∧
    BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X

/-- The geometric residue for a fixed-band single-interior-handle proof.
The quotient certificate refers to an actual member of a spanning set.
The new band state makes the next single step applicable. -/
def I4Stage2ControlledGeneratorStep (R : OriginalRealization U) : Prop :=
  ∀ (m n b₂ : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    X ⊆ {x | R.inputs.level m < R.function x} → InvUpTo 3 n X →
    ComponentsMeetFrontier U (minusSide n) X → FrontierComponentsMeetSide U (minusSide n) X →
    Stage2BandState R m n b₂ X →
    ¬ Subsingleton (integralRelativeHomology 2 (minusBoundary n X)) →
    ∀ s : Finset (integralRelativeHomology 2 (minusBoundary n X)), s.Nonempty →
      Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) = ⊤ →
      ∃ g ∈ s, ∃ S : Fin 1 → HandleSiteR2 X N .subtract,
        (S 0).k = 2 ∧ (S 0).placement = .interior ∧
        ∃ O : Set (W U), IsOpen O ∧ (S 0).disk ⊆ O ∧
          closure O ⊆ band R m b₂ ∩ interiorStratum U ∧
          ∀ Res : HandleResultR2 X N .subtract S O,
            integralRelativeHomologyMap 2 (ContinuousMap.id X)
              (subset_minusBoundary_traceMinus n Res.nested) g = 0 ∧
            Stage2BandState R m n b₂ Res.tail

/-- Every R23 input has the precise band state used by the induction. -/
theorem stage2BandState_of_r23_input (R : OriginalRealization U) {m n b₁ b₂ : ℕ} {X : Set (W U)}
    (hbb : b₁ ≤ b₂) (hfr : frontier X ⊆ band R m b₁) (hdeep : originalTail R b₁ ⊆ X)
    (hAF : I4ArchFree (minusSide n) X)
    (hPi : BandRelPi1From (minusSide n) (band R m b₁) (band R m b₂) X) :
    Stage2BandState R m n b₂ X := ⟨b₁,hbb,hfr,hdeep,hAF,hPi⟩

/-- The single-step geometric residue suffices, with the uniform length
chosen to be the supplied generator bound. Every nonempty step has one site. -/
theorem i4Stage2ArchFreeR23_of_controlled_generator_step (R : OriginalRealization U)
    (hStep : I4Stage2ControlledGeneratorStep R) : I4Stage2ArchFreeR23 R := by
  classical
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun j => (R.inputs.lower j).trans (R.inputs.upper j))
  intro m n b₁ b₂ r hn hbb
  have hRun : ∀ (k : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      X ⊆ {x | R.inputs.level m < R.function x} → InvUpTo 3 n X →
      ComponentsMeetFrontier U (minusSide n) X → FrontierComponentsMeetSide U (minusSide n) X →
      Stage2BandState R m n b₂ X → H2GenBound n k X →
      iterProg (stepW i4AllowedR22) k (band R m b₂) X N (fun Y _ => InvUpTo 4 n Y) := by
    intro k
    induction k with
    | zero =>
      intro X N _ _ hInv _ _ _ hRank
      exact stage2_zero_rank N hInv hRank 0
    | succ k ih =>
      intro X N hX hAbove hInv hMeet hFront hState ⟨s,hs,hspan⟩
      by_cases hSub : Subsingleton (integralRelativeHomology 2 (minusBoundary n X))
      · exact stage2_zero_rank N hInv ((h2GenBound_zero_iff n X).mpr hSub) (k+1)
      have he : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h =>
        hSub ((h2GenBound_zero_iff n X).mp ⟨s,by simp [h],hspan⟩))
      obtain ⟨g,hg,S,hk,hp,O,hO,hSO,hCl,hRes⟩ :=
        hStep m n b₂ hn X N hX hAbove hInv hMeet hFront hState hSub s he hspan
      have hOB : O ⊆ band R m b₂ := (subset_closure.trans hCl).trans inter_subset_left
      have hOI : O ⊆ interiorStratum U := (subset_closure.trans hCl).trans inter_subset_right
      refine ⟨.subtract,1,S,fun i => ⟨rfl,Or.inr (Subsingleton.elim i 0 ▸ hk)⟩,
        fun i j hij => False.elim (hij (Subsingleton.elim i j)),O,hO,
        fun i => Subsingleton.elim i 0 ▸ hSO,hOB,?_⟩
      intro Res
      obtain ⟨hkill,hNext⟩ := hRes Res
      have hK : IsCompact (frontier Res.tail) := by
        obtain ⟨b',_,_,hdeep',_,_⟩ := hNext
        exact isCompact_frontier_of_compactCompl (isCompact_compactCompl_of_deep R (h := b') hdeep')
      have hRank : H2GenBound n k Res.tail :=
        h2GenBound_drop_of_single_interior_kill n N hp hk
          (hCl.trans inter_subset_right) Res hK s hs hspan hg hkill
      exact ih Res.tail Res.neat Res.closed (Res.nested.trans hAbove)
        (invUpTo_three_of_single_interior_subtract R hX hp hOB Res hInv)
        (single_interior_componentsMeetFrontier hOI Res hMeet)
        (frontierComponentsMeetSide_of_single_interior_subtract N hp Res hFront)
        hNext hRank
  refine ⟨r,fun Y NY hY hAbove hfr hdeep hInv hMeet hFront hAF hGen hPi => ?_⟩
  exact hRun r Y NY hY hAbove hInv hMeet hFront
    (stage2BandState_of_r23_input R hbb hfr hdeep hAF hPi) hGen

end Poincare4D.H1.Handle.I4S
