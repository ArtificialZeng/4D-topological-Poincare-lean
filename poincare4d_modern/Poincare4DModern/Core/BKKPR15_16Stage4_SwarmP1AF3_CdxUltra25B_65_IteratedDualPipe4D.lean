import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_60_StageAwareLocalPipe4D

/-! Finite iterative application of the actual dual-piping operation
against one fixed cap. Relative control, fixed half-collar and all
prescribed obstacle clearance survive each step. A fresh geometric
dual and corridor must be provided on the current cap after each
repair; an initial dual is not asserted to remain valid indefinitely. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {b_F b_D : FramedDiskBoundary M K}
  (F : SmoothCap4D b_F)

def cdxUltra25B_pipeHitPairs (D : SmoothCap4D b_D) : Set (ClosedD2 × ClosedD2) :=
  {p | D.disc.core p.1 = F.disc.core p.2}

/-- Control contract for an intermediate moving cap, relative to the
one originally chosen cap. -/
def CdxUltra25BPipeAdmissible (D₀ D : SmoothCap4D b_D)
    (Z : Set M) (r : M → HalfLine) (η : ControlRadius) : Prop :=
  (∀ p : StandardHandle, (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      D.disc.framing p = D₀.disc.framing p) ∧
  HasControlDiameter r η (Set.range D.disc.framing) ∧
  (∀ u : ClosedD2, ‖u.1‖ < 1/2 → D.disc.core u ∉ Z)

/-- Strict decrease of the actual finite parameter-hit set is enough
to finish a sequence of genuine smooth geometric-dual pipe repairs
against a fixed target. This proves neither mutual injectivity of
other caps nor finiteness of new self-hits. -/
theorem cdxUltra25B_iteratedDualPipe_clear_fixedCap
    (orient : SmoothOrientation4D M) (D₀ : SmoothCap4D b_D)
    (Z : Set M) (r : M → HalfLine) (η : ControlRadius)
    (hInit : CdxUltra25BPipeAdmissible D₀ D₀ Z r η)
    (hFin : (cdxUltra25B_pipeHitPairs F D₀).Finite)
    (hPlan : ∀ D : SmoothCap4D b_D,
      CdxUltra25BPipeAdmissible D₀ D Z r η →
      cdxUltra25B_pipeHitPairs F D ⊆ cdxUltra25B_pipeHitPairs F D₀ →
      (cdxUltra25B_pipeHitPairs F D).Nonempty →
      ∃ T : CdxUltra25BLocalDualPipePlan orient F D Z,
        HasControlDiameter r η
          (Set.range D.disc.framing ∪ Set.range F.disc.framing ∪ Set.range T.g.framing)) :
    ∃ D : SmoothCap4D b_D, CdxUltra25BPipeAdmissible D₀ D Z r η ∧
      Disjoint (Set.range D.disc.core) (Set.range F.disc.core) := by
  let H := cdxUltra25B_pipeHitPairs F D₀
  have hMain (n : ℕ) : ∀ D : SmoothCap4D b_D,
      CdxUltra25BPipeAdmissible D₀ D Z r η →
      cdxUltra25B_pipeHitPairs F D ⊆ H →
      (cdxUltra25B_pipeHitPairs F D).ncard = n →
      ∃ D' : SmoothCap4D b_D, CdxUltra25BPipeAdmissible D₀ D' Z r η ∧
        Disjoint (Set.range D'.disc.core) (Set.range F.disc.core) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro D hAdm hSub hn
      by_cases hEmpty : cdxUltra25B_pipeHitPairs F D = ∅
      · refine ⟨D,hAdm,Set.disjoint_left.mpr ?_⟩
        rintro m ⟨u,hu⟩ ⟨v,hv⟩
        have h : (u,v) ∈ cdxUltra25B_pipeHitPairs F D := hu.trans hv.symm
        rwa [hEmpty] at h
      · obtain ⟨T,hDiam⟩ := hPlan D hAdm hSub (Set.nonempty_iff_ne_empty.mpr hEmpty)
        obtain ⟨D',ρ,_,_,hCol,hSmall,hClear,_,_,hStrict⟩ :=
          cdxUltra25B_localDualPipe_remove_hit orient F D Z T hAdm.2.2 r η hDiam
        have hAdm' : CdxUltra25BPipeAdmissible D₀ D' Z r η :=
          ⟨fun p hp => (hCol p hp).trans (hAdm.1 p hp),hSmall,hClear⟩
        have hs : cdxUltra25B_pipeHitPairs F D' ⊂ cdxUltra25B_pipeHitPairs F D := hStrict
        have hLt : (cdxUltra25B_pipeHitPairs F D').ncard < n := by
          rw [← hn]
          exact Set.ncard_lt_ncard hs (hFin.subset hSub)
        exact ih _ hLt D' hAdm' (hs.subset.trans hSub) rfl
  exact hMain _ D₀ hInit subset_rfl rfl

#print axioms cdxUltra25B_pipeHitPairs
#print axioms CdxUltra25BPipeAdmissible
#print axioms cdxUltra25B_iteratedDualPipe_clear_fixedCap
end Poincare4DModern.Core
