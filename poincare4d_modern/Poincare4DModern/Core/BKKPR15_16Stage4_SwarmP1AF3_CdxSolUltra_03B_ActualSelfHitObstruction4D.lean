import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RealWidePlanObstruction4D

/-!
# Obstruction to common ambient postcomposition on a fixed actual family

The equal-image obstruction is adapted from the independent read-only audit
`../tmp/independent-audit-20261208-v3b/FiberImageAudit.lean` (SelfHit and
RealCounterexample sections). We apply the compiled fixed-family obstruction
to both sides of the actual parallel handle. Every selection on that family
has an A self-hit and a B self-hit; no common postcomposition, even by an
arbitrary set map, separates either pair.

This rules out a specific global-ambient-push approach on fixed data only.
It does not rule out source-local replacement, excision, or choosing a
different generic family, and does not refute the enriched supply.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SelfHit

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {Idx : Type} {K_obs : Set M} {b : Idx → FramedDiskBoundary M K_obs}
  {C₀ : ∀ x, SmoothCap4D (b x)} {orient : SmoothOrientation4D M}
  {Z_open : Set M} {Z_core : Idx → Set M}
  {G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core}

/-- Postcomposing both sheets of a self-hit cannot remove their coincidence,
even for a postcomposition without smoothness or injectivity. -/
theorem cdxSolUltra_same_cap_postcomposition_preserves_actual_selfHit
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hself : (Sel.partner p.1 p.2).1 = p.1)
    (Ψ : M → M) (newCore : ClosedD2 → M)
    (hCore : ∀ w, newCore w = Ψ ((G.C p.1).disc.core w)) :
    newCore p.2.1 = newCore (Sel.partner p.1 p.2).2 := by
  rw [hCore, hCore]
  exact congrArg Ψ ((Sel.partner_hit p.1 p.2).trans
    (congrArg (fun x : Idx => (G.C x).disc.core (Sel.partner p.1 p.2).2) hself))

/-- Consequently no positive-radius neighbourhood of a selected self-hit
can satisfy a core-separation conclusion after common postcomposition. -/
theorem cdxSolUltra_same_cap_postcomposition_cannot_clear_actual_selfHit
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hself : (Sel.partner p.1 p.2).1 = p.1) {rad : ℝ} (hrad : 0 < rad)
    (Ψ : M → M) (newCore : ClosedD2 → M)
    (hCore : ∀ w, newCore w = Ψ ((G.C p.1).disc.core w)) :
    ¬ (∀ w : ClosedD2, (w : Euc 2) ∈ ball (p.2.1 : Euc 2) rad →
      newCore w ≠ newCore (Sel.partner p.1 p.2).2) := by
  intro hCleared
  exact hCleared p.2.1 (mem_ball_self hrad)
    (cdxSolUltra_same_cap_postcomposition_preserves_actual_selfHit Sel p hself Ψ newCore hCore)

end SelfHit

section ActualPreparedFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- A fixed actual prepared generic family on which all puncture selections
force a self-hit of each side, obstructing common ambient postcomposition
on each selected branch. No universal claim about other families is made. -/
def CdxSolUltraActualTwoSideSelfHitObstruction (η : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι) : Prop :=
  ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
    (oc : Sub24OutwardCaps Q hL) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
    (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)),
    Nonempty (Extra05EPunctureSelection G) ∧ ∀ Sel : Extra05EPunctureSelection G,
      ∀ side : Bool, ∃ p : S2BPuncIdx Sel, p.1.2.1.isRight = side ∧ (Sel.partner p.1 p.2).1 = p.1 ∧
        ∀ rad : ℝ, 0 < rad → ∀ (Ψ : M → M) (newCore : ClosedD2 → M),
          (∀ w, newCore w = Ψ ((G.C p.1).disc.core w)) →
          ¬ (∀ w : ClosedD2, (w : Euc 2) ∈ ball (p.2.1 : Euc 2) rad →
            newCore w ≠ newCore (Sel.partner p.1 p.2).2)

theorem cdxSolUltra_actual_both_sides_selfHit_no_common_postcomposition (η : ControlRadius) :
    CdxSolUltraActualTwoSideSelfHitObstruction η
      (a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))) := by
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,k,j,x,y,G,a,b,c,d,hprot,hε,hεA,hclear,hreserve,hgen,hpar,hx,hy,ix,iy,sx,sy,zx,zy,hab,hcd,ha,hb,hV,hs,hfamily⟩ :=
    cdxAstra25_real_fixed_family_wide_plan_obstruction η
  refine ⟨Q,hL,oc,S1,sep,G,hs,?_⟩
  intro Sel side
  obtain ⟨pa,pb,_,hpa,hpb,hpartA,hpartB,_⟩ := hfamily Sel
  cases side
  · have hself := hpartA.trans hpa.symm
    exact ⟨pa, (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => z.2.1.isRight) hpa).trans sx, hself,
      fun _ hr Ψ core heq => cdxSolUltra_same_cap_postcomposition_cannot_clear_actual_selfHit Sel pa hself hr Ψ core heq⟩
  · have hself := hpartB.trans hpb.symm
    exact ⟨pb, (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => z.2.1.isRight) hpb).trans sy, hself,
      fun _ hr Ψ core heq => cdxSolUltra_same_cap_postcomposition_cannot_clear_actual_selfHit Sel pb hself hr Ψ core heq⟩

end ActualPreparedFamily

#print axioms cdxSolUltra_same_cap_postcomposition_preserves_actual_selfHit
#print axioms cdxSolUltra_same_cap_postcomposition_cannot_clear_actual_selfHit
#print axioms cdxSolUltra_actual_both_sides_selfHit_no_common_postcomposition

end Poincare4DModern.Core
