import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_45_SimultaneousRegularMeridianExits4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual longitude cap (once constructed) has a closed simultaneous
interior reservation, rather than only a preselected model corridor.
The full frame at every strictly interior radial cutoff is protected.
Use module 45 with this reservation on the identical D. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- The actual ChildA family is locally finite, irrespective of
the radial cutoffs chosen for its interior reservation.  The proof
uses the wide body's real attaching points and the native control
diameter of the already constructed longitude caps. -/
theorem cdx25p1_actualChildA_full_lf
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body) :
    LocallyFinite (fun i : Cdx25p1SelectedBodyPuncIdx D => Set.range (A.CA i.1 i.2).disc.framing) := by
  let π : Cdx25p1SelectedBodyPuncIdx D → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := Sigma.fst
  have hFin (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : (π ⁻¹' {x}).Finite := by
    apply (Set.finite_univ.image (fun j : Fin (D.Body.branch x).genus =>
      (⟨x,j⟩ : Cdx25p1SelectedBodyPuncIdx D))).subset
    rintro ⟨y,j⟩ hj
    have h : y = x := hj
    subst y
    exact ⟨j,mem_univ _,rfl⟩
  refine s2b_lf_of_finite_fiber_and_control (η := extra05_r1WhitRadius η_fill) P.continuous_r P.proper_r π hFin
    D.B.hBody_lf (fun i => ?_) (fun i => ?_)
  · let j := D.f i.1 i.2
    let a := extra05E_baseAttPt
    refine ⟨((D.Body.branch i.1).bA i.2).map a,
      ⟨a.1,(A.CA i.1 i.2).disc.agrees_boundary a⟩,?_⟩
    change ((D.Body.branch i.1).bA i.2).map a ∈ (D.B.branch i.1).bodyEnv
    rw [(D.hSelected i.1 i.2).1,(D.B.branch i.1).hbA_eq j a,(D.B.branch i.1).hBody_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j,torusBasisAMap a,extra05E_torusBasisAMap_baseAtt_mem,rfl⟩)
  · let y := (D.Body.branch i.1).target i.2
    have hsub := A.hSub_Mcap i.1 i.2
    dsimp only at hsub
    have hy := (D.hSelected i.1 i.2).2.2.2.1
    have hf : ¬ y.2.1.isRight = true := by simp [y,hy]
    rw [ite_eq_right hf] at hsub
    exact (sep.validMB1.hSmall _).mono hsub

def cdx25p1_actualChildATruncation
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body)
    (a : Cdx25p1SelectedBodyPuncIdx D → ℝ) : Set M :=
  ⋃ i : Cdx25p1SelectedBodyPuncIdx D,
    (A.CA i.1 i.2).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ a i}

/-- Every truncated actual ChildA cap can be protected simultaneously
from the full meridian departure annuli, by using this closed set as
the Z of cdx25p1_simultaneous_regular_meridian_exits.  The attaching
seam itself is not included: it lies in the body and cannot be used
as a body-disjoint reservation. -/
theorem cdx25p1_actualChildATruncation_closed_clear
    (D : CdxUltra25SelectedWideBodyData Sel)
    (A : Extra05ESub25ChildAData D.Body)
    (a : Cdx25p1SelectedBodyPuncIdx D → ℝ) (ha : ∀ i, a i < 1) :
    IsClosed (cdx25p1_actualChildATruncation D A a) ∧
      Disjoint (cdx25p1_actualChildATruncation D A a) (⋃ x, (D.Body.branch x).bodyEnv) := by
  let S (i : Cdx25p1SelectedBodyPuncIdx D) : Set M :=
    (A.CA i.1 i.2).disc.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ a i}
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hc (i : Cdx25p1SelectedBodyPuncIdx D) : IsCompact (S i) := by
    exact (isClosed_le (continuous_subtype_val.comp continuous_fst).norm
      continuous_const).isCompact.image (A.CA i.1 i.2).disc.framing.continuous
  have hlf : LocallyFinite S := (cdx25p1_actualChildA_full_lf D A).subset
    fun _ => Set.image_subset_range _ _
  refine ⟨hlf.isClosed_iUnion (fun i => (hc i).isClosed),?_⟩
  refine disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun y => ?_
  apply (A.hOpen_disj_body i.1 i.2 y).mono_left
  apply Set.image_mono
  intro q hq
  change (q.1 : Euc 2) ∈ OpenD2
  exact mem_ball_zero_iff.mpr ((show ‖(q.1 : Euc 2)‖ ≤ a i from hq).trans_lt (ha i))

#print axioms cdx25p1_actualChildA_full_lf
#print axioms cdx25p1_actualChildATruncation
#print axioms cdx25p1_actualChildATruncation_closed_clear
end Poincare4DModern.Core
