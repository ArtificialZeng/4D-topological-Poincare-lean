import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_24_LiteralRichReduction4D

/-!
# The exact local equator-slide kernel suffices for the remaining
arbitrary-input source guard

A fixed-core normal shrink need not work when an old meridian hits a
virtual parent model disk. Moving the internal/external equator is a
different operation. It must preserve carrier inclusion and the entire
Stage-2 sphere packet. The theorem below shows that no further global
source-clearance premise is needed once that local operation is proved.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

def CdxS1EquatorSlide : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (k : OG.κ) (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i) (Z : Set M),
    IsClosed Z → Disjoint (range S.F_patch.core) Z →
    ∃ S' : P1BStep3Stage2DualSphere T6 dec i,
      S'.closedCarrier ⊆ S.closedCarrier ∧ S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      Disjoint S'.mvfClosedCarrier Z

theorem cdxS1_guardedParentThinning_of_equatorSlide
    (hSlide : CdxS1EquatorSlide) : CdxS1GuardedParentThinning := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 S0 P0
  have hThin (k : OG.κ) (i : (S0.dec k).r₁.Outlet) :=
    hSlide ε P OG D H5 k (C1.T6 k) (S0.dec k) i (P0.S_raw k i)
      (cdxS1_parentGuard P0 k) (cdxS1_parentGuard_compact P0 k).isClosed
      (cdxS1_parentGuard_disj_patchCore P0 k i)
  choose S hC hM hClear using hThin
  let Q : P1BStep3Prop181Step0Data C1 S0 := {
    P0 with
    S_raw := S
    S_raw_foreign_base := fun k i l hn => (P0.S_raw_foreign_base k i l hn).mono_left (hC k i)
    S_raw_MVF_disj_cap7 := fun k i l t => (P0.S_raw_MVF_disj_cap7 k i l t).mono_left (hM k i)
    S_raw_MVF_disj_h2 := fun k i j o => (P0.S_raw_MVF_disj_h2 k i j o).mono_left (hM k i)
    S_raw_mixed := fun k i x hx => P0.S_raw_mixed k i x (hC k i hx)
    U_clean_disj_Sraw := fun k i l j => (P0.U_clean_disj_Sraw k i l j).mono_right (hC l j) }
  refine ⟨Q,rfl,hC,hM,fun k j => ?_⟩
  rw [disjoint_left]
  intro x hx hQ
  obtain ⟨i,hi⟩ := mem_iUnion.mp hQ.2
  have hP : x ∈ cdxS1_protectedDomain P0 k :=
    ⟨hQ.1,mem_iUnion.mpr ⟨i,hM k i hi⟩⟩
  have hDisk : x ∈ cdxS1_parentDisks S0 k := by
    rcases hx with ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
    exact mem_iUnion.mpr ⟨j,⟨(z,w),⟨ball_subset_closedBall hz,hw⟩,rfl⟩⟩
  exact disjoint_left.mp (hClear k i) hi ⟨x,⟨hDisk,hP⟩,rfl⟩

/-- The literal rich Piece 1 needs only the actual equator slide and
the linked environment construction over guarded ready lifts. -/
theorem cdxS1_piece1Rich_of_equatorSlide_and_readyEnv
    (hSlide : CdxS1EquatorSlide) (hEnv : CdxUltra3AGraftEnvOfReady) :
    P1BStep3P181S3_S1_Piece1Rich :=
  cdxS1_piece1Rich_of_guarded_kernels (cdxS1_guardedParentThinning_of_equatorSlide hSlide) hEnv

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_guardedParentThinning_of_equatorSlide
#print axioms Poincare4DModern.Core.cdxS1_piece1Rich_of_equatorSlide_and_readyEnv
