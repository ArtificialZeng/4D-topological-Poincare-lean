import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_19_ParentCoreGuard4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_39_LocalDirectAssembly4D

/-!
# Exact rich Piece-1 transport after carrier-monotone raw thinning

Unlike the independent fresh-witness approach to the frozen Step-1
conclusion, this preserves the arbitrary P0 in the rich Piece-1 target.
The room sets stay unchanged and the raw MVF/closed carrier inclusions
compose in the required direction.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Rebase
variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

def cdxS1_rebase_rich_piece1 {P0 Q : P1BStep3Prop181Step0Data C1 S0}
    (R : P1BStep3P181S3_Step1Piece1RichData C1 S0 Q)
    (hU : Q.U_clean = P0.U_clean)
    (hC : ∀ k i, (Q.S_raw k i).closedCarrier ⊆ (P0.S_raw k i).closedCarrier)
    (hM : ∀ k i, (Q.S_raw k i).mvfClosedCarrier ⊆ (P0.S_raw k i).mvfClosedCarrier) :
    P1BStep3P181S3_Step1Piece1RichData C1 S0 P0 :=
  { R with
    h1_sub := fun k i => by rw [← hU]; exact R.h1_sub k i
    hbase_sub := fun k => by rw [← hU]; exact R.hbase_sub k
    hminus_term_sub := fun k t => by rw [← hU]; exact R.hminus_term_sub k t
    hSraw_thin_car := fun k i => (R.hSraw_thin_car k i).trans (hC k i)
    hSraw_thin_mvf := fun k i => (R.hSraw_thin_mvf k i).trans (hM k i) }

/-- The arbitrary-input rich Piece 1 reduces to the meridian-core guard
and the linked construction on packets whose private source domains
already miss their protected chart compacta. -/
theorem cdxS1_rich_piece1Data_of_parentCore_guard
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (hMerid : ∀ k i, Disjoint (range (P0.S_raw k i).M0.disc.core) (cdxS1_parentGuard P0 k))
    (hLinked : ∀ Q : P1BStep3Prop181Step0Data C1 S0,
      (∀ k j, Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
        (cdxS1_protectedDomain Q k)) → Nonempty (RouteBStep1LinkedP1Data C1 S0 Q)) :
    Nonempty (P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) := by
  obtain ⟨Q,hU,_,hC,hM,hGuard,hDomains⟩ := cdxS1_thin_step0_parent_guard P0 hMerid
  have hParent (k : OG.κ) (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}) :
      Disjoint (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1)) (cdxS1_protectedDomain Q k) := by
    obtain ⟨U,_,_,hD,hSub⟩ := hDomains k
    exact (hD j).mono_left (hSub j)
  obtain ⟨L⟩ := hLinked Q hParent
  obtain ⟨R⟩ := cdxUltra3A_piece1RichData_of_linkedData hCol L
  exact ⟨cdxS1_rebase_rich_piece1 R hU hC hM⟩

end Rebase
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_rebase_rich_piece1
#print axioms Poincare4DModern.Core.cdxS1_rich_piece1Data_of_parentCore_guard
