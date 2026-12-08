import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanSecondPipingInput4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedPipedCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanM1Extra4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedPositiveUpstream4D

/-! An embedded pair of prepared meridian caps on the Euclidean two-disc
input, retained while inserting a Whitney self-crossing off the torus. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Joint injectivity of the two canonically indexed meridian zero sections. -/
def CdxAstra25PreparedCapCores {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {r : M → HalfLine}
    {ι : Type} {K : Set M} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Q : P1APreparedStage3Output_v5 η P) : Prop :=
  Injective (fun i : Q.Q.S.κ × Bool × ClosedD2 => (if i.2.1 then
    (Q.capSmooth i.1 (extra05_capBIdx Q i.1)).disc.core else
    (Q.capSmooth i.1 (extra05_capAIdx Q i.1)).disc.core) i.2.2)

theorem cdxAstra25_euclidean_embedded_prepared_caps (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Q : P1APreparedStage3Output_v5 η P) (hL : SwarmCliffordModelLiftEq_v5 Q),
      Sub24ProtStage3Extra η P Q hL ∧ (∀ i, (Q.Q.S.F' i).core = (witnessDisc i).core) ∧
      (∀ i, (Q.Q.S.G' i).core = (a4WitnessDual i).core) ∧ CdxAstra25PreparedCapCores Q := by
  intro P
  obtain ⟨A,fb,pre,hF,hG,_,single,own,⟨extra⟩,clean⟩ := cdxAstra25_euclidean_clean_M1 η
  let _ := single
  obtain ⟨m2,su,ss⟩ := cdxAstra25_choose_clean_second_piping_input pre extra clean
  have uframe (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
      cdxAstra25_precursorFrame pre ((k,b),false) (x,⟨0,mem_closedBall_self zero_le_one⟩) =
        swarmV5FinalUCore fb k b x := by cases b <;> rfl
  have uu : Injective (fun i : fb.B.S3.S.κ × Bool × ClosedD2 => swarmV5FinalUCore fb i.1 i.2.1 i.2.2) := by
    rintro ⟨k,b,x⟩ ⟨l,c,y⟩ hit
    obtain ⟨hi,hxy⟩ := clean ((k,b),false) ((l,c),false) x y ((uframe k b x).trans (hit.trans (uframe l c y).symm))
    obtain ⟨hk,hb⟩ := Prod.mk.inj (Prod.mk.inj hi).1
    exact Prod.ext hk (Prod.ext hb hxy)
  obtain ⟨Q,hL,prot,first,dual,inj⟩ := cdxAstra25_protected_prepared_piped_caps m2
    (fun k b => by cases b <;> first | exact own k false | exact own k true) uu su ss
  exact ⟨Q,hL,prot,fun i => (first i).trans (congrArg (fun f => (f i).core) hF),fun i => (dual i).trans (hG i),inj⟩

theorem cdxAstra25_euclidean_embedded_caps_forced_parallel (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Q : P1APreparedStage3Output_v5 η P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (k : Q.Q.S.κ) (u v : ClosedD2),
      Sub24ProtStage3Extra η P Q hL ∧ CdxAstra25PreparedCapCores Q ∧
      (∀ i, (Q.Q.S.F' i).core = (witnessDisc i).core) ∧
      (∀ i, (Q.Q.S.G' i).core = (a4WitnessDual i).core) ∧ Subsingleton Q.Q.S.κ ∧
      u ≠ v ∧ (Q.Q.S.whitney k).core u = (Q.Q.S.whitney k).core v ∧
      (Q.Q.S.whitney k).core u ∉ (⋃ l, Q.swarmClosedTorusCarrier l) ∧
      ∀ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL,
        ∃ i j : Fin (S1.C k).g, (S1.C k).u i = u.1 ∧ (S1.C k).u j = v.1 ∧
          (S1.isParTorus k i ∨ S1.isParTorus k j) := by
  intro P
  obtain ⟨Q₀,hL₀,old,hF,hG,inj⟩ := cdxAstra25_euclidean_embedded_prepared_caps η
  obtain ⟨⟨k⟩,hκ,_⟩ := cdxAstra25_two_disc_unique_Whitney_base Q₀ hF
  obtain ⟨R,u,v,hne,hHit⟩ := cdxUltra25_exists_actual_whitney_kink_replacement Q₀ old.toFull k
  let Q₁ := R.prepared
  have high (l : Q₀.Q.S.κ) : (7:ℝ)/16 ≤ R.band l := (old.bandStart_eq l) ▸ (R.band_ge l)
  let b (l : Q₀.Q.S.κ) := cdxAstra25_bandParam (high l) (R.band_lt l)
  let a (l : Q₀.Q.S.κ) := (b l).toSwarmInteriorPunctureParam
  let Q := cdxAstra25_normPrepared Q₁ a (fun l => (b l).zero) (fun l => (b l).lt_band_iff)
  let L₁ := R.lift hL₀
  have hL : SwarmCliffordModelLiftEq_v5 Q :=
    ⟨L₁.body_thickening_eq,L₁.puncture_framing_eq,L₁.basisA_map_eq,L₁.basisB_map_eq⟩
  have ef := R.full old.toFull
  have hf : SwarmP1AStage3ExtraFull η P Q hL :=
    ⟨ef.capA_matches_model_collar,ef.cap_inner_disj_own_body,ef.cornerChart_imgBall_pairwise_disjoint,
      ef.cornerChart_lf,ef.cap_outer_meridian_disj⟩
  have ch := cdxAstra25_replacement_protected_whitney_charts R old
  have prot : Sub24ProtStage3Extra η P Q hL := by
    refine ⟨hf,fun _ => rfl,fun l => cdxAstra25_band_body_disc_core ch l (b l) (high l),
      fun l => cdxAstra25_band_body_own_inj ch l (b l),?_⟩
    intro l
    obtain ⟨D,hD,h0,hcov,hq⟩ := cdxAstra25_band_body_quarter_chart ch l (b l) (high l)
    refine ⟨D,hD,h0,hcov,?_⟩
    intro t ht
    exact (congrFun (cdxAstra25_paramWhitney_coreMap (Q₁.Q.S.whitney l) (a l)) (D.φ t)).trans (hq t ht)
  let x := (a k).discEquiv.symm u
  let y := (a k).discEquiv.symm v
  have hxy : x ≠ y := fun he => hne ((a k).discEquiv.symm.injective he)
  have hit : (Q.Q.S.whitney k).core x = (Q.Q.S.whitney k).core y := by
    change (R.W k).core ((a k).discEquiv ((a k).discEquiv.symm u)) =
      (R.W k).core ((a k).discEquiv ((a k).discEquiv.symm v))
    simpa only [Equiv.apply_symm_apply] using hHit
  refine ⟨Q,hL,k,x,y,prot,inj,hF,hG,hκ,hxy,hit,?_,?_⟩
  · intro hm
    obtain ⟨l,hl⟩ := mem_iUnion.mp hm
    obtain rfl := hκ.allEq l k
    exact hxy (prot.body_own_core_inj _ x y hl hit)
  · intro S1
    exact cdxUltra25_positiveJoint_stage1_collision_forces_parallel S1
      (fun he => hxy (congrArg Prod.snd he)) hit

#print axioms cdxAstra25_euclidean_embedded_prepared_caps
#print axioms cdxAstra25_euclidean_embedded_caps_forced_parallel
end Poincare4DModern.Core
