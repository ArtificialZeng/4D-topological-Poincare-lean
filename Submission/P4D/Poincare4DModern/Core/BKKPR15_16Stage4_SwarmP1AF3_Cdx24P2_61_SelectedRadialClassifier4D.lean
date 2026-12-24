import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_60_FrontierRadialRoom4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02A_StageBCollarAndRawFill4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

def cdx24P2PuncCenter (i : SwarmV5.SwarmS1PIdx Qv) : M :=
  (Qv.Q.S.whitney i.1).core (SwarmV5.swarmS1PuncPt Qv i)

lemma cdx24P2_puncCenter_unique_in_carrier
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    {i j : SwarmV5.SwarmS1PIdx Qv}
    (hi : cdx24P2PuncCenter i ∈ Qv.swarmClosedTorusCarrier i.1)
    (he : cdx24P2PuncCenter i = cdx24P2PuncCenter j) : i = j := by
  have hpair : (i.1, SwarmV5.swarmS1PuncPt Qv i) =
      (j.1, SwarmV5.swarmS1PuncPt Qv j) := by
    by_contra hn
    exact sub24Prot_no_real_dp_in_torusCarrier hEx hn he i.1 hi
  rcases i with ⟨k,a⟩
  rcases j with ⟨l,b⟩
  have hkl : k = l := congrArg Prod.fst hpair
  subst l
  have hab : (SwarmV5.swarmS1Choice Qv k).u a = (SwarmV5.swarmS1Choice Qv k).u b :=
    congrArg Subtype.val (congrArg Prod.snd hpair)
  rw [SwarmV5.swarmS1_u_injective Qv k hab]

/-- Distinct geometric puncture centers receive disjoint open rooms.
Coincident centers of genuine double points intentionally share the
same room; no injectivity of the entire immersed family is asserted. -/
theorem cdx24P2_exists_puncCenter_rooms :
    ∃ U : SwarmV5.SwarmS1PIdx Qv → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, cdx24P2PuncCenter i ∈ U i) ∧
      (∀ i j, cdx24P2PuncCenter i ≠ cdx24P2PuncCenter j → Disjoint (U i) (U j)) := by
  classical
  let I := SwarmV5.SwarmS1PIdx Qv
  let c : I → M := cdx24P2PuncCenter
  have hlf : LocallyFinite (fun i : I => ({c i} : Set M)) := by
    have hF : LocallyFinite (fun i : I => Set.range (Qv.Q.S.whitney i.1).framing) := by
      intro x
      obtain ⟨U,hUx,hU⟩ := Qv.Q.S.whitney_lf x
      refine ⟨U,hUx,(hU.biUnion (t := fun k => {i : I | i.1 = k}) fun k _ => ?_).subset ?_⟩
      · have hfin : Set.Finite (Set.range fun j : Fin (SwarmV5.swarmS1Choice Qv k).g =>
            (⟨k,j⟩ : I)) := Set.finite_range _
        exact hfin.subset (by
          rintro ⟨l,j⟩ hj
          change l = k at hj
          subst l
          exact ⟨j,rfl⟩)
      · intro i hi
        exact Set.mem_iUnion₂.mpr ⟨i.1,hi,rfl⟩
    exact hF.subset (fun i _ hx => by
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (Qv.Q.S.whitney i.1).range_core_subset ⟨SwarmV5.swarmS1PuncPt Qv i,rfl⟩)
  let J := Set.range c
  let p : J → I := fun x => Classical.choose x.2
  have hp (x : J) : c (p x) = x.1 := Classical.choose_spec x.2
  have hpInj : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    exact (hp x).symm.trans ((congrArg c he).trans (hp y))
  have hlf' : LocallyFinite (fun x : J => ({x.1} : Set M)) := by
    convert hlf.comp_injective hpInj using 1
    funext x
    change ({x.1} : Set M) = {c (p x)}
    rw [hp x]
  obtain ⟨V,hV,hSub,hPw⟩ := s31c_exists_pairwise_disjoint_open_nbhd
    (C := fun x : J => ({x.1} : Set M)) (fun _ => isClosed_singleton)
    (fun _ => Set.singleton_nonempty _) hlf' (by
      intro x y hne
      exact Set.disjoint_singleton.mpr fun he => hne (Subtype.ext he))
  let ix (i : I) : J := ⟨c i,⟨i,rfl⟩⟩
  exact ⟨fun i => V (ix i),fun i => hV (ix i),fun i => hSub (ix i) rfl,
    fun i j hne => hPw (fun he => hne (congrArg Subtype.val he))⟩

/-- Classification with a localized exterior patch in the frontier
case; the interior part of the puncture ball need not be in the patch. -/
def Cdx24P2LocalRadialClass
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (Z_bdry : Set M)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Prop :=
  Disjoint (s24cPunctureClosedBall S1 k j) (extra05_bodyAndNeckSlabObs Qv) ∨
  s24cPunctureClosedBall S1 k j ⊆ Qv.swarmClosedTorusCarrier k ∨
  ∃ (z : Euc4) (e d : ℝ),
    0 < e ∧ 0 < d ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧
    s24cPunctureClosedBall S1 k j ⊆ Qv.swarmClosedTorusCarrier k ∪
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+e) d ∧
    Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d)
      (sub24BodyNeckObsWithoutCarrier Qv k ∪ Z_bdry) ∧
    (∀ (m : Qv.Q.S.κ) (j' : Fin (S1.C m).g), ¬ S1.isParTorus m j' →
      (⟨m,j'⟩ : SwarmV5.SwarmS1PIdx Qv) ≠ ⟨k,j⟩ →
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d)
        (s24cPunctureClosedBall S1 m j'))

/-- Preselection of puncture rooms giving the complete actual
three-case classification for any subsequent handoff realizing them. -/
theorem cdx24P2_exists_radialClassifier_rooms
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (Z_bdry : Set M) (hZ : IsClosed Z_bdry)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_bdry) :
    ∃ O : SwarmV5.SwarmS1PIdx Qv → Set M,
      (∀ i, IsOpen (O i)) ∧ (∀ i, cdx24P2PuncCenter i ∈ O i) ∧
      ∀ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        (∀ k j, ¬ S1.isParTorus k j → s24cPunctureClosedBall S1 k j ⊆ O ⟨k,j⟩) →
        ∀ k j, ¬ S1.isParTorus k j → Cdx24P2LocalRadialClass S1 Z_bdry k j := by
  classical
  let I := SwarmV5.SwarmS1PIdx Qv
  let c : I → M := cdx24P2PuncCenter
  obtain ⟨U,hU,hcU,hSep⟩ := cdx24P2_exists_puncCenter_rooms (Qv := Qv)
  have hcClear (i : I) :
      c i ∉ sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry := by
    have hi : ‖(SwarmV5.swarmS1PuncPt Qv i : Euc 2)‖ < 1 :=
      (SwarmV5.swarmS1PuncPt_norm_lt_half Qv i).trans (by norm_num)
    rintro (h|h)
    · exact Set.disjoint_left.mp
        (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift i.1)
          ⟨SwarmV5.swarmS1PuncPt Qv i,hi,rfl⟩ h
    · exact Set.disjoint_left.mp (hZw i.1) ⟨SwarmV5.swarmS1PuncPt Qv i,rfl⟩ h
  have hLocal (i : I) :
      ∃ V : Set M, IsOpen V ∧ c i ∈ V ∧ V ⊆ U i ∧
        (Disjoint V (extra05_bodyAndNeckSlabObs Qv) ∨ V ⊆ Qv.swarmClosedTorusCarrier i.1 ∨
          ∃ (z : Euc4) (e d : ℝ),
            0 < e ∧ 0 < d ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧
            c i ∈ Qv.swarmClosedTorusCarrier i.1 ∧
            V ⊆ Qv.swarmClosedTorusCarrier i.1 ∪
              (Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+e) d ∧
            (Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d ⊆ U i ∧
            Disjoint ((Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d)
              (sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry)) := by
    by_cases hcar : c i ∈ Qv.swarmClosedTorusCarrier i.1
    · by_cases hin : c i ∈ interior (Qv.swarmClosedTorusCarrier i.1)
      · exact ⟨U i ∩ interior (Qv.swarmClosedTorusCarrier i.1),
          (hU i).inter isOpen_interior,⟨hcU i,hin⟩,inter_subset_left,
          Or.inr (Or.inl (inter_subset_right.trans interior_subset))⟩
      · have hf : c i ∈ frontier (Qv.swarmClosedTorusCarrier i.1) := by
          rw [frontier,(Qv.swarm_closed_torus_carrier_compact i.1).isClosed.closure_eq]
          exact ⟨hcar,hin⟩
        let W := U i ∩ (sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry)ᶜ
        have hW : IsOpen W := (hU i).inter
          ((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf i.1).union hZ).isOpen_compl
        obtain ⟨z,e,d,V,he,hd,he16,heR,hV,hcV,hVW,hVpatch,hOut⟩ :=
          cdx24P2_exists_frontier_radialRoom (hLift := hLift) i.1 hf W hW ⟨hcU i,hcClear i⟩
        refine ⟨V,hV,hcV,hVW.trans inter_subset_left,Or.inr (Or.inr
          ⟨z,e,d,he,hd,he16,heR,hcar,hVpatch,hOut.trans inter_subset_left,?_⟩)⟩
        exact Set.disjoint_left.mpr fun x hx hh => (hOut hx).2 hh
    · have hn : c i ∉ extra05_bodyAndNeckSlabObs Qv := by
        intro h
        rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift i.1 h with h|h
        · exact hcClear i (Or.inl h)
        · exact hcar h
      refine ⟨U i ∩ (extra05_bodyAndNeckSlabObs Qv)ᶜ,
        (hU i).inter (extra05_isClosed_bodyAndNeckSlabObs Qv hLift).isOpen_compl,
        ⟨hcU i,hn⟩,inter_subset_left,Or.inl ?_⟩
      exact Set.disjoint_left.mpr fun _ hx h => hx.2 h
  choose O hO hcO hOU hCase using hLocal
  refine ⟨O,hO,hcO,?_⟩
  intro S1 hRoom k j hloc
  let i : I := ⟨k,j⟩
  rcases hCase i with hext|hint|⟨z,e,d,he,hd,he16,heR,hcar,hVpatch,hOut,hDisj⟩
  · exact Or.inl (hext.mono_left (hRoom k j hloc))
  · exact Or.inr (Or.inl ((hRoom k j hloc).trans hint))
  · refine Or.inr (Or.inr ⟨z,e,d,he,hd,he16,heR,(hRoom k j hloc).trans hVpatch,hDisj,?_⟩)
    intro m j' hloc' hne
    have hctr : c i ≠ c ⟨m,j'⟩ :=
      fun h => hne (cdx24P2_puncCenter_unique_in_carrier hEx hcar h).symm
    exact (hSep i ⟨m,j'⟩ hctr).mono hOut ((hRoom m j' hloc').trans (hOU ⟨m,j'⟩))

end
#print axioms cdx24P2_puncCenter_unique_in_carrier
#print axioms cdx24P2_exists_puncCenter_rooms
#print axioms cdx24P2_exists_radialClassifier_rooms
end Poincare4DModern.Core
