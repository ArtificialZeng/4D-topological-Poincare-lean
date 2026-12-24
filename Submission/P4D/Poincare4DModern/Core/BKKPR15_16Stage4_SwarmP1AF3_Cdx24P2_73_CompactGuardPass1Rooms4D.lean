import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_72_CompactGuardPass0_4D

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

/-- Three-way actual local-ball classification preserving a previously
cleared compact guard union as well as the carrier. -/
def Cdx24P2LocalGuardRadialClass
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {Z_bdry : Set M}
    (G : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry k)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Prop :=
  Disjoint (s24cPunctureClosedBall S1 k j)
    (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m, (G m).B_box) ∨
  s24cPunctureClosedBall S1 k j ⊆ Qv.swarmClosedTorusCarrier k ∪ (G k).B_box ∨
  ∃ (z : Euc4) (e d : ℝ),
    0 < e ∧ 0 < d ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧
    s24cPunctureClosedBall S1 k j ⊆ Qv.swarmClosedTorusCarrier k ∪
      (Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+e) d ∧
    Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d)
      (sub24BodyNeckObsWithoutCarrier Qv k ∪ Z_bdry ∪ ⋃ m, (G m).B_box) ∧
    (∀ (m : Qv.Q.S.κ) (j' : Fin (S1.C m).g), ¬ S1.isParTorus m j' →
      (⟨m,j'⟩ : SwarmV5.SwarmS1PIdx Qv) ≠ ⟨k,j⟩ →
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d)
        (s24cPunctureClosedBall S1 m j'))

theorem cdx24P2_exists_guardRadialClassifier_rooms
    (hEx : Sub24ProtStage3Extra η P Qv hLift)
    (Z_bdry : Set M) (hZ : IsClosed Z_bdry)
    (hZw : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_bdry)
    (G : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry k)
    (hCtr : ∀ k j, cdx24P2PuncCenter (⟨k,j⟩ : SwarmV5.SwarmS1PIdx Qv) ∉ sub24NarrowClosedShellUnion Qv →
      cdx24P2PuncCenter (⟨k,j⟩ : SwarmV5.SwarmS1PIdx Qv) ∉ (G k).B_out)
    (hFor : ∀ k m, m ≠ k → Disjoint (G k).B_out (Set.range (Qv.Q.S.whitney m).core)) :
    ∃ O : SwarmV5.SwarmS1PIdx Qv → Set M,
      (∀ i, IsOpen (O i)) ∧ (∀ i, cdx24P2PuncCenter i ∈ O i) ∧
      ∀ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
        (∀ k j, ¬ S1.isParTorus k j → s24cPunctureClosedBall S1 k j ⊆ O ⟨k,j⟩) →
        ∀ k j, ¬ S1.isParTorus k j → Cdx24P2LocalGuardRadialClass S1 G k j := by
  classical
  let I := SwarmV5.SwarmS1PIdx Qv
  let c : I → M := cdx24P2PuncCenter
  obtain ⟨U,hU,hcU,hSep⟩ := cdx24P2_exists_puncCenter_rooms (Qv := Qv)
  let B_all : Set M := ⋃ m, (G m).B_box
  have hBall : IsClosed B_all := cdx24P2_guardUnion_isClosed hEx.toFull G
  have hcBox (i : I) (hn : c i ∉ sub24NarrowClosedShellUnion Qv) : c i ∉ B_all := by
    intro hh
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hh
    by_cases he : m = i.1
    · subst m
      exact hCtr i.1 i.2 hn ((G i.1).B_box_sub_B_out hm)
    · exact Set.disjoint_left.mp (hFor m i.1 (Ne.symm he))
        ((G m).B_box_sub_B_out hm) ⟨SwarmV5.swarmS1PuncPt Qv i,rfl⟩
  have hcClear (i : I) : c i ∉ sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry := by
    have hi : ‖(SwarmV5.swarmS1PuncPt Qv i : Euc 2)‖ < 1 :=
      (SwarmV5.swarmS1PuncPt_norm_lt_half Qv i).trans (by norm_num)
    rintro (h|h)
    · exact Set.disjoint_left.mp
        (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift i.1)
          ⟨SwarmV5.swarmS1PuncPt Qv i,hi,rfl⟩ h
    · exact Set.disjoint_left.mp (hZw i.1) ⟨SwarmV5.swarmS1PuncPt Qv i,rfl⟩ h
  have hLocal (i : I) :
      ∃ V : Set M, IsOpen V ∧ c i ∈ V ∧ V ⊆ U i ∧
        (Disjoint V (extra05_bodyAndNeckSlabObs Qv ∪ B_all) ∨
          V ⊆ Qv.swarmClosedTorusCarrier i.1 ∪ (G i.1).B_box ∨
          ∃ (z : Euc4) (e d : ℝ),
            0 < e ∧ 0 < d ∧ cliffR0+2*e ≤ 1/16 ∧ e ≤ cliffR0/2 ∧
            c i ∈ Qv.swarmClosedTorusCarrier i.1 ∧
            V ⊆ Qv.swarmClosedTorusCarrier i.1 ∪
              (Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+e) d ∧
            (Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d ⊆ U i ∧
            Disjoint ((Qv.Q.cornerChart i.1).chart.scaledEmbed '' cdx24P2RadialPatch z (cliffR0+4*e) d)
              (sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry ∪ B_all)) := by
    by_cases hH : c i ∈ sub24NarrowClosedShellUnion Qv
    · refine ⟨U i ∩ (G i.1).V,(hU i).inter (G i.1).hV,⟨hcU i,?_⟩,
        inter_subset_left,Or.inr (Or.inl (inter_subset_right.trans (G i.1).hCover))⟩
      exact (G i.1).hContact ⟨⟨SwarmV5.swarmS1PuncPt Qv i,rfl⟩,hH⟩
    have hcBox' := hcBox i hH
    by_cases hcar : c i ∈ Qv.swarmClosedTorusCarrier i.1
    · by_cases hin : c i ∈ interior (Qv.swarmClosedTorusCarrier i.1)
      · exact ⟨U i ∩ interior (Qv.swarmClosedTorusCarrier i.1),
          (hU i).inter isOpen_interior,⟨hcU i,hin⟩,inter_subset_left,
          Or.inr (Or.inl (inter_subset_right.trans (interior_subset.trans Set.subset_union_left)))⟩
      · have hf : c i ∈ frontier (Qv.swarmClosedTorusCarrier i.1) := by
          rw [frontier,(Qv.swarm_closed_torus_carrier_compact i.1).isClosed.closure_eq]
          exact ⟨hcar,hin⟩
        let W := U i ∩ (sub24BodyNeckObsWithoutCarrier Qv i.1 ∪ Z_bdry ∪ B_all)ᶜ
        have hW : IsOpen W := (hU i).inter
          (((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf i.1).union hZ).union hBall).isOpen_compl
        obtain ⟨z,e,d,V,he,hd,he16,heR,hV,hcV,hVW,hVpatch,hOut⟩ :=
          cdx24P2_exists_frontier_radialRoom (hLift := hLift) i.1 hf W hW
            ⟨hcU i,fun h => h.elim (hcClear i) hcBox'⟩
        refine ⟨V,hV,hcV,hVW.trans inter_subset_left,Or.inr (Or.inr
          ⟨z,e,d,he,hd,he16,heR,hcar,hVpatch,hOut.trans inter_subset_left,?_⟩)⟩
        exact Set.disjoint_left.mpr fun x hx hh => (hOut hx).2 hh
    · have hn : c i ∉ extra05_bodyAndNeckSlabObs Qv := by
        intro h
        rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift i.1 h with h|h
        · exact hcClear i (Or.inl h)
        · exact hcar h
      refine ⟨U i ∩ (extra05_bodyAndNeckSlabObs Qv ∪ B_all)ᶜ,
        (hU i).inter ((extra05_isClosed_bodyAndNeckSlabObs Qv hLift).union hBall).isOpen_compl,
        ⟨hcU i,fun h => h.elim hn hcBox'⟩,inter_subset_left,Or.inl ?_⟩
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
#print axioms cdx24P2_exists_guardRadialClassifier_rooms
end Poincare4DModern.Core
