import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70C_NativeCapKink4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- Insert a double point in a specified member of a
collectively embedded generic family. The updated family uses the same
initial caps and obstacles. Every selected point and every partner belongs
to that member. -/
theorem cdxAstra25_insert_positive_generic
    {I : Type} {K : Set M} {b : I → FramedDiskBoundary M K}
    {C₀ : ∀ x, SmoothCap4D (b x)} {o : SmoothOrientation4D M}
    {Z : Set M} {W : I → Set M}
    (G : Extra05EGenericCapFamily b C₀ o Z W) (a : I)
    (hZ : IsClosed Z) (hW : IsClosed (W a))
    (hi : Injective (fun p : I × ClosedD2 => (G.C p.1).disc.core p.2)) :
    ∃ (H : Extra05EGenericCapFamily b C₀ o Z W) (S : Extra05EPunctureSelection H),
      (S.P a).Nonempty ∧ (∀ x (u : S.P x), x = a ∧ (S.partner x u).1 = a) ∧
      (∀ x, x ≠ a → H.C x = G.C x) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let D := G.C a
  let Other := ⋃ y : {y : I // y ≠ a}, Set.range (G.C y.1).disc.core
  let Outer := D.disc.core '' {u : ClosedD2 | G.r_col a ≤ ‖u.1‖}
  let Guard := ((Z ∪ W a) ∪ Other) ∪ Outer
  have hOther : IsClosed Other :=
    ((G.lf.subset fun i => (G.C i).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  have hOuter : IsClosed Outer :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image D.disc.core.continuous).isClosed
  let z : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz : (0 : Euc2) ∈ OpenD2 := mem_ball_self one_pos
  have hDinj (x : I) : Injective (G.C x).disc.core := fun u v h =>
    congrArg Prod.snd (hi (a₁ := (x,u)) (a₂ := (x,v)) h)
  have hDistinct {x y : I} (hxy : x ≠ y) (u v : ClosedD2) :
      (G.C x).disc.core u ≠ (G.C y).disc.core v := fun h =>
    hxy (congrArg Prod.fst (hi (a₁ := (x,u)) (a₂ := (y,v)) h))
  have hzGuard : D.disc.core z ∉ Guard := by
    rintro (((h | h) | h) | h)
    · exact G.open_disj a z hz h
    · exact disjoint_left.mp (G.core_disj a) ⟨z,rfl⟩ h
    · obtain ⟨y,⟨v,hv⟩⟩ := mem_iUnion.mp h
      exact hDistinct y.2 v z hv
    · obtain ⟨v,hv,he⟩ := h
      have hvz := hDinj a he
      subst v
      change G.r_col a ≤ ‖(0 : Euc2)‖ at hv
      rw [norm_zero] at hv
      linarith [(G.hr_col a).1]
  obtain ⟨ρ,E,hρ,hρlt,hFrame,hCore,_,hAvoid,hsub,_,htr,hfin,hnt,_,u,v,huv,hHit⟩ :=
    cdxUltra25_exists_cap_insert_balanced_2kink_4d o D (G.self_tr a) (G.self_fin a)
      (fun p q _ hpq _ _ he => (hpq (hDinj a he)).elim) hz
      (fun p hp h => hp (congrArg Subtype.val (hDinj a h))) (((hZ.union hW).union hOther).union hOuter) hzGuard
  simp only [norm_zero,zero_add] at hρlt
  simp only [sub_zero] at hCore hAvoid hFrame
  let C := Function.update G.C a E
  have ca : C a = E := Function.update_self ..
  have co {x : I} (hx : x ≠ a) : C x = G.C x := Function.update_of_ne hx ..
  have off {y : I} (hy : y ≠ a) (s t : ClosedD2) : E.disc.core s ≠ (G.C y).disc.core t := by
    by_cases hs : ρ ≤ ‖s.1‖
    · rw [hCore s hs]
      exact hDistinct hy.symm s t
    · exact fun he => hAvoid s (lt_of_not_ge hs) (Or.inl (Or.inr
        (mem_iUnion.mpr ⟨⟨y,hy⟩,t,he.symm⟩)))
  have cross {x y : I} (hxy : x ≠ y) (s t : ClosedD2) :
      (C x).disc.core s ≠ (C y).disc.core t := by
    by_cases hx : x = a
    · subst x
      rw [ca,co hxy.symm]
      exact off hxy.symm s t
    · rw [co hx]
      by_cases hy : y = a
      · subst y
        rw [ca]
        exact (off hx t s).symm
      · rw [co hy]
        exact hDistinct hxy s t
  let R (x : I) := max (G.r_col x) (2 * ρ)
  have inner (s t : ClosedD2) (hne : s ≠ t) (he : E.disc.core s = E.disc.core t) : ‖s.1‖ < R a := by
    by_contra! hs
    have hsR := (le_max_left (G.r_col a) (2*ρ)).trans hs
    have hsρ : ρ ≤ ‖s.1‖ := by linarith [(le_max_right (G.r_col a) (2*ρ)).trans hs]
    rw [hCore s hsρ] at he
    by_cases ht : ρ ≤ ‖t.1‖
    · rw [hCore t ht] at he
      exact hne (hDinj a he)
    · exact hAvoid t (lt_of_not_ge ht) (Or.inr ⟨s,hsR,he⟩)
  let H : Extra05EGenericCapFamily b C₀ o Z W := {
    C := C
    r_col := R
    hr_col := fun x => ⟨(G.hr_col x).1.trans (le_max_left ..),max_lt (G.hr_col x).2 hρlt⟩
    sub := by
      intro x
      by_cases hx : x = a
      · subst x
        rw [ca]
        exact hsub.trans (G.sub a)
      · rw [co hx]
        exact G.sub x
    collar := by
      intro x p hp
      have hbase := G.collar x p ((le_max_left ..).trans hp)
      by_cases hx : x = a
      · subst x
        rw [ca,hFrame p ((le_max_right ..).trans hp)]
        exact hbase
      · rw [co hx]
        exact hbase
    open_disj := by
      intro x s hs
      by_cases hx : x = a
      · subst x
        rw [ca]
        by_cases hg : ρ ≤ ‖s.1‖
        · rw [hCore s hg]
          exact G.open_disj a s hs
        · exact fun h => hAvoid s (lt_of_not_ge hg) (Or.inl (Or.inl (Or.inl h)))
      · rw [co hx]
        exact G.open_disj x s hs
    core_disj := by
      intro x
      by_cases hx : x = a
      · subst x
        rw [ca]
        apply disjoint_left.mpr
        rintro _ ⟨s,rfl⟩ hw
        by_cases hg : ρ ≤ ‖s.1‖
        · rw [hCore s hg] at hw
          exact disjoint_left.mp (G.core_disj a) ⟨s,rfl⟩ hw
        · exact hAvoid s (lt_of_not_ge hg) (Or.inl (Or.inl (Or.inr hw)))
      · rw [co hx]
        exact G.core_disj x
    self_tr := by
      intro x
      by_cases hx : x = a
      · subst x
        rw [ca]
        exact htr
      · rw [co hx]
        exact G.self_tr x
    pair_tr := fun _ _ hxy s t he => (cross hxy s t he).elim
    no_triple := by
      intro x y w s t q hst hsq htq he₁ he₂
      obtain rfl : x = y := by by_contra h; exact cross h s t he₁
      obtain rfl : x = w := by by_contra h; exact cross h s q he₂
      by_cases hx : x = a
      · subst x
        rw [ca] at he₁ he₂
        exact hnt s t q (fun h => hst (Prod.ext rfl h)) (fun h => hsq (Prod.ext rfl h))
          (fun h => htq (Prod.ext rfl h)) he₁ he₂
      · rw [co hx] at he₁
        exact hst (Prod.ext rfl (hDinj x he₁))
    self_fin := by
      intro x
      by_cases hx : x = a
      · subst x
        rw [ca]
        exact hfin
      · rw [co hx]
        exact G.self_fin x
    pair_fin := fun x y hxy => Set.finite_empty.subset (fun ⟨s,t⟩ h => (cross hxy s t h).elim)
    hit_lt_rcol_self := by
      intro x s t hn he
      by_cases hx : x = a
      · subst x
        rw [ca] at he
        exact ⟨inner s t hn he,inner t s hn.symm he.symm⟩
      · rw [co hx] at he
        exact (hn (hDinj x he)).elim
    hit_lt_rcol_pair := fun _ _ hxy s t h => (cross hxy s t h).elim
    lf := G.lf.subset (by
      intro x
      by_cases hx : x = a
      · subst x
        rw [ca]
        exact hsub
      · rw [co hx])
    enum := G.enum
    enum_inj := G.enum_inj }
  obtain ⟨S⟩ := extra05E_select_punctures_of_generic H
  refine ⟨H,S,?_,?_,fun _ h => co h⟩
  · by_contra hem
    have hn (s : ClosedD2) : s ∉ S.P a := fun hs => hem ⟨s,hs⟩
    apply S.self_inj_off_P a u v (hn u) (hn v) huv
    change (C a).disc.core u = (C a).disc.core v
    rwa [ca]
  · intro x s
    have he := S.partner_hit x s
    change (C x).disc.core s.1 = (C (S.partner x s).1).disc.core (S.partner x s).2 at he
    have hSame : x = (S.partner x s).1 := by by_contra hn; exact cross hn _ _ he
    have hx : x = a := by
      by_contra h
      rw [← hSame,co h] at he
      exact S.partner_ne x s (Prod.ext hSame (hDinj x he))
    exact ⟨hx,hSame.symm.trans hx⟩

variable {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv} {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- On a chosen separated input with an A-branch, insertion is needed only
if its current Case-A selection is empty. The positive point and the full
longitude family refer to one returned body. -/
theorem cdxAstra25_positive_longitudes_on_selected_A
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l,extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (G : Cdx25p1CorridorGenericFamily sep) (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (a : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (ha : a.2.1.isRight = false) :
    ∃ (H : Cdx25p1CorridorGenericFamily sep) (S : Extra05EPunctureSelection H)
      (p : S2BPuncIdx S) (D : CdxUltra25SelectedWideBodyData S)
      (j : Fin (D.Body.branch p.1).genus),
      cdx25p1_selectedPunc D p.1 j = p ∧ 0 < (D.B.branch p.1).g ∧
      (∀ q : S2BPuncIdx S, (S.partner q.1 q.2).1.2.1.isRight = false) ∧
      ((∀ x, Sel.P x = ∅) → ∀ x (i : Fin (D.Body.branch x).genus),
        x = a ∧ (D.Body.branch x).target i = a) ∧
      Nonempty (Cdx25p1ChildAPathSpec D.Body) ∧
      ∀ x (l : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA l) := by
  classical
  have pos : ∃ (H : Cdx25p1CorridorGenericFamily sep) (S : Extra05EPunctureSelection H),
      Nonempty (S2BPuncIdx S) ∧
      (∀ p : S2BPuncIdx S, (S.partner p.1 p.2).1.2.1.isRight = false) ∧
      ((∀ x, Sel.P x = ∅) → ∀ x (u : S.P x), x = a ∧ (S.partner x u).1 = a) := by
    by_cases hp : Nonempty (S2BPuncIdx Sel)
    · refine ⟨G,Sel,hp,hCaseA,?_⟩
      intro hEmpty x u
      exact (Finset.notMem_empty u.1 (hEmpty x ▸ u.2)).elim
    · have hEmpty (x) : Sel.P x = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu => hp ⟨⟨x,u,hu⟩⟩
      have hZ : IsClosed (s2bZopen Qv S1) :=
        (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
          (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
          (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
      have hW : IsClosed (s2bZcore sep a) :=
        (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 a.1).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
      obtain ⟨H,S,⟨u,hu⟩,ht,_⟩ := cdxAstra25_insert_positive_generic G a hZ hW
        ((cdxAstra25_no_punctures_iff_generic_injective Sel).mp hEmpty)
      exact ⟨H,S,⟨⟨a,u,hu⟩⟩,fun p => (congrArg
        (fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq => x.2.1.isRight)
        (ht p.1 p.2).2).trans ha,fun _ => ht⟩
  obtain ⟨H,S,⟨p⟩,hA,hSingle⟩ := pos
  obtain ⟨D,j,_,hj,hg,ht,_,hCaps,_⟩ :=
    cdx25p1_positive_actual_childA_and_meridian_endpoints hFull probe hε hεA hClear hA p
  refine ⟨H,S,p,D,j,hj,hg,hA,?_,ht,hCaps⟩
  intro hEmpty x i
  obtain ⟨hx,hPartner⟩ := hSingle hEmpty x ((D.B.branch x).puncEquiv (D.f x i))
  exact ⟨hx,(D.hSelected x i).2.2.1.trans hPartner⟩

#print axioms cdxAstra25_insert_positive_generic
#print axioms cdxAstra25_positive_longitudes_on_selected_A
end Poincare4DModern.Core
