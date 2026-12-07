import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLimit5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeStatement5D

/-! A locally finite sequence of compact handle trades. The enumeration
includes precisely the original undesired critical points; births of
index-two or index-three critical points need not be enumerated. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

private structure W2TradeState (S₀ : WallTrappedSelfIndexedStructure hU D eU δ) where
  S : WallTrappedSelfIndexedStructure hU D eU δ
  C : CappedBoundaryCollarData5D S
  Wctrl : S.Wctrl = S₀.Wctrl
  radius : S.r_sm = S₀.r_sm
  cuts : S.slabCut = S₀.slabCut
  walls : S.δ_wall = S₀.δ_wall
  distinct : W2LocalDistinctCriticalHeights5D S
  no05 : W2No05 S.toBoundedSpread

private def Bad (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (x : CappedInterior U) : Prop :=
  IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧
    ((S.critIdx x).1 = 1 ∨ (S.critIdx x).1 = 4)

/-- A fixed bounded-width local handle-trade rule on the prepared strict source
removes every undesired critical point. New critical points of indices two
and three are allowed; local finiteness is controlled by the original bad set. -/
theorem w2_trade_wallTrapped_from_local_moves
    (S₀ : WallTrappedSelfIndexedStructure hU D eU δ)
    (C₀ : CappedBoundaryCollarData5D S₀)
    (hd₀ : W2LocalDistinctCriticalHeights5D S₀)
    (hcap₀ : W2CapFreeSlabs5D S₀)
    (hNo₀ : W2No05 S₀.toBoundedSpread)
    (hEnd₀ : HasControlledEndPaths5D S₀.toBoundedSpread 1)
    (d : ℝ)
    (hlocal : ∀ (S : WallTrappedSelfIndexedStructure hU D eU δ)
      (C : CappedBoundaryCollarData5D S), W2LocalDistinctCriticalHeights5D S →
      W2CapFreeSlabs5D S → W2No05 S.toBoundedSpread →
      HasControlledEndPaths5D S.toBoundedSpread 1 →
      ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        ((S.critIdx p).1 = 1 ∨ (S.critIdx p).1 = 4) →
      ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
        (K : Set (CappedInterior U)),
        IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
        T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ T.δ_wall = S.δ_wall ∧
        W2LocalDistinctCriticalHeights5D T ∧
        (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
        W2No05 T.toBoundedSpread ∧
        (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
          ((T.critIdx x).1 = 1 ∨ (T.critIdx x).1 = 4) →
          IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ S.critIdx x = T.critIdx x) ∧
        (¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∨
          ((T.critIdx p).1 ≠ 1 ∧ (T.critIdx p).1 ≠ 4))) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      W2Pure23 T.toBoundedSpread := by
  classical
  let I := {p : CappedInterior U // Bad S₀ p}
  have hcount : Set.Countable ({p : CappedInterior U | Bad S₀ p}) := S₀.toBoundedSpread.crit_countable.mono (fun p hp => hp.1)
  letI : Countable I := hcount.to_subtype
  obtain ⟨e,he⟩ := exists_injective_nat I
  let W : ℕ → Set (CappedCylinder U) := fun n =>
    if h : ∃ p : I, e p = n then {z | |S₀.r_sm z-S₀.r_sm h.choose.1.1| ≤ d} else ∅
  have hWlf : LocallyFinite W := by
    intro z
    let V : Set (CappedCylinder U) := {x | S₀.r_sm x < S₀.r_sm z + 1}
    have hV : V ∈ 𝓝 z := (isOpen_lt S₀.r_sm_continuous continuous_const).mem_nhds
      (by change S₀.r_sm z < S₀.r_sm z+1;linarith)
    let A := {p : I | S₀.r_sm p.1.1 ≤ S₀.r_sm z + 1 + d}
    have hAf : A.Finite := by
      refine (((S₀.toBoundedSpread.crit_in_sublevel_finite (S₀.r_sm z+1+d))).preimage
        Subtype.val_injective.injOn).subset ?_
      intro p hp
      exact ⟨p.2.1,hp⟩
    refine ⟨V,hV,(hAf.image e).subset ?_⟩
    intro n hn
    by_cases h : ∃ p : I, e p = n
    · obtain ⟨x,hx,hxV⟩ := hn
      have hx' : |S₀.r_sm x-S₀.r_sm h.choose.1.1| ≤ d := by
        simpa only [W,dite_eq_left h,Set.mem_ofPred_eq] using hx
      have hxV' : S₀.r_sm x < S₀.r_sm z + 1 := hxV
      exact ⟨h.choose,by change S₀.r_sm h.choose.1.1 ≤ S₀.r_sm z+1+d;linarith [(abs_le.mp hx').1],
        h.choose_spec⟩
    · have hm : W n = ∅ := dif_neg h
      change (W n ∩ V).Nonempty at hn
      rw [hm,Set.empty_inter] at hn
      exact (Set.not_nonempty_empty hn).elim
  let Z₀ : W2TradeState S₀ := ⟨S₀,C₀,rfl,rfl,rfl,rfl,hd₀,hNo₀⟩
  have step : ∀ (n : ℕ) (A : W2TradeState S₀),
      ∃ (B : W2TradeState S₀) (K : Set (CappedInterior U)),
        IsCompact K ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K ⊆ W n ∧
        (∀ x ∉ K, B.S.F_self x.1 = A.S.F_self x.1 ∧ B.S.X_self.toFun x = A.S.X_self.toFun x) ∧
        (∀ x : CappedInterior U, Bad B.S x → Bad A.S x) ∧
        (∀ p : I, e p = n → ¬ Bad B.S p.1) := by
    intro n A
    by_cases h : ∃ p : I, e p = n
    · let p := h.choose
      by_cases hc : Bad A.S p.1
      · have hcap : W2CapFreeSlabs5D A.S := by
          unfold W2CapFreeSlabs5D
          rw [A.radius,A.cuts]
          exact hcap₀
        have hEnd : HasControlledEndPaths5D A.S.toBoundedSpread 1 :=
          W2HasControlledEndPaths5D.congr_radius hEnd₀ A.radius
        obtain ⟨T,C,K,hK,hKs,hW,hr,hcut,hwall,hd,hout,hNo,hdec,hgone⟩ :=
          hlocal A.S A.C A.distinct hcap A.no05 hEnd p.1 hc.1 hc.2
        let B : W2TradeState S₀ := ⟨T,C,hW.trans A.Wctrl,hr.trans A.radius,
          hcut.trans A.cuts,hwall.trans A.walls,hd,hNo⟩
        refine ⟨B,K,hK,?_,hout,?_,?_⟩
        · rintro _ ⟨x,hx,rfl⟩
          change x.1 ∈ W n
          rw [show W n = {z | |S₀.r_sm z-S₀.r_sm p.1.1| ≤ d} from dif_pos h]
          have hh := hKs x hx
          rw [A.radius] at hh
          exact hh
        · intro x hx
          have hOld := hdec x hx.1 hx.2
          exact ⟨hOld.1,by rw [hOld.2]; exact hx.2⟩
        · intro q hq
          have heq : q = p := he (hq.trans h.choose_spec.symm)
          subst q
          intro hb
          rcases hgone with hg | hg
          · exact hg hb.1
          · rcases hb.2 with hh | hh
            · exact hg.1 hh
            · exact hg.2 hh
      · refine ⟨A,∅,isCompact_empty,by simp,fun _ _ => ⟨rfl,rfl⟩,fun _ h => h,?_⟩
        intro q hq
        have heq : q = p := he (hq.trans h.choose_spec.symm)
        subst q
        exact hc
    · exact ⟨A,∅,isCompact_empty,by simp,fun _ _ => ⟨rfl,rfl⟩,fun _ hc => hc,
        fun p hp => (h ⟨p,hp⟩).elim⟩
  choose next supp hstep using step
  let Z : ℕ → W2TradeState S₀ := fun n => Nat.rec Z₀ (fun i A => next i A) n
  let K : ℕ → Set (CappedInterior U) := fun n => supp n (Z n)
  let S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ := fun n => (Z n).S
  have hZsucc (n : ℕ) : Z (n+1) = next n (Z n) := rfl
  have hspec (n : ℕ) :
      IsCompact (K n) ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K n ⊆ W n ∧
      (∀ x ∉ K n, (S (n+1)).F_self x.1 = (S n).F_self x.1 ∧
        (S (n+1)).X_self.toFun x = (S n).X_self.toFun x) ∧
      (∀ x : CappedInterior U, Bad (S (n+1)) x → Bad (S n) x) ∧
      (∀ p : I, e p = n → ¬ Bad (S (n+1)) p.1) := by
    simpa only [K,S,hZsucc] using hstep n (Z n)
  obtain ⟨T,C,hW,hr,hcut,hwall,hd,hcrit,_⟩ :=
    exists_w2_wallTrapped_trade_limit S C₀ K
      (fun n => (hspec n).1) (hWlf.subset fun n => (hspec n).2.1)
      (fun n => (Z n).Wctrl) (fun n => (Z n).radius) (fun n => (Z n).cuts)
      (fun n => (Z n).walls) (fun n => (Z n).distinct)
      (fun n x hx => ((hspec n).2.2.1 x hx).1) (fun n x hx => ((hspec n).2.2.1 x hx).2)
  refine ⟨T,C,hW,hr,hcut,hwall,hd,?_⟩
  intro x hx
  change IsCriticalPt 5 (T.F_self ∘ Subtype.val) x at hx
  change (T.critIdx x).1 = 2 ∨ (T.critIdx x).1 = 3
  obtain ⟨N,hN⟩ := hcrit x
  have hxN := (hN N le_rfl).1.mp hx
  have hixN := (hN N le_rfl).2 hx
  have hNo := (Z N).no05 x hxN
  change ((S N).critIdx x).1 ≠ 0 ∧ ((S N).critIdx x).1 ≠ 5 at hNo
  have hMono : ∀ m n : ℕ, m ≤ n → Bad (S n) x → Bad (S m) x := by
    intro m n hmn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simpa
    | succ d ih =>
      intro hb
      exact ih (by omega) ((hspec (m+d)).2.2.2.1 x hb)
  have hNotBad : ¬ ((T.critIdx x).1 = 1 ∨ (T.critIdx x).1 = 4) := by
    intro hBad
    have hb (n : ℕ) (hn : N ≤ n) : Bad (S n) x :=
      ⟨(hN n hn).1.mp hx,by rw [←(hN n hn).2 hx]; exact hBad⟩
    let p : I := ⟨x,hMono 0 N (Nat.zero_le _) (hb N le_rfl)⟩
    exact ((hspec (e p)).2.2.2.2 p rfl)
      (hMono (e p+1) (max N (e p+1)) (le_max_right _ _) (hb _ (le_max_left _ _)))
  rw [←hixN] at hNo
  have hi := (T.critIdx x).2
  omega

theorem w2_wallTrappedOneFourTrade_of_moves
    (d₁ d₄ : ℝ) (h₁ : W2WallTrappedTradeMove5D 1 d₁)
    (h₄ : W2WallTrappedTradeMove5D 4 d₄) :
    W2WallTrappedOneFourTrade5D := by
  intro P _ _ _ _ _ _ U hU D eU δ S C hδ hNo hcap hd hEnd
  obtain ⟨T,C',hW,hr,hcut,hwall,_,hpure⟩ :=
    w2_trade_wallTrapped_from_local_moves S C hd hcap hNo hEnd (max d₁ d₄)
      (fun A CA hDA hCA hNA hEA p hp hj => by
        rcases hj with ha | hb
        · obtain ⟨B,CB,K,hK,hKs,hW,hr,hcut,hwall,hd,hout,hNo,hdec,hgone⟩ :=
            h₁ A CA hδ hNA hCA hDA hEA p hp (Fin.ext ha)
          exact ⟨B,CB,K,hK,fun x hx => (hKs x hx).trans (le_max_left _ _),
            hW,hr,hcut,hwall,hd,hout,hNo,hdec,hgone⟩
        · obtain ⟨B,CB,K,hK,hKs,hW,hr,hcut,hwall,hd,hout,hNo,hdec,hgone⟩ :=
            h₄ A CA hδ hNA hCA hDA hEA p hp (Fin.ext hb)
          exact ⟨B,CB,K,hK,fun x hx => (hKs x hx).trans (le_max_right _ _),
            hW,hr,hcut,hwall,hd,hout,hNo,hdec,hgone⟩)
  exact ⟨T,C',hW,hr,hcut,hwall,hpure⟩

#print axioms w2_trade_wallTrapped_from_local_moves
#print axioms w2_wallTrappedOneFourTrade_of_moves
end Poincare4DModern.Outer
