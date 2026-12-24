import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2WallTrappedLimit5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A locally finite sequence of individual critical-point eliminations.
A bound on the radius of each compact move, not on the number of moves
inside a bounded region, is sufficient for the smooth global limit. -/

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

private structure W2EliminationState (S₀ : WallTrappedSelfIndexedStructure hU D eU δ) where
  S : WallTrappedSelfIndexedStructure hU D eU δ
  C : CappedBoundaryCollarData5D S
  Wctrl : S.Wctrl = S₀.Wctrl
  radius : S.r_sm = S₀.r_sm
  cuts : S.slabCut = S₀.slabCut
  walls : S.δ_wall = S₀.δ_wall
  index : S.critIdx = S₀.critIdx
  distinct : W2LocalDistinctCriticalHeights5D S

/-- A fixed bounded-width local elimination rule on the actual cap-free
source realizes elimination of an arbitrary prescribed set of indices.
Enumeration is of the original critical set, so edits are locally finite
even when arbitrarily many critical points occur in successive slabs. -/
theorem w2_eliminate_wallTrapped_from_local_moves
    (S₀ : WallTrappedSelfIndexedStructure hU D eU δ)
    (C₀ : CappedBoundaryCollarData5D S₀)
    (hd₀ : W2LocalDistinctCriticalHeights5D S₀)
    (hcap₀ : W2CapFreeSlabs5D S₀)
    (J : Set (Fin 6)) (d : ℝ)
    (hlocal : ∀ (S : WallTrappedSelfIndexedStructure hU D eU δ)
      (C : CappedBoundaryCollarData5D S), W2LocalDistinctCriticalHeights5D S →
      W2CapFreeSlabs5D S →
      ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
        S.critIdx p ∈ J →
      ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
        (K : Set (CappedInterior U)),
        IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
        T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
        T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
        (∀ x, x ∉ K → T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
        (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
        ¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S₀.Wctrl ∧ T.r_sm = S₀.r_sm ∧ T.slabCut = S₀.slabCut ∧
      T.δ_wall = S₀.δ_wall ∧ T.critIdx = S₀.critIdx ∧
      W2LocalDistinctCriticalHeights5D T ∧
      ∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x → T.critIdx x ∉ J := by
  classical
  let I := {p : CappedInterior U // IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p ∧ S₀.critIdx p ∈ J}
  have hcount : Set.Countable ({p : CappedInterior U | IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p ∧
      S₀.critIdx p ∈ J}) := S₀.toBoundedSpread.crit_countable.mono (fun p hp => hp.1)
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
  let Z₀ : W2EliminationState S₀ := ⟨S₀,C₀,rfl,rfl,rfl,rfl,rfl,hd₀⟩
  have step : ∀ (n : ℕ) (A : W2EliminationState S₀),
      ∃ (B : W2EliminationState S₀) (K : Set (CappedInterior U)),
        IsCompact K ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K ⊆ W n ∧
        (∀ x ∉ K, B.S.F_self x.1 = A.S.F_self x.1 ∧ B.S.X_self.toFun x = A.S.X_self.toFun x) ∧
        (∀ x : CappedInterior U, IsCriticalPt 5 (B.S.F_self ∘ Subtype.val) x → IsCriticalPt 5 (A.S.F_self ∘ Subtype.val) x) ∧
        (∀ p : I, e p = n → ¬ IsCriticalPt 5 (B.S.F_self ∘ Subtype.val) p.1) := by
    intro n A
    by_cases h : ∃ p : I, e p = n
    · let p := h.choose
      by_cases hc : IsCriticalPt 5 (A.S.F_self ∘ Subtype.val) p.1
      · have hcap : W2CapFreeSlabs5D A.S := by
          unfold W2CapFreeSlabs5D
          rw [A.radius,A.cuts]
          exact hcap₀
        have hi : A.S.critIdx p.1 ∈ J := by rw [A.index];exact p.2.2
        obtain ⟨T,C,K,hK,hKs,hW,hr,hcut,hwall,hi',hd,hout,hdec,hgone⟩ :=
          hlocal A.S A.C A.distinct hcap p.1 hc hi
        let B : W2EliminationState S₀ := ⟨T,C,hW.trans A.Wctrl,hr.trans A.radius,
          hcut.trans A.cuts,hwall.trans A.walls,hi'.trans A.index,hd⟩
        refine ⟨B,K,hK,?_,hout,hdec,?_⟩
        · rintro _ ⟨x,hx,rfl⟩
          change x.1 ∈ W n
          rw [show W n = {z | |S₀.r_sm z-S₀.r_sm p.1.1| ≤ d} from dif_pos h]
          have hh := hKs x hx
          rw [A.radius] at hh
          exact hh
        · intro q hq
          have heq : q = p := he (hq.trans h.choose_spec.symm)
          subst q
          exact hgone
      · refine ⟨A,∅,isCompact_empty,by simp,fun _ _ => ⟨rfl,rfl⟩,fun _ h => h,?_⟩
        intro q hq
        have heq : q = p := he (hq.trans h.choose_spec.symm)
        subst q
        exact hc
    · exact ⟨A,∅,isCompact_empty,by simp,fun _ _ => ⟨rfl,rfl⟩,fun _ hc => hc,
        fun p hp => (h ⟨p,hp⟩).elim⟩
  choose next supp hstep using step
  let Z : ℕ → W2EliminationState S₀ := fun n => Nat.rec Z₀ (fun i A => next i A) n
  let K : ℕ → Set (CappedInterior U) := fun n => supp n (Z n)
  let S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ := fun n => (Z n).S
  have hZsucc (n : ℕ) : Z (n+1) = next n (Z n) := rfl
  have hspec (n : ℕ) :
      IsCompact (K n) ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K n ⊆ W n ∧
      (∀ x ∉ K n, (S (n+1)).F_self x.1 = (S n).F_self x.1 ∧
        (S (n+1)).X_self.toFun x = (S n).X_self.toFun x) ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 ((S (n+1)).F_self ∘ Subtype.val) x → IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) ∧
      (∀ p : I, e p = n → ¬ IsCriticalPt 5 ((S (n+1)).F_self ∘ Subtype.val) p.1) := by
    simpa only [K,S,hZsucc] using hstep n (Z n)
  obtain ⟨T,C,hW,hr,hcut,hwall,hi,hd,hcrit,_⟩ :=
    exists_w2_wallTrapped_decreasing_critical_limit S C₀ K
      (fun n => (hspec n).1) (hWlf.subset fun n => (hspec n).2.1)
      (fun n => (Z n).Wctrl) (fun n => (Z n).radius) (fun n => (Z n).cuts)
      (fun n => (Z n).walls) (fun n => (Z n).index) (fun n => (Z n).distinct)
      (fun n x hx => ((hspec n).2.2.1 x hx).1) (fun n x hx => ((hspec n).2.2.1 x hx).2)
      (fun n => (hspec n).2.2.2.1)
  refine ⟨T,C,hW,hr,hcut,hwall,hi,hd,?_⟩
  intro x hx hj
  have hi0 : T.critIdx = S₀.critIdx := hi
  let p : I := ⟨x,(hcrit x).mp hx 0,by rw [←hi0];exact hj⟩
  exact ((hspec (e p)).2.2.2.2 p rfl) ((hcrit x).mp hx (e p+1))

#print axioms w2_eliminate_wallTrapped_from_local_moves
end Poincare4DModern.Outer
