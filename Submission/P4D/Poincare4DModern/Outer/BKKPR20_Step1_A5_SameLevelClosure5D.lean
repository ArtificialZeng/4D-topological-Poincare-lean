import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_A1_SameLevelStatement5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_A5_SameLevelStatement5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_A5_SingleCritToLevel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A5 Same-Level Closure: Unconditional Proof of `W2WallTrappedSameLevel5D_A5`

Proves `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A5` unconditionally via the countable
locally finite iteration of move (2) (`W2SingleCritToExactLevel5D_A5`, proved in
`BKKPR20_Step1_A5_SingleCritToLevel5D.lean`) over all critical points of `S₀`:
- Each critical point `p` in `slabO1 mOf p` is moved once to exact height `((S₀.critIdx p).1 : ℝ)`
  with compact support `Kf ∪ Kx ⊆ slabO5 mOf p`, leaving every other critical value fixed.
- The envelope family `W n := Subtype.val '' slabO5 S₀.r_sm S₀.slabCut (mOf p)` is `LocallyFinite`
  in `CappedCylinder U` by `slabB5_r_ge`, `slabO1_r_lt`, and `S₀.crit_in_sublevel_finite`.
- `exists_w2_wallTrapped_sameCrit_limit_A5` takes the smooth locally eventually constant limit,
  preserving `Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `critIdx`, and the exact critical set, and
  yielding `W2SameLevel T.toBoundedSpread`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Locally finite limit of a sequence of compact wall-trapped interior edits that preserves the
exact critical set at every step (no distinct-critical-values hypothesis required). -/
theorem exists_w2_wallTrapped_sameCrit_limit_A5
    (S : ℕ → WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D (S 0))
    (K : ℕ → Set (CappedInterior U))
    (hK : ∀ n, IsCompact (K n))
    (hlf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n))
    (_hW : ∀ n, (S n).Wctrl = (S 0).Wctrl)
    (hr : ∀ n, (S n).r_sm = (S 0).r_sm)
    (hcut : ∀ n, (S n).slabCut = (S 0).slabCut)
    (hwall : ∀ n, (S n).δ_wall = (S 0).δ_wall)
    (hidx : ∀ n, (S n).critIdx = (S 0).critIdx)
    (hF : ∀ n x, x ∉ K n → (S (n + 1)).F_self x.1 = (S n).F_self x.1)
    (hX : ∀ n x, x ∉ K n → (S (n + 1)).X_self.toFun x = (S n).X_self.toFun x)
    (hsame : ∀ (n : ℕ) (x : CappedInterior U),
      IsCriticalPt 5 ((S (n + 1)).F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 ((S n).F_self ∘ Subtype.val) x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = (S 0).Wctrl ∧ T.r_sm = (S 0).r_sm ∧ T.slabCut = (S 0).slabCut ∧
      T.δ_wall = (S 0).δ_wall ∧ T.critIdx = (S 0).critIdx ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 ((S 0).F_self ∘ Subtype.val) x) ∧
      (∀ x : CappedInterior U, ∃ N : ℕ, ∀ n ≥ N, T.F_self x.1 = (S n).F_self x.1) := by
  let M := CappedInterior U
  let F : ℕ → M → ℝ := fun n => (S n).F_self ∘ Subtype.val
  let X : ℕ → SmoothVectorField 5 M := fun n => (S n).X_self
  have hlf_int : LocallyFinite K := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hlf x.1
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, hfin.subset ?_⟩
    rintro i ⟨y, hyK, hyV⟩
    exact ⟨y.1, ⟨y, hyK, rfl⟩, hyV⟩
  obtain ⟨g, hgloc, hgsm, hgM, _, _⟩ := exists_locally_finite_limit_of_morse_sequence
    F K (fun n => (S n).F_self_smooth_int) (fun n => (S n).F_self_isMorse) hK hlf_int hF
  obtain ⟨Y, hYloc⟩ := exists_locally_finite_limit_of_vf_sequence X K hlf_int hX
  have hloc (x : M) : ∃ N V, IsOpen V ∧ x ∈ V ∧
      (∀ n ≥ N, ∀ y ∈ V, g y = F n y ∧ Y.toFun y = (X n).toFun y) := by
    obtain ⟨N, V, hV, hxV, hg, hn⟩ := hgloc x
    obtain ⟨N', V', hV', hxV', hY, hn'⟩ := hYloc x
    refine ⟨max N N', V ∩ V', hV.inter hV', ⟨hxV, hxV'⟩, ?_⟩
    intro n hnmax y hy
    exact ⟨(hg y hy.1).trans (hn n ((le_max_left _ _).trans hnmax) y hy.1).symm,
      (hY y hy.2).trans (hn' n ((le_max_right _ _).trans hnmax) y hy.2).symm⟩
  have hcrit_n (x : M) : ∀ n : ℕ, IsCriticalPt 5 (F n) x ↔ IsCriticalPt 5 (F 0) x := by
    intro n
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (hsame n x).trans ih
  have hcrit (x : M) : IsCriticalPt 5 g x ↔ IsCriticalPt 5 (F 0) x := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    have he : g =ᶠ[𝓝 x] F N :=
      Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
    exact (isCriticalPt_congr_of_eventuallyEq he).trans (hcrit_n x N)
  have hOut (x : M) (hx : ∀ n, x ∉ K n) : g x = F 0 x ∧ Y.toFun x = (X 0).toFun x := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    have hh : ∀ n, F n x = F 0 x ∧ (X n).toFun x = (X 0).toFun x := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih => exact ⟨(hF n x (hx n)).trans ih.1, (hX n x (hx n)).trans ih.2⟩
    exact ⟨(hG N le_rfl x hxV).1.trans (hh N).1, (hG N le_rfl x hxV).2.trans (hh N).2⟩
  have hgBounds (x : M) : -(1 / 2 : ℝ) < g x ∧ g x < 11 / 2 := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    rw [(hG N le_rfl x hxV).1]
    exact (S N).F_self_int_bounds x
  have hfin (k : ℕ) : {x : M | IsCriticalPt 5 g x ∧ (S 0).r_sm x.1 ≤ (S 0).slabCut k}.Finite :=
    ((S 0).crit_in_sublevel_finite k).subset fun x hx => ⟨(hcrit x).mp hx.1, hx.2⟩
  have hnw (x : M) (hx : IsCriticalPt 5 g x) := (S 0).crit_no_wall x ((hcrit x).mp hx)
  have hidxUnique (x : M) (hx : IsCriticalPt 5 g x)
      (k : ℕ) (hk : k ≤ 5) (φ : OpenPartialHomeomorph M Euc5)
      (hxs : x ∈ φ.source) (hx0 : φ x = 0)
      (hφ : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ φ.source)
      (hφs : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ.symm φ.target)
      (hq : ∀ y ∈ φ.target, g (φ.symm y) = g x + morseQuad k 5 y) :
      k = ((S 0).critIdx x).1 := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    let V' := φ.source ∩ V
    have hV' : IsOpen V' := φ.open_source.inter hV
    let φ' := φ.restrOpen V' hV'
    have hsrc : φ'.source = V' := Set.inter_eq_right.mpr Set.inter_subset_left
    rw [← hidx N]
    refine (S N).critIdx_unique x ((hcrit_n x N).mpr ((hcrit x).mp hx)) k hk φ'
      (by rw [hsrc]; exact ⟨hxs, hxV⟩) hx0
      (hφ.mono (by rw [hsrc]; exact Set.inter_subset_left))
      (hφs.mono fun _ hy => hy.1) (fun y hy => ?_)
    have hyV := φ'.map_target hy
    rw [hsrc] at hyV
    change F N (φ.symm y) = F N x + morseQuad k 5 y
    rw [← (hG N le_rfl (φ.symm y) hyV.2).1, ← (hG N le_rfl x hxV).1]
    exact hq y hy.1
  have hself (x : M) (hx : IsCriticalPt 5 g x) :
      g x ∈ Set.Ioo ((((S 0).critIdx x).1 : ℝ) - 1 / 4) ((((S 0).critIdx x).1 : ℝ) + 1 / 4) := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    rw [(hG N le_rfl x hxV).1, ← hidx N]
    exact (S N).self_indexed x ((hcrit_n x N).mpr ((hcrit x).mp hx))
  have hLie (x : M) : ∃ (n : ℕ), Y.lieDeriv g x = (X n).lieDeriv (F n) x ∧
      Y.toFun x = (X n).toFun x := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    have he : g =ᶠ[𝓝 x] F N := Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
    have hY := (hG N le_rfl x hxV).2
    refine ⟨N, ?_, hY⟩
    unfold SmoothVectorField.lieDeriv
    rw [hY, mfderivReal_congr_of_eventuallyEq he]
  have hYnn (x : M) : 0 ≤ Y.lieDeriv g x := by
    obtain ⟨n, hEq, _⟩ := hLie x
    rw [hEq]
    exact (S n).X_self_nn x
  have hYpos (x : M) : 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x := by
    obtain ⟨N, V, hV, hxV, hG⟩ := hloc x
    have he : g =ᶠ[𝓝 x] F N := Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
    have hY := (hG N le_rfl x hxV).2
    have hLieEq : Y.lieDeriv g x = (X N).lieDeriv (F N) x := by
      unfold SmoothVectorField.lieDeriv
      rw [hY, mfderivReal_congr_of_eventuallyEq he]
    rw [hLieEq, isCriticalPt_congr_of_eventuallyEq he]
    exact (S N).X_self_pos x
  have hwallEq (x : M) : ∃ n : ℕ, Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x =
      (S n).X_self.lieDeriv ((S n).r_sm ∘ Subtype.val) x := by
    obtain ⟨n, _, hY⟩ := hLie x
    refine ⟨n, ?_⟩
    unfold SmoothVectorField.lieDeriv
    rw [hr n, hY]
  have hWalls : HasAlternatingWallSigns (S 0).r_sm (S 0).slabCut (S 0).δ_wall true Y := by
    refine ⟨fun k x hx => ?_, fun k x hx => ?_⟩
    · change 0 < Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x
      obtain ⟨n, hn⟩ := hwallEq x
      rw [hn]
      exact (S n).X_self_walls.1 k x (by rw [hr n, hcut n, hwall n]; exact hx)
    · change Y.lieDeriv ((S 0).r_sm ∘ Subtype.val) x < 0
      obtain ⟨n, hn⟩ := hwallEq x
      rw [hn]
      exact (S n).X_self_walls.2 k x (by rw [hr n, hcut n, hwall n]; exact hx)
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d (S 0) C K hK hlf g Y (S 0).critIdx
    hgsm (fun x hx => (hOut x hx).1) hgBounds hgM hfin hnw hidxUnique hself hYnn hYpos hWalls
  let T := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_, hW', hr', hc', hw', hFg, _, hi'⟩ := built.2
  refine ⟨T, C', hW', hr', hc', hw', hi', ?_, ?_⟩
  · intro x; rw [hFg]; exact hcrit x
  · intro x
    obtain ⟨N, V, _, hxV, hG⟩ := hloc x
    refine ⟨N, fun n hn => ?_⟩
    have hEg : T.F_self x.1 = g x := congrFun hFg x
    rw [hEg]
    exact (hG n hn x hxV).1

private structure W2SameLevelIterState_A5 (S₀ : WallTrappedSelfIndexedStructure hU D eU δ) where
  S : WallTrappedSelfIndexedStructure hU D eU δ
  C : CappedBoundaryCollarData5D S
  Wctrl : S.Wctrl = S₀.Wctrl
  radius : S.r_sm = S₀.r_sm
  cuts : S.slabCut = S₀.slabCut
  walls : S.δ_wall = S₀.δ_wall
  index : S.critIdx = S₀.critIdx
  crit_iff : ∀ x : CappedInterior U,
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ↔ IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) x

/-- **Global locally finite iteration from move (2)**:
given `hMove : W2SingleCritToExactLevel5D_A5`, proves `W2WallTrappedSameLevel5D_A5`. -/
theorem w2_sameLevel_of_singleCritMove_A5 (hMove : W2SingleCritToExactLevel5D_A5) :
    W2WallTrappedSameLevel5D_A5 := by
  classical
  intro P _ _ _ _ _ U hU D eU δ S₀ C₀ hNo05
  let I := {p : CappedInterior U // IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p}
  have hcount : Set.Countable {p : CappedInterior U | IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p} :=
    S₀.toBoundedSpread.crit_countable
  let _ : Countable I := hcount.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat I
  have hmOf_ex : ∀ p : I, ∃ m : ℕ, p.1 ∈ slabO1 S₀.r_sm S₀.slabCut m := fun p =>
    exists_slabO1_of_no_wall S₀.slabCut_step (fun k => (S₀.δ_wall_bounds k).1) (S₀.crit_no_wall p.1 p.2)
  choose mOf hmOf using hmOf_ex
  let W : ℕ → Set (CappedCylinder U) := fun n =>
    if h : ∃ p : I, e p = n then
      (Subtype.val : CappedInterior U → CappedCylinder U) '' slabO5 S₀.r_sm S₀.slabCut (mOf h.choose)
    else ∅
  have hWlf : LocallyFinite W := by
    intro z
    let M : ℕ := Nat.ceil (max 0 (S₀.r_sm z + 1)) + 1
    have hM_gt : S₀.r_sm z < S₀.slabCut M := by
      have h1 : (M : ℝ) + 3 / 4 < S₀.slabCut M := (S₀.slabCut_Ioo M).1
      have h2 : max 0 (S₀.r_sm z + 1) ≤ (Nat.ceil (max 0 (S₀.r_sm z + 1)) : ℝ) := Nat.le_ceil _
      have h3 : S₀.r_sm z + 1 ≤ max 0 (S₀.r_sm z + 1) := le_max_right _ _
      have h4 : (M : ℝ) = (Nat.ceil (max 0 (S₀.r_sm z + 1)) : ℝ) + 1 := by dsimp [M]; push_cast; ring
      linarith
    let V : Set (CappedCylinder U) := {y | S₀.r_sm y < S₀.slabCut M}
    have hV : V ∈ 𝓝 z := (isOpen_lt S₀.r_sm_continuous continuous_const).mem_nhds hM_gt
    let A : Set I := {p : I | S₀.r_sm p.1.1 ≤ S₀.slabCut (M + 2)}
    have hAf : A.Finite := by
      refine ((S₀.crit_in_sublevel_finite (M + 2)).preimage Subtype.val_injective.injOn).subset ?_
      intro p hp; exact ⟨p.2, hp⟩
    refine ⟨V, hV, (hAf.image e).subset ?_⟩
    intro n hn
    by_cases h : ∃ p : I, e p = n
    · obtain ⟨y, hyW, hyV⟩ := hn
      have hyW' : y ∈ (Subtype.val : CappedInterior U → CappedCylinder U) ''
          slabO5 S₀.r_sm S₀.slabCut (mOf h.choose) := by
        simpa only [W, dite_eq_left h] using hyW
      rcases hyW' with ⟨w, hwO5, rfl⟩
      have hyV' : S₀.r_sm w.1 < S₀.slabCut M := hyV
      have hm_le : mOf h.choose ≤ M + 2 := by
        by_contra hgt; push Not at hgt
        have h3 : 3 ≤ mOf h.choose := by omega
        have hB5 : w ∈ slabB5 S₀.r_sm S₀.slabCut (mOf h.choose) :=
          openWallWindow_subset_closed _ _ _ _ hwO5
        have hge : S₀.slabCut (mOf h.choose - 3) ≤ S₀.r_sm w.1 := slabB5_r_ge h3 hB5
        have hmono : S₀.slabCut M ≤ S₀.slabCut (mOf h.choose - 3) :=
          S₀.slabCut_strictMono.monotone (by omega)
        linarith
      have hp_lt : S₀.r_sm h.choose.1.1 < S₀.slabCut (mOf h.choose) :=
        slabO1_r_lt (mOf h.choose) (hmOf h.choose)
      have hp_le : S₀.r_sm h.choose.1.1 ≤ S₀.slabCut (M + 2) :=
        le_trans hp_lt.le (S₀.slabCut_strictMono.monotone hm_le)
      exact ⟨h.choose, hp_le, h.choose_spec⟩
    · have hm : W n = ∅ := dite_eq_right h
      change (W n ∩ V).Nonempty at hn
      rw [hm, Set.empty_inter] at hn
      exact (Set.not_nonempty_empty hn).elim
  let Z₀ : W2SameLevelIterState_A5 S₀ := ⟨S₀, C₀, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩
  have step : ∀ (n : ℕ) (A : W2SameLevelIterState_A5 S₀),
      ∃ (B : W2SameLevelIterState_A5 S₀) (K : Set (CappedInterior U)),
        IsCompact K ∧ (Subtype.val : CappedInterior U → CappedCylinder U) '' K ⊆ W n ∧
        (∀ x ∉ K, B.S.F_self x.1 = A.S.F_self x.1 ∧ B.S.X_self.toFun x = A.S.X_self.toFun x) ∧
        (∀ x : CappedInterior U, IsCriticalPt 5 (B.S.F_self ∘ Subtype.val) x ↔
          IsCriticalPt 5 (A.S.F_self ∘ Subtype.val) x) ∧
        (∀ p : I, e p = n → B.S.F_self p.1.1 = ((S₀.critIdx p.1).1 : ℝ)) ∧
        (∀ q : I, e q ≠ n → B.S.F_self q.1.1 = A.S.F_self q.1.1) := by
    intro n A
    by_cases h : ∃ p : I, e p = n
    · let p := h.choose
      have hpA : IsCriticalPt 5 (A.S.F_self ∘ Subtype.val) p.1 := (A.crit_iff p.1).mpr p.2
      have hp_no05 : (A.S.critIdx p.1).1 ≠ 0 ∧ (A.S.critIdx p.1).1 ≠ 5 := by
        rw [A.index]; exact hNo05 p.1 p.2
      have hpmA : p.1 ∈ slabO1 A.S.r_sm A.S.slabCut (mOf p) := by
        rw [A.radius, A.cuts]; exact hmOf p
      obtain ⟨T, C', Kf, Kx, hW, hr, hcut, hwall, hi, hcrit, hKf, hKfsub, hKx, hKxsub,
          hFout, hXout, hpEq, hOther⟩ :=
        hMove A.S A.C p.1 hpA hp_no05.1 hp_no05.2 (mOf p) hpmA
      let B : W2SameLevelIterState_A5 S₀ :=
        ⟨T, C', hW.trans A.Wctrl, hr.trans A.radius, hcut.trans A.cuts,
          hwall.trans A.walls, hi.trans A.index, fun x => (hcrit x).trans (A.crit_iff x)⟩
      refine ⟨B, Kf ∪ Kx, hKf.union hKx, ?_, ?_, hcrit, ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [show W n = (Subtype.val : CappedInterior U → CappedCylinder U) ''
            slabO5 S₀.r_sm S₀.slabCut (mOf p) from dite_eq_left h]
        refine ⟨x, ?_, rfl⟩
        have hxO5 : x ∈ slabO5 A.S.r_sm A.S.slabCut (mOf p) := by
          rcases hx with h1 | h2
          · exact hKfsub h1
          · exact hKxsub h2
        rwa [A.radius, A.cuts] at hxO5
      · intro x hx
        exact ⟨hFout x (fun h1 => hx (Or.inl h1)), hXout x (fun h2 => hx (Or.inr h2))⟩
      · intro q hq
        have hqp : q = p := he (hq.trans h.choose_spec.symm)
        subst hqp
        simpa [B, A.index] using hpEq
      · intro q hq
        have hne : q.1 ≠ p.1 := fun hEq => hq (by have : q = p := Subtype.ext hEq; rw [this]; exact h.choose_spec)
        exact hOther q.1 ((A.crit_iff q.1).mpr q.2) hne
    · refine ⟨A, ∅, isCompact_empty, by simp, fun _ _ => ⟨rfl, rfl⟩, fun _ => Iff.rfl, ?_, fun _ _ => rfl⟩
      intro p hp; exact (h ⟨p, hp⟩).elim
  choose next K_step hKcpt hKsub hOut hCritStep hHit hKeep using step
  let seq : ℕ → W2SameLevelIterState_A5 S₀ := Nat.rec Z₀ (fun n st => next n st)
  let K : ℕ → Set (CappedInterior U) := fun n => K_step n (seq n)
  have hK_lf : LocallyFinite (fun n => (Subtype.val : CappedInterior U → CappedCylinder U) '' K n) := by
    intro z
    obtain ⟨V, hV, hfin⟩ := hWlf z
    refine ⟨V, hV, hfin.subset ?_⟩
    rintro n ⟨y, hyK, hyV⟩
    exact ⟨y, hKsub n (seq n) hyK, hyV⟩
  obtain ⟨T, CT, hTW, hTr, hTcut, hTwall, hTidx, hTcrit, hTstab⟩ :=
    exists_w2_wallTrapped_sameCrit_limit_A5 (fun n => (seq n).S) C₀ K
      (fun n => hKcpt n (seq n)) hK_lf
      (fun n => (seq n).Wctrl) (fun n => (seq n).radius) (fun n => (seq n).cuts)
      (fun n => (seq n).walls) (fun n => (seq n).index)
      (fun n x hx => (hOut n (seq n) x hx).1) (fun n x hx => (hOut n (seq n) x hx).2)
      (fun n x => hCritStep n (seq n) x)
  have hSame : W2SameLevel T.toBoundedSpread := by
    intro w hw
    have hw0 : IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) w := (hTcrit w).mp hw
    let p : I := ⟨w, hw0⟩
    have hval_ge : ∀ m : ℕ, e p + 1 ≤ m → (seq m).S.F_self w.1 = ((S₀.critIdx w).1 : ℝ) := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction d with
      | zero =>
        change (next (e p) (seq (e p))).S.F_self p.1.1 = ((S₀.critIdx p.1).1 : ℝ)
        exact hHit (e p) (seq (e p)) p rfl
      | succ d ih =>
        have hstep_eq : (seq (e p + 1 + (d + 1))).S.F_self p.1.1 =
            (seq (e p + 1 + d)).S.F_self p.1.1 := by
          have hne : e p ≠ e p + 1 + d := by omega
          exact hKeep (e p + 1 + d) (seq (e p + 1 + d)) p hne
        exact hstep_eq.trans (ih (by omega))
    obtain ⟨N, hN⟩ := hTstab w
    let N' := max N (e p + 1)
    change T.F_self w.1 = ((T.critIdx w).1 : ℝ)
    rw [hTidx, hN N' (le_max_left _ _), hval_ge N' (le_max_right _ _)]
    rfl
  exact ⟨T, CT, hTW, hTr, hTcut, hTwall, hTidx, hTcrit, hSame⟩

/-- **UNCONDITIONAL PROOF OF `W2WallTrappedSameLevel5D_A5`**:
discharges `W2WallTrappedSameLevel5D_A5` by feeding `w2_singleCritToExactLevel_A5` into
`w2_sameLevel_of_singleCritMove_A5`. -/
theorem w2_sameLevel_of_wallTrapped_A5 : W2WallTrappedSameLevel5D_A5 :=
  w2_sameLevel_of_singleCritMove_A5 w2_singleCritToExactLevel_A5

/-- One-line definitional bridge to the canonical Decision 14a statement name
`W2WallTrappedSameLevel5D_A1` (imported by S1B's repaired Step 1B consumer). -/
theorem w2_sameLevel_A1_of_wallTrapped_A5 : W2WallTrappedSameLevel5D_A1 :=
  w2_sameLevel_of_wallTrapped_A5

#print axioms w2_sameLevel_of_singleCritMove_A5
#print axioms w2_sameLevel_of_wallTrapped_A5
#print axioms w2_sameLevel_A1_of_wallTrapped_A5

end Poincare4DModern.Outer
