import Poincare4DModern.Outer.BKKPR20_Step1_A1_SameLevelStatement5D
import Poincare4DModern.Outer.BKKPR20_Step1_A5_SingleCritToLevel5D

/-!
# W2-A1 Same-Level Rearrangement Closure on `WallTrappedSelfIndexedStructure`

Proves `Poincare4DModern.Outer.W2WallTrappedSameLevel5D_A1` unconditionally via a
slab-by-slab locally finite iteration consuming A5's compiled single-critical-point
move (`w2_move_wallTrapped_critical_to_exact_level_A5`, per LEAD Decision 13).

Architecture:
1. `W2SingleCritToLevelMove5D_A1`: explicit interface for moving a single saddle
   critical point (`1 ≤ critIdx p ≤ 4`) in `slabO1 m` to exact height `(critIdx p).1`
   with compact supports inside `slabO5 m` and all other critical values unchanged.
2. `exists_w2_wallTrapped_sameCrit_limit_A1`: locally finite limit of compact interior
   edits preserving `Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `critIdx`, and the exact
   critical set (no `W2LocalDistinctCriticalHeights5D` or `W2CapFreeSlabs5D` required).
3. `w2_slab_to_exact_level_A1`: finite-set induction moving all critical points in
   `slabO1 m` to exact integer heights with combined compact support in `slabO5 m`.
4. `w2_slabO5_locallyFinite_A1`: proves `LocallyFinite` of the `slabO5 m` support family
   for arbitrary `slabCut` satisfying `slabCut_step` (no upper step bound assumed).
5. `w2WallTrappedSameLevel5D_of_singleCritMove_A1`: proves `W2WallTrappedSameLevel5D_A1`
   from `W2SingleCritToLevelMove5D_A1`.
6. `w2WallTrappedSameLevel5D_A1`: instantiates (5) with A5's compiled
   `w2_move_wallTrapped_critical_to_exact_level_A5` to close `W2WallTrappedSameLevel5D_A1`
   unconditionally.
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

/-- Single-critical-point exact same-level move interface consumed by W2-A1's
slab-by-slab iteration (instantiated by A5's compiled
`w2_move_wallTrapped_critical_to_exact_level_A5`, per LEAD Decision 13). -/
def W2SingleCritToLevelMove5D_A1 : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (_ : CappedBoundaryCollarData5D S)
    (p : CappedInterior U),
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) p →
    (S.critIdx p).1 ≠ 0 →
    (S.critIdx p).1 ≠ 5 →
    ∀ m : ℕ, p ∈ slabO1 S.r_sm S.slabCut m →
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 = ((S.critIdx p).1 : ℝ) ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1)

/-- Locally finite limit of a sequence of compact wall-trapped interior edits preserving
the exact critical set at every step (no distinct-critical-values assumption needed). -/
theorem exists_w2_wallTrapped_sameCrit_limit_A1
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
    have he : g =ᶠ[𝓝 x] F N :=
      Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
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
    have he : g =ᶠ[𝓝 x] F N :=
      Filter.eventually_of_mem (hV.mem_nhds hxV) fun y hy => (hG N le_rfl y hy).1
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
    have hTval : T.F_self x.1 = g x := congrFun hFg x
    rw [hTval]
    exact (hG n hn x hxV).1

/-- Move EVERY critical point in a finite subset `A ⊆ slabO1 m` (with no index 0/5)
to exact integer height `((S.critIdx p).1 : ℝ)`, with combined compact support inside
`slabO5 m`, leaving all critical points outside `A` at their original values. -/
private lemma w2_move_finset_in_slab_to_exact_level_A1
    (hMove : W2SingleCritToLevelMove5D_A1)
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (hNo05 : W2No05 S.toBoundedSpread)
    (m : ℕ) (A : Finset (CappedInterior U))
    (hA : ∀ p ∈ A, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ p ∈ slabO1 S.r_sm S.slabCut m) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (K : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact K ∧ K ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ K →
        S'.F_self x.1 = S.F_self x.1 ∧ S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ p ∈ A, S'.F_self p.1 = ((S.critIdx p).1 : ℝ)) ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ∉ A → S'.F_self q.1 = S.F_self q.1) := by
  classical
  induction A using Finset.induction_on generalizing S C with
  | empty =>
    exact ⟨S, C, ∅, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl,
      isCompact_empty, Set.empty_subset _, fun _ _ => ⟨rfl, rfl⟩,
      fun _ hp => False.elim (Finset.notMem_empty _ hp), fun _ _ _ => rfl⟩
  | @insert p B hpB ih =>
    have hA_B : ∀ q ∈ B, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q ∧ q ∈ slabO1 S.r_sm S.slabCut m :=
      fun q hq => hA q (Finset.mem_insert_of_mem hq)
    obtain ⟨S₁, C₁, K₁, hW₁, hr₁, hc₁, hw₁, hi₁, hcrit₁, hK₁_cpt, hK₁_sub, hK₁_out, hB_lvl, hB_other⟩ :=
      ih S C hNo05 hA_B
    have hp_info := hA p (Finset.mem_insert_self p B)
    have hp_crit₁ : IsCriticalPt 5 (S₁.F_self ∘ Subtype.val) p := (hcrit₁ p).mpr hp_info.1
    have hp_O1₁ : p ∈ slabO1 S₁.r_sm S₁.slabCut m := by rw [hr₁, hc₁]; exact hp_info.2
    have hp_no05 : (S₁.critIdx p).1 ≠ 0 ∧ (S₁.critIdx p).1 ≠ 5 := by
      rw [hi₁]; exact hNo05 p hp_info.1
    obtain ⟨S₂, C₂, Kf, Kx, hW₂, hr₂, hc₂, hw₂, hi₂, hcrit₂, hKf_cpt, hKf_sub, hKx_cpt, hKx_sub,
        hKf_out, hKx_out, hp_lvl, hp_other⟩ :=
      hMove S₁ C₁ p hp_crit₁ hp_no05.1 hp_no05.2 m hp_O1₁
    refine ⟨S₂, C₂, K₁ ∪ (Kf ∪ Kx),
      hW₂.trans hW₁, hr₂.trans hr₁, hc₂.trans hc₁, hw₂.trans hw₁, hi₂.trans hi₁,
      fun x => (hcrit₂ x).trans (hcrit₁ x),
      hK₁_cpt.union (hKf_cpt.union hKx_cpt),
      Set.union_subset hK₁_sub (Set.union_subset (by rw [hr₁, hc₁] at hKf_sub; exact hKf_sub)
        (by rw [hr₁, hc₁] at hKx_sub; exact hKx_sub)),
      fun x hx => ?_, fun q hq => ?_, fun q hqc hqnot => ?_⟩
    · have hx1 : x ∉ K₁ := fun h => hx (Or.inl h)
      have hxf : x ∉ Kf := fun h => hx (Or.inr (Or.inl h))
      have hxx : x ∉ Kx := fun h => hx (Or.inr (Or.inr h))
      exact ⟨(hKf_out x hxf).trans (hK₁_out x hx1).1, (hKx_out x hxx).trans (hK₁_out x hx1).2⟩
    · rcases Finset.mem_insert.mp hq with rfl | hqB
      · rw [hp_lvl, hi₁]
      · have hne : q ≠ p := fun hEq => hpB (hEq ▸ hqB)
        rw [hp_other q ((hcrit₁ q).mpr (hA_B q hqB).1) hne, hB_lvl q hqB]
    · have hne : q ≠ p := fun hEq => hqnot (hEq ▸ Finset.mem_insert_self p B)
      have hnotB : q ∉ B := fun hqB => hqnot (Finset.mem_insert_of_mem hqB)
      rw [hp_other q ((hcrit₁ q).mpr hqc) hne, hB_other q hqc hnotB]

omit [SecondCountableTopology P] [LocallyCompactSpace P] [ChartedSpace Euc4 P]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ P] in
/-- Every family of subsets `K m ⊆ slabO5 r_sm slabCut m` is locally finite on `CappedCylinder U`
under ONLY `slabCut_step` (no upper bound on `slabCut (k + 1) - slabCut k` required!). -/
private lemma w2_slabO5_family_locallyFinite_A1
    {r_sm : CappedCylinder U → ℝ} (hr_cont : Continuous r_sm)
    {slabCut : ℕ → ℝ} (hstep : ∀ k : ℕ, slabCut k + 1 / 4 ≤ slabCut (k + 1))
    (K : ℕ → Set (CappedInterior U))
    (hK_sub : ∀ m : ℕ, K m ⊆ slabO5 r_sm slabCut m) :
    LocallyFinite (fun m : ℕ => (Subtype.val : CappedInterior U → CappedCylinder U) '' K m) := by
  have hmono : StrictMono slabCut := strictMono_nat_of_lt_succ fun k => by linarith [hstep k]
  have hlin : ∀ k : ℕ, slabCut 0 + (k : ℝ) / 4 ≤ slabCut k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hst := hstep n
      push_cast
      linarith
  intro z
  obtain ⟨M, hM⟩ : ∃ M : ℕ, r_sm z < slabCut M := by
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * (r_sm z - slabCut 0))
    refine ⟨M, ?_⟩
    have := hlin M
    linarith
  let V : Set (CappedCylinder U) := {x : CappedCylinder U | r_sm x < slabCut M}
  have hV_open : IsOpen V := isOpen_lt hr_cont continuous_const
  refine ⟨V, hV_open.mem_nhds hM, (Set.finite_lt_nat (M + 3)).subset ?_⟩
  rintro m ⟨x, ⟨w, hwK, rfl⟩, hwV⟩
  change m < M + 3
  by_contra hge
  push Not at hge
  have hm3 : 3 ≤ m := by omega
  have hwB5 : w ∈ slabB5 r_sm slabCut m := openWallWindow_subset_closed _ _ _ _ (hK_sub m hwK)
  have hge_cut : slabCut (m - 3) ≤ r_sm w.1 := slabB5_r_ge hm3 hwB5
  have hM_le : slabCut M ≤ slabCut (m - 3) := hmono.monotone (by omega)
  have hw_lt : r_sm w.1 < slabCut M := hwV
  linarith

/-- **Abstract Decision 13 Reduction**: `W2SingleCritToLevelMove5D_A1 → W2WallTrappedSameLevel5D_A1`,
proved by slab-by-slab locally finite iteration over `m : ℕ` with zero distinct-height
or cap-free hypotheses. -/
theorem w2WallTrappedSameLevel5D_of_singleCritMove_A1
    (hMove : W2SingleCritToLevelMove5D_A1) :
    W2WallTrappedSameLevel5D_A1 := by
  classical
  intro P _ _ _ _ _ U hU D eU δ S₀ C₀ hNo05
  let M := CappedInterior U
  let critSet : Set M := {x : M | IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) x}
  let slabFinset : ℕ → Finset M := fun m =>
    ((S₀.crit_in_sublevel_finite m).subset fun x hx =>
      ⟨hx.1, (slabO1_r_lt m hx.2).le⟩ : (critSet ∩ slabO1 S₀.r_sm S₀.slabCut m).Finite).toFinset
  have hSlabFinset_mem (m : ℕ) (p : M) :
      p ∈ slabFinset m ↔ IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p ∧ p ∈ slabO1 S₀.r_sm S₀.slabCut m := by
    simp [slabFinset, critSet]
  let State : ℕ → Type := fun n =>
    { pair : Σ S : WallTrappedSelfIndexedStructure hU D eU δ, CappedBoundaryCollarData5D S //
      pair.1.Wctrl = S₀.Wctrl ∧ pair.1.r_sm = S₀.r_sm ∧ pair.1.slabCut = S₀.slabCut ∧
      pair.1.δ_wall = S₀.δ_wall ∧ pair.1.critIdx = S₀.critIdx ∧
      (∀ x : M, IsCriticalPt 5 (pair.1.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) x) ∧
      (∀ m < n, ∀ p : M, IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p →
        p ∈ slabO1 S₀.r_sm S₀.slabCut m → pair.1.F_self p.1 = ((S₀.critIdx p).1 : ℝ)) }
  have hStep : ∀ (n : ℕ) (st : State n),
      ∃ (st' : State (n + 1)) (K : Set M),
        IsCompact K ∧ K ⊆ slabO5 S₀.r_sm S₀.slabCut n ∧
        (∀ x : M, x ∉ K →
          st'.1.1.F_self x.1 = st.1.1.F_self x.1 ∧
          st'.1.1.X_self.toFun x = st.1.1.X_self.toFun x) := by
    intro n st
    obtain ⟨hW, hr, hc, hw, hi, hcrit, hdone⟩ := st.2
    have hNo05_n : W2No05 st.1.1.toBoundedSpread := by
      intro x hx
      change (st.1.1.critIdx x).1 ≠ 0 ∧ (st.1.1.critIdx x).1 ≠ 5
      rw [hi]
      exact hNo05 x ((hcrit x).mp hx)
    have hA : ∀ p ∈ slabFinset n,
        IsCriticalPt 5 (st.1.1.F_self ∘ Subtype.val) p ∧ p ∈ slabO1 st.1.1.r_sm st.1.1.slabCut n := by
      intro p hp
      have hm := (hSlabFinset_mem n p).mp hp
      exact ⟨(hcrit p).mpr hm.1, by rw [hr, hc]; exact hm.2⟩
    obtain ⟨S', C', K, hW', hr', hc', hw', hi', hcrit', hK_cpt, hK_sub, hK_out, hA_lvl, hA_other⟩ :=
      w2_move_finset_in_slab_to_exact_level_A1 hMove st.1.1 st.1.2 hNo05_n n (slabFinset n) hA
    have hmono : StrictMono S₀.slabCut := strictMono_nat_of_lt_succ fun k => by linarith [S₀.slabCut_step k]
    refine ⟨⟨⟨S', C'⟩, hW'.trans hW, hr'.trans hr, hc'.trans hc, hw'.trans hw, hi'.trans hi,
      fun x => (hcrit' x).trans (hcrit x), ?_⟩, K, hK_cpt, by rw [hr, hc] at hK_sub; exact hK_sub, hK_out⟩
    intro m hm p hp hpm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · have hp_not_n : p ∉ slabFinset n := by
        intro hmem
        have hpn := ((hSlabFinset_mem n p).mp hmem).2
        exact Set.disjoint_left.mp (slabO1_pairwise_disjoint hmono (Nat.ne_of_lt hlt)) hpm hpn
      rw [hA_other p ((hcrit p).mpr hp) hp_not_n]
      exact hdone m hlt p hp hpm
    · rw [hA_lvl p ((hSlabFinset_mem m p).mpr ⟨hp, hpm⟩), hi]
  let init : State 0 := ⟨⟨S₀, C₀⟩, rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl, fun _ hm => False.elim (Nat.not_lt_zero _ hm)⟩
  let seq : ∀ n : ℕ, State n := fun n =>
    Nat.rec init (fun k st => Classical.choose (hStep k st)) n
  let K : ℕ → Set M := fun n => Classical.choose (Classical.choose_spec (hStep n (seq n)))
  have hStep_spec (n : ℕ) :
      IsCompact (K n) ∧ K n ⊆ slabO5 S₀.r_sm S₀.slabCut n ∧
      (∀ x : M, x ∉ K n →
        (seq (n + 1)).1.1.F_self x.1 = (seq n).1.1.F_self x.1 ∧
        (seq (n + 1)).1.1.X_self.toFun x = (seq n).1.1.X_self.toFun x) :=
    Classical.choose_spec (Classical.choose_spec (hStep n (seq n)))
  let Sseq : ℕ → WallTrappedSelfIndexedStructure hU D eU δ := fun n => (seq n).1.1
  have hS0 : Sseq 0 = S₀ := rfl
  have hlf : LocallyFinite (fun n : ℕ => (Subtype.val : M → CappedCylinder U) '' K n) :=
    w2_slabO5_family_locallyFinite_A1 S₀.r_sm_continuous S₀.slabCut_step K (fun n => (hStep_spec n).2.1)
  obtain ⟨T, C', hWT, hrT, hcT, hwT, hiT, hcritT, hTlim⟩ :=
    exists_w2_wallTrapped_sameCrit_limit_A1 Sseq C₀ K (fun n => (hStep_spec n).1) hlf
      (fun n => (seq n).2.1) (fun n => (seq n).2.2.1) (fun n => (seq n).2.2.2.1)
      (fun n => (seq n).2.2.2.2.1) (fun n => (seq n).2.2.2.2.2.1)
      (fun n x hx => ((hStep_spec n).2.2 x hx).1)
      (fun n x hx => ((hStep_spec n).2.2 x hx).2)
      (fun n x => ((seq (n + 1)).2.2.2.2.2.2.1 x).trans ((seq n).2.2.2.2.2.2.1 x).symm)
  refine ⟨T, C', hWT, hrT, hcT, hwT, hiT, hcritT, ?_⟩
  intro p hp
  have hp₀ : IsCriticalPt 5 (S₀.F_self ∘ Subtype.val) p := (hcritT p).mp hp
  obtain ⟨m, hpm⟩ := exists_slabO1_of_no_wall S₀.slabCut_step (fun j => (S₀.δ_wall_bounds j).1) (S₀.crit_no_wall p hp₀)
  obtain ⟨N, hN⟩ := hTlim p
  let N' := max N (m + 1)
  have hTN' : T.F_self p.1 = (Sseq N').F_self p.1 := hN N' (le_max_left _ _)
  have hdone := (seq N').2.2.2.2.2.2.2 m (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)) p hp₀ hpm
  change T.F_self p.1 = ((T.critIdx p).1 : ℝ)
  rw [hTN', hdone, hiT]; rfl

/-- **Unconditional Closure of `W2WallTrappedSameLevel5D_A1`** (Decision 13):
combines W2-A1's slab-by-slab locally finite iteration with A5's compiled single-critical-point
move `w2_move_wallTrapped_critical_to_exact_level_A5`. -/
theorem w2WallTrappedSameLevel5D_A1 : W2WallTrappedSameLevel5D_A1 :=
  w2WallTrappedSameLevel5D_of_singleCritMove_A1
    (fun S C p hp hp0 hp5 m hpm =>
      w2_move_wallTrapped_critical_to_exact_level_A5 S C p hp hp0 hp5 m hpm)

#print axioms w2WallTrappedSameLevel5D_of_singleCritMove_A1
#print axioms w2WallTrappedSameLevel5D_A1

end Poincare4DModern.Outer
