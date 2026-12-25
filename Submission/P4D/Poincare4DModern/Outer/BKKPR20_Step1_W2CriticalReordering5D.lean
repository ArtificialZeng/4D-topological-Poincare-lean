import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_ZeroFiveElimination5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local same-index reorderings, retaining all critical points and their
indices. The earlier self-indexing engine allows the weak index inequality
and is thereby applicable to reordering critical values within one index band. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private WallTrappedMorseState WallTrappedMorseState.mk
  WallTrappedMorseState.F WallTrappedMorseState.X WallTrappedMorseState.crit_eq
  WallTrappedMorseState.g_sm WallTrappedMorseState.g_morse WallTrappedMorseState.chart_ex
  WallTrappedMorseState.F_int_bounds WallTrappedMorseState.inj_B5
  WallTrappedMorseState.X_nn WallTrappedMorseState.X_pos WallTrappedMorseState.X_walls
  move_single_crit_down_wallTrapped move_single_crit_up_wallTrapped
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Local distinctness sufficient for the finite critical-value reorderings.
Global distinctness is not needed. -/
def W2LocalDistinctCriticalHeights5D (S : WallTrappedSelfIndexedStructure hU D eU δ) : Prop :=
  ∀ m : ℕ, Set.InjOn (S.F_self ∘ Subtype.val)
    ({w : CappedInterior U | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w} ∩
      slabB5 S.r_sm S.slabCut m)

/-- Put one selected critical point in a prescribed open subinterval of its
own index band, retaining all other critical values, indices, and the local
distinctness invariant. The support is confined to its five-slab block.
Both upward and downward same-index swaps are covered. -/
theorem w2_move_wallTrapped_critical_within_index_band
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (p : CappedInterior U) (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (m : ℕ) (hpm : p ∈ slabO1 S.r_sm S.slabCut m)
    {lo hi : ℝ}
    (hlo : ((S.critIdx p).1 : ℝ) - 1 / 4 ≤ lo)
    (hhi : hi ≤ ((S.critIdx p).1 : ℝ) + 1 / 4)
    (hlt : lo < hi) :
    ∃ (S' : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S')
      (Kf Kx : Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.slabCut = S.slabCut ∧ S'.δ_wall = S.δ_wall ∧
      S'.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D S' ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x) ∧
      IsCompact Kf ∧ Kf ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact Kx ∧ Kx ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ x : CappedInterior U, x ∉ Kf → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, x ∉ Kx → S'.X_self.toFun x = S.X_self.toFun x) ∧
      S'.F_self p.1 ∈ Set.Ioo lo hi ∧
      (∀ q : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) q →
        q ≠ p → S'.F_self q.1 = S.F_self q.1) := by
  classical
  let critSet : Set (CappedInterior U) := {w | IsCriticalPt 5 (S.F_self ∘ Subtype.val) w}
  have hChart (x : CappedInterior U) (hx : x ∈ critSet) :
      ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
        x ∈ φ.source ∧ φ x = 0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, S.F_self (φ.symm y).1 = S.F_self x.1 + morseQuad (S.critIdx x).1 5 y := by
    obtain ⟨k,hk,φ,hsrc,hzero,hφ,hφs,hquad⟩ :=
      exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse x hx
    have hi := S.critIdx_unique x hx k hk φ hsrc hzero (hφ.of_le (by simp))
      (hφs.of_le (by simp)) hquad
    refine ⟨φ,hsrc,hzero,hφ,hφs,?_⟩
    intro y hy
    rw [← hi]
    exact hquad y hy
  let st : WallTrappedMorseState S.r_sm S.slabCut S.δ_wall (-(1/2 : ℝ)) (11/2 : ℝ) true critSet S.critIdx :=
    WallTrappedMorseState.mk S.F_self S.X_self S.F_self_continuous
      (fun x => Or.inl (by rw [S.F_self_bot]))
      (fun u => Or.inr (by rw [S.F_self_top]))
      S.F_self_int_bounds S.F_self_smooth_int S.F_self_isMorse rfl hChart hDistinct
      S.X_self_nn S.X_self_pos S.X_self_walls
  have hp_idx_lo : (0 : ℝ) ≤ ((S.critIdx p).1 : ℝ) := Nat.cast_nonneg _
  have hp_idx_hi : ((S.critIdx p).1 : ℝ) ≤ 5 := by
    exact_mod_cast (show (S.critIdx p).1 ≤ 5 by omega)
  have hA : -(1/2:ℝ) < lo := by linarith
  have hB : hi < (11/2:ℝ) := by linarith
  have hBand := S.self_indexed p hp
  have hDown : ∀ q ∈ critSet ∩ slabB5 S.r_sm S.slabCut m,
      lo < (WallTrappedMorseState.F st) q.1 → (WallTrappedMorseState.F st) q.1 < (WallTrappedMorseState.F st) p.1 → (S.critIdx p).1 ≤ (S.critIdx q).1 := by
    intro q hq hqlo hqp
    by_contra! hbad
    have hc : ((S.critIdx q).1 : ℝ) + 1 ≤ ((S.critIdx p).1 : ℝ) := by
      exact_mod_cast (show (S.critIdx q).1 + 1 ≤ (S.critIdx p).1 from hbad)
    have hh := (S.self_indexed q hq.1).2
    change lo < S.F_self q.1 at hqlo
    linarith
  have hUp : ∀ q ∈ critSet ∩ slabB5 S.r_sm S.slabCut m,
      (WallTrappedMorseState.F st) p.1 < (WallTrappedMorseState.F st) q.1 → (WallTrappedMorseState.F st) q.1 < hi → (S.critIdx q).1 ≤ (S.critIdx p).1 := by
    intro q hq hpq hqhi
    by_contra! hbad
    have hc : ((S.critIdx p).1 : ℝ) + 1 ≤ ((S.critIdx q).1 : ℝ) := by
      exact_mod_cast (show (S.critIdx p).1 + 1 ≤ (S.critIdx q).1 from hbad)
    have hh := (S.self_indexed q hq.1).1
    change S.F_self q.1 < hi at hqhi
    linarith
  have hmove : ∃ (st' : WallTrappedMorseState S.r_sm S.slabCut S.δ_wall (-(1/2 : ℝ)) (11/2 : ℝ) true critSet S.critIdx)
      (K_f K_x : Set (CappedInterior U)),
      IsCompact K_f ∧ K_f ⊆ slabO5 S.r_sm S.slabCut m ∧
      IsCompact K_x ∧ K_x ⊆ slabO5 S.r_sm S.slabCut m ∧
      (∀ z : CappedCylinder U, z ∉ Subtype.val '' K_f → (WallTrappedMorseState.F st') z = (WallTrappedMorseState.F st) z) ∧
      (∀ w ∉ K_x, (WallTrappedMorseState.X st').toFun w = (WallTrappedMorseState.X st).toFun w) ∧
      (WallTrappedMorseState.F st') p.1 ∈ Set.Ioo lo hi ∧
      (∀ q ∈ critSet, q ≠ p → (WallTrappedMorseState.F st') q.1 = (WallTrappedMorseState.F st) q.1) := by
    by_cases hd : lo < (WallTrappedMorseState.F st) p.1
    · exact move_single_crit_down_wallTrapped S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
        S.slabCut_step (fun k => (S.δ_wall_bounds k).1) (fun k => (S.δ_wall_bounds k).2)
        S.crit_in_sublevel_finite S.crit_no_wall st m p hp hpm hA hlt hB hd hDown
    · have hu : (WallTrappedMorseState.F st) p.1 < hi := (not_lt.mp hd).trans_lt hlt
      exact move_single_crit_up_wallTrapped S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
        S.slabCut_step (fun k => (S.δ_wall_bounds k).1) (fun k => (S.δ_wall_bounds k).2)
        S.crit_in_sublevel_finite S.crit_no_wall st m p hp hpm hA hlt hB hu hUp
  obtain ⟨st',Kf,Kx,hKf,hKfsub,hKx,hKxsub,hFout,hXout,hpIn,hOther⟩ := hmove
  let g : CappedInterior U → ℝ := (WallTrappedMorseState.F st') ∘ Subtype.val
  have hcrit (w : CappedInterior U) :
      IsCriticalPt 5 g w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w :=
    Set.ext_iff.mp (WallTrappedMorseState.crit_eq st') w
  have hfin (k : ℕ) : {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ S.slabCut k}.Finite :=
    (S.crit_in_sublevel_finite k).subset fun _ hw => ⟨(hcrit _).mp hw.1,hw.2⟩
  have hidx (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
        w ∈ φ'.source → φ' w = 0 →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g w + morseQuad k' 5 y) →
        k' = (S.critIdx w).1 := by
    intro k' hk' φ' h1 h2 h3 h4 h5
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index (WallTrappedMorseState.g_sm st') (WallTrappedMorseState.g_morse st') w hw
    obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := (WallTrappedMorseState.chart_ex st') w ((hcrit w).mp hw)
    have h1_eq := huniq k' hk' φ' h1 h2 h3 h4 h5
    have h2_eq := huniq (S.critIdx w).1 (Nat.le_of_lt_succ (S.critIdx w).2) φ₀ hw0 hφ0w
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  have hself (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      g w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1/4) (((S.critIdx w).1 : ℝ) + 1/4) := by
    by_cases he : w = p
    · subst w
      exact ⟨hlo.trans_lt hpIn.1,hpIn.2.trans_le hhi⟩
    · change (WallTrappedMorseState.F st') w.1 ∈ _
      rw [hOther w ((hcrit w).mp hw) he]
      exact S.self_indexed w ((hcrit w).mp hw)
  let K : Unit → Set (CappedInterior U) := fun _ => Kf ∪ Kx
  have hKcpt (i : Unit) : IsCompact (K i) := hKf.union hKx
  have hKlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i) :=
    locallyFinite_of_finite _
  have hgout (w : CappedInterior U) (hw : ∀ i, w ∉ K i) : g w = S.F_self w.1 :=
    hFout w.1 (by rintro ⟨z,hz,he⟩; exact hw () (Or.inl (Subtype.ext he ▸ hz)))
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C K hKcpt hKlf g (WallTrappedMorseState.X st') S.critIdx
    (WallTrappedMorseState.g_sm st') hgout (WallTrappedMorseState.F_int_bounds st') (WallTrappedMorseState.g_morse st') hfin
    (fun w hw => S.crit_no_wall w ((hcrit w).mp hw)) hidx hself (WallTrappedMorseState.X_nn st') (WallTrappedMorseState.X_pos st') (WallTrappedMorseState.X_walls st')
  let S' := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hW,hr,hs,hδw,hF,hX,hidxEq⟩ := built.2
  have hFc : S'.F_self ∘ Subtype.val = g := hF
  have hFeval (w : CappedInterior U) : S'.F_self w.1 = (WallTrappedMorseState.F st') w.1 := congrFun hFc w
  have hXeq : S'.X_self = (WallTrappedMorseState.X st') := hX
  have hDistinct' : W2LocalDistinctCriticalHeights5D S' := by
    unfold W2LocalDistinctCriticalHeights5D
    rw [hFc]
    change ∀ n, Set.InjOn g ({w | IsCriticalPt 5 g w} ∩ slabB5 S'.r_sm S'.slabCut n)
    rw [hr,hs,(WallTrappedMorseState.crit_eq st')]
    exact (WallTrappedMorseState.inj_B5 st')
  refine ⟨S',C',Kf,Kx,hW,hr,hs,hδw,hidxEq,hDistinct',?_,hKf,hKfsub,hKx,hKxsub,?_,?_,?_,?_⟩
  · intro x
    rw [hFc]
    exact hcrit x
  · intro x hx
    rw [hFeval]
    exact hFout x.1 (by rintro ⟨z,hz,he⟩; exact hx (Subtype.ext he ▸ hz))
  · intro x hx
    rw [hXeq]
    exact hXout x hx
  · rw [hFeval]
    exact hpIn
  · intro q hq hn
    rw [hFeval]
    exact hOther q hq hn

#print axioms w2_move_wallTrapped_critical_within_index_band

end Poincare4DModern.Outer
