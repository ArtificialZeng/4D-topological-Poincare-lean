import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2CriticalReordering5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2WallSafeCancelRotated5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A compact cancellation whose height support may cross walls assembles to
a full wall-trapped Morse structure provided its field support avoids the
walls. No extra height-range, critical-index, or wall-trapping hypotheses are
needed. All surviving critical values and germs are retained. -/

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

set_option maxHeartbeats 1400000 in
/-- Assemble the raw output of wall-safe local Milnor cancellation. Only the
field support must avoid the thick walls; the height support may cross them.
The original control, cuts, critical index map, and local distinctness survive.
The critical set is exactly the original set minus the open isolating region. -/
theorem w2_wallTrapped_of_wallSafe_cancellation_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (hDistinct : W2LocalDistinctCriticalHeights5D S)
    (W K K_field : Set (CappedInterior U)) (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W) (hKfield : IsCompact K_field)
    (hKfieldK : K_field ⊆ K)
    (hKfield_wall : ∀ w ∈ K_field, ∀ k : ℕ,
      S.δ_wall k < |S.r_sm w.1 - S.slabCut k|)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_out : ∀ x ∉ K, g x = S.F_self x.1)
    (hY_out : ∀ x ∉ K_field, Y.toFun x = S.X_self.toFun x)
    (hW_nc : ∀ x ∈ W, ¬ IsCriticalPt 5 g x)
    (hg_morse : IsMorse 5 g)
    (hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ T.critIdx = S.critIdx ∧ W2LocalDistinctCriticalHeights5D T ∧
      (T.F_self ∘ Subtype.val) = g ∧ T.X_self = Y ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x ∉ K_field, T.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ x ∉ W) ∧
      (∀ x, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
        T.F_self x.1 = S.F_self x.1 ∧
        ∃ V : Set (CappedInterior U), IsOpen V ∧ x ∈ V ∧
          ∀ z ∈ V, T.F_self z.1 = S.F_self z.1 ∧ T.X_self.toFun z = S.X_self.toFun z) := by
  classical
  have hg_ev_out (x : CappedInterior U) (hx : x ∉ K) :
      g =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val) :=
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun z hz => hg_out z hz
  have hcrit_iff (x : CappedInterior U) :
      IsCriticalPt 5 g x ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ x ∉ W := by
    by_cases hx : x ∈ W
    · exact ⟨fun hc => (hW_nc x hx hc).elim,fun hc => (hc.2 hx).elim⟩
    · have hxK : x ∉ K := fun h => hx (hKW h)
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out x hxK)]
      exact ⟨fun hc => ⟨hc,hx⟩,fun h => h.1⟩
  have hsurvive (x : CappedInterior U) (hx : IsCriticalPt 5 g x) : x ∉ K :=
    fun h => ((hcrit_iff x).mp hx).2 (hKW h)
  have hX_walls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y := by
    refine ⟨fun n w hwall => ?_,fun n w hwall => ?_⟩
    · have hout : w ∉ K_field := fun h => (not_lt_of_ge hwall) (hKfield_wall w h (2*n))
      change 0 < mfderivReal 5 (S.r_sm ∘ Subtype.val) w (Y.toFun w)
      rw [hY_out w hout]
      exact S.X_self_walls.1 n w hwall
    · have hout : w ∉ K_field := fun h => (not_lt_of_ge hwall) (hKfield_wall w h (2*n+1))
      change mfderivReal 5 (S.r_sm ∘ Subtype.val) w (Y.toFun w) < 0
      rw [hY_out w hout]
      exact S.X_self_walls.2 n w hwall
  have hfin (n : ℕ) : {w : CappedInterior U | IsCriticalPt 5 g w ∧
      S.r_sm w.1 ≤ S.slabCut n}.Finite :=
    (S.crit_in_sublevel_finite n).subset fun w hw => ⟨((hcrit_iff w).mp hw.1).1,hw.2⟩
  have hnw (w : CappedInterior U) (hw : IsCriticalPt 5 g w) (n : ℕ) :
      S.δ_wall n < |S.r_sm w.1-S.slabCut n| := S.crit_no_wall w ((hcrit_iff w).mp hw).1 n
  have hidx : ∀ x : CappedInterior U, IsCriticalPt 5 g x →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
        x ∈ φ'.source → φ' x = 0 →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g x + morseQuad k' 5 y) →
        k' = (S.critIdx x).1 := by
    intro x hcx k' hk' φ' hx_src hφx hφ_sm hφs_sm hquad
    have hcx' := (hcrit_iff x).mp hcx
    have hev := hg_ev_out x (hsurvive x hcx)
    obtain ⟨U_e, hUe_sub, hUe_open, hx_Ue⟩ := _root_.mem_nhds_iff.mp hev
    let V : Set (CappedInterior U) := φ'.source ∩ U_e
    have hV_open : IsOpen V := φ'.open_source.inter hUe_open
    let φ'' : OpenPartialHomeomorph (CappedInterior U) Euc5 := φ'.restrOpen V hV_open
    have hsrc : φ''.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
    refine S.critIdx_unique x hcx'.1 k' hk' φ'' (by rw [hsrc]; exact ⟨hx_src, hx_Ue⟩) hφx
      (hφ_sm.mono (by rw [hsrc]; exact Set.inter_subset_left))
      (hφs_sm.mono (by exact fun _ hy => hy.1)) (fun y hy => ?_)
    have hyV : φ''.symm y ∈ φ''.source := φ''.map_target hy
    rw [hsrc] at hyV
    have h1 : g (φ'.symm y) = S.F_self (φ'.symm y).1 := hUe_sub hyV.2
    have h2 : g x = S.F_self x.1 := hUe_sub hx_Ue
    have h3 := hquad y hy.1
    change S.F_self (φ'.symm y).1 = S.F_self x.1 + morseQuad k' 5 y
    linarith
  have hself (w : CappedInterior U) (hw : IsCriticalPt 5 g w) :
      g w ∈ Ioo (((S.critIdx w).1 : ℝ)-1/4) (((S.critIdx w).1 : ℝ)+1/4) := by
    rw [hg_out w (hsurvive w hw)]
    exact S.self_indexed w ((hcrit_iff w).mp hw).1
  have hbounds (x : CappedInterior U) : -(1/2 : ℝ) < g x ∧ g x < 11/2 := by
    by_cases hxK : x ∈ K
    · constructor
      · obtain ⟨x₀,hx₀K,hxmin⟩ := hK.exists_isMinOn ⟨x,hxK⟩ hg.continuous.continuousOn
        have hlo : -(1/2 : ℝ) < g x₀ := by
          by_contra! hle
          have hminW : ∀ y ∈ W, g x₀ ≤ g y := fun y _ => by
            by_cases hy : y ∈ K
            · exact hxmin hy
            · rw [hg_out y hy]; linarith [(S.F_self_int_bounds y).1]
          let e := chartAt Euc5 x₀
          have hsrc : x₀ ∈ e.source := mem_chart_source Euc5 x₀
          have hO : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
          have hm : e x₀ ∈ e.target ∩ e.symm ⁻¹' W := ⟨e.map_source hsrc,
            by rw [Set.mem_preimage,e.left_inv hsrc]; exact hKW hx₀K⟩
          have hloc : IsLocalMin (localRep 5 g x₀) (extChartAt (𝓘(ℝ,Euc5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g x₀ (e x₀) ≤ localRep 5 g x₀ y
            filter_upwards [hO.mem_nhds hm] with y hy
            have he : localRep 5 g x₀ (e x₀) = g x₀ := by
              change g (e.symm (e x₀)) = g x₀
              rw [e.left_inv hsrc]
            rw [he]
            exact hminW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g x₀ :=
            (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW_nc x₀ (hKW hx₀K) hcrit
        exact hlo.trans_le (hxmin hxK)
      · obtain ⟨x₀,hx₀K,hxmax⟩ := hK.exists_isMaxOn ⟨x,hxK⟩ hg.continuous.continuousOn
        have hhi : g x₀ < 11/2 := by
          by_contra! hge
          have hmaxW : ∀ y ∈ W, g y ≤ g x₀ := fun y _ => by
            by_cases hy : y ∈ K
            · exact hxmax hy
            · rw [hg_out y hy]; linarith [(S.F_self_int_bounds y).2]
          let e := chartAt Euc5 x₀
          have hsrc : x₀ ∈ e.source := mem_chart_source Euc5 x₀
          have hO : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
          have hm : e x₀ ∈ e.target ∩ e.symm ⁻¹' W := ⟨e.map_source hsrc,
            by rw [Set.mem_preimage,e.left_inv hsrc]; exact hKW hx₀K⟩
          have hloc : IsLocalMax (localRep 5 g x₀) (extChartAt (𝓘(ℝ,Euc5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g x₀ y ≤ localRep 5 g x₀ (e x₀)
            filter_upwards [hO.mem_nhds hm] with y hy
            have he : localRep 5 g x₀ (e x₀) = g x₀ := by
              change g (e.symm (e x₀)) = g x₀
              rw [e.left_inv hsrc]
            rw [he]
            exact hmaxW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g x₀ :=
            (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW_nc x₀ (hKW hx₀K) hcrit
        exact (hxmax hxK).trans_lt hhi
    · rw [hg_out x hxK]
      exact S.F_self_int_bounds x
  let Ks : Unit → Set (CappedInterior U) := fun _ => K
  have hKcpt (i : Unit) : IsCompact (Ks i) := hK
  have hKlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' Ks i) :=
    locallyFinite_of_finite _
  have hgout (w : CappedInterior U) (hw : ∀ i, w ∉ Ks i) : g w = S.F_self w.1 :=
    hg_out w (hw ())
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C Ks hKcpt hKlf g Y S.critIdx
    hg hgout hbounds hg_morse hfin hnw hidx hself hY_nn hY_pos hX_walls
  let T := built.1.1
  let C' : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_, hWctrl, hr, hcuts, hδw, hF, hX, hi⟩ := built.2
  have hFc : T.F_self ∘ Subtype.val = g := hF
  have hFeval (w : CappedInterior U) : T.F_self w.1 = g w := congrFun hFc w
  have hXeq : T.X_self = Y := hX
  have hDistinct' : W2LocalDistinctCriticalHeights5D T := by
    unfold W2LocalDistinctCriticalHeights5D
    rw [hFc,hr,hcuts]
    intro n x hx y hy heq
    have hx' := (hcrit_iff x).mp hx.1
    have hy' := (hcrit_iff y).mp hy.1
    apply hDistinct n ⟨hx'.1,hx.2⟩ ⟨hy'.1,hy.2⟩
    change S.F_self x.1 = S.F_self y.1
    rw [← hg_out x (hsurvive x hx.1), ← hg_out y (hsurvive y hy.1)]
    exact heq
  have hOut (x : CappedInterior U) (hx : x ∉ K) :
      T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x := by
    rw [hFeval,hXeq]
    exact ⟨hg_out x hx,hY_out x (fun h => hx (hKfieldK h))⟩
  refine ⟨T,C',hWctrl,hr,hcuts,hδw,hi,hDistinct',hFc,hXeq,hOut,?_,?_,?_⟩
  · intro x hx
    rw [hXeq]
    exact hY_out x hx
  · intro x
    rw [hFc]
    exact hcrit_iff x
  · intro x hx
    rw [hFc] at hx
    have hxK := hsurvive x hx
    exact ⟨(hOut x hxK).1,Kᶜ,hK.isClosed.isOpen_compl,hxK,hOut⟩

#print axioms w2_wallTrapped_of_wallSafe_cancellation_5d

end Poincare4DModern.Outer
