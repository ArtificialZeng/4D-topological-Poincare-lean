import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2RadialLocality5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Final normalization of a compact raw index-one trade. The intermediate
birth and cancellation need not be self-indexed: the surviving index-three
critical point can be raised locally after the cancellation. -/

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
  move_single_crit_up_wallTrapped
  from Submission.P4D.Poincare4DModern.Outer.WallTrappedSelfIndex5D

open private restrict_morse_chart_of_eventuallyEq_add_zf from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2IncidenceReordering5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- A compact raw height edit with all critical values in the cylinder's
height interval has its whole image in that interval. -/
theorem w2_raw_trade_height_bounds
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (K : Set (CappedInterior U)) (hK : IsCompact K)
    (g : CappedInterior U → ℝ) (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hout : ∀ x ∉ K, g x = S.F_self x.1)
    (hcrit : ∀ x, IsCriticalPt 5 g x → -(1/2:ℝ) < g x ∧ g x < 11/2) :
    ∀ x, -(1/2:ℝ) < g x ∧ g x < 11/2 := by
  intro x
  by_cases hx : x ∈ K
  · constructor
    · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨x,hx⟩ hg.continuous.continuousOn
      have hlo : -(1/2:ℝ) < g z := by
        by_contra! hbad
        have hm (y : CappedInterior U) : g z ≤ g y := by
          by_cases hy : y ∈ K
          · exact hmin hy
          · rw [hout y hy]
            exact hbad.trans (S.F_self_int_bounds y).1.le
        have hloc : IsLocalMin (localRep 5 g z) (extChartAt (𝓘(ℝ,Euc5)) z z) :=
          Filter.Eventually.of_forall (fun y => by
            change g ((chartAt Euc5 z).symm (chartAt Euc5 z z)) ≤ g ((chartAt Euc5 z).symm y)
            rw [(chartAt Euc5 z).left_inv (mem_chart_source Euc5 z)]
            exact hm _)
        have hc := (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
        exact (not_lt_of_ge hbad) (hcrit z hc).1
      exact hlo.trans_le (hmin hx)
    · obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hg.continuous.continuousOn
      have hhi : g z < 11/2 := by
        by_contra! hbad
        have hm (y : CappedInterior U) : g y ≤ g z := by
          by_cases hy : y ∈ K
          · exact hmax hy
          · rw [hout y hy]
            exact (S.F_self_int_bounds y).2.le.trans hbad
        have hloc : IsLocalMax (localRep 5 g z) (extChartAt (𝓘(ℝ,Euc5)) z z) :=
          Filter.Eventually.of_forall (fun y => by
            change g ((chartAt Euc5 z).symm y) ≤ g ((chartAt Euc5 z).symm (chartAt Euc5 z z))
            rw [(chartAt Euc5 z).left_inv (mem_chart_source Euc5 z)]
            exact hm _)
        have hc := (isCriticalPt_iff_localRep (hg.mdifferentiable (by simp) z)).mpr hloc.fderiv_eq_zero
        exact (not_lt_of_ge hbad) (hcrit z hc).2
      exact (hmax hx).trans_lt hhi
  · rw [hout x hx]
    exact S.F_self_int_bounds x

set_option maxHeartbeats 1800000 in
/-- Complete a raw compact index-one to index-three move. One new index-three
critical point, initially at a lower height, is raised into its index band by
the genuine wall-trapped local critical-value move; no new spread bound or
self-index hypothesis on the raw edited field is required. -/
theorem w2_finish_raw_one_to_three_trade_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (p q : CappedInterior U)
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hip : S.critIdx p = 1)
    (hqold : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (K : Set (CappedInterior U)) (hK : IsCompact K) (hqK : q ∈ K)
    (d : ℝ) (hKrad : ∀ w ∈ K, |S.r_sm w.1-S.r_sm p.1| ≤ d)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hg_morse : IsMorse 5 g)
    (hout : ∀ w ∉ K, g w = S.F_self w.1 ∧ Y.toFun w = S.X_self.toFun w)
    (hcrit : ∀ w, IsCriticalPt 5 g w ↔ w=q ∨
      (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p))
    (hold : ∀ w, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w → w≠p →
      g =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val))
    (hqchart : ∃ φ : OpenPartialHomeomorph (CappedInterior U) Euc5,
      q ∈ φ.source ∧ φ q = 0 ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
      ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
      ∀ y ∈ φ.target, g (φ.symm y) = g q + morseQuad 3 5 y)
    (hqheight : -(1/2:ℝ) < g q ∧ g q < 13/4)
    (hqwall : ∀ k, S.δ_wall k < |S.r_sm q.1-S.slabCut k|)
    (hDistinct : ∀ m, Set.InjOn g ({w | IsCriticalPt 5 g w} ∩
      slabB5 S.r_sm S.slabCut m))
    (hY_nn : ∀ w, 0 ≤ Y.lieDeriv g w)
    (hY_pos : ∀ w, 0 < Y.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w)
    (hYwalls : HasAlternatingWallSigns S.r_sm S.slabCut S.δ_wall true Y) :
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K' : Set (CappedInterior U)),
      IsCompact K' ∧ (∀ w ∈ K', |S.r_sm w.1-S.r_sm p.1| ≤ d+6) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ w, w ∉ K' → T.F_self w.1 = S.F_self w.1 ∧ T.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w ↔ w=q ∨
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p)) ∧
      T.critIdx q = 3 ∧ (∀ w, w ≠ q → T.critIdx w = S.critIdx w) := by
  classical
  let M := CappedInterior U
  let E : Set M := {w | IsCriticalPt 5 g w}
  let idx : M → Fin 6 := fun w => if w=q then 3 else S.critIdx w
  have hqE : q ∈ E := (hcrit q).mpr (Or.inl rfl)
  have hidxq : idx q = 3 := if_pos rfl
  have hidxold (w : M) (h : w ≠ q) : idx w = S.critIdx w := if_neg h
  have hgOld (w : M) (hc : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) (hne : w ≠ p) :
      g w = S.F_self w.1 := (hold w hc hne).eq_of_nhds
  have hbounds := w2_raw_trade_height_bounds S K hK g hg (fun w hw => (hout w hw).1) (fun w hw => by
    rcases (hcrit w).mp hw with rfl|⟨hw,hne⟩
    · exact ⟨hqheight.1,hqheight.2.trans (by norm_num)⟩
    · rw [hgOld w hw hne]
      exact S.F_self_int_bounds w)
  have hfin (k : ℕ) : (E ∩ {w | S.r_sm w.1 ≤ S.slabCut k}).Finite := by
    refine ((S.crit_in_sublevel_finite k).insert q).subset ?_
    intro w hw
    rcases (hcrit w).mp hw.1 with rfl|⟨hc,_⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hc,hw.2⟩
  have hnw (w : M) (hw : w ∈ E) (k : ℕ) : S.δ_wall k < |S.r_sm w.1-S.slabCut k| := by
    rcases (hcrit w).mp hw with rfl|⟨hc,_⟩
    · exact hqwall k
    · exact S.crit_no_wall w hc k
  have hChart (w : M) (hw : w∈E) :
      ∃ φ : OpenPartialHomeomorph M Euc5, w∈φ.source ∧ φ w=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target,g (φ.symm y)=g w+morseQuad (idx w).1 5 y := by
    by_cases h : w=q
    · subst w
      rw [hidxq]
      exact hqchart
    · obtain ⟨hc,hne⟩ := ((hcrit w).mp hw).resolve_left h
      obtain ⟨k,hk,φ,hsrc,hz,hφ,hφs,hquad⟩ :=
        exists_smooth_morse_chart S.F_self_smooth_int S.F_self_isMorse w hc
      have hi := S.critIdx_unique w hc k hk φ hsrc hz (hφ.of_le (by simp))
        (hφs.of_le (by simp)) hquad
      rw [hidxold w h,←hi]
      exact restrict_morse_chart_of_eventuallyEq_add_zf (c:=0) hsrc hz hφ hφs hquad
        (by simpa only [add_zero] using hold w hc hne)
  -- Extend the raw function continuously to the actual capped cylinder.
  let F : CappedCylinder U → ℝ := fun z => if hz : z ∈ CappedInterior U then g ⟨z,hz⟩ else S.F_self z
  have hF (w : M) : F w.1 = g w := by simp [F,w.2]
  have hFc : F ∘ Subtype.val = g := funext hF
  have hFout (z : CappedCylinder U) (hz : z ∉ (Subtype.val : M → CappedCylinder U) '' K) : F z = S.F_self z := by
    dsimp only [F]; split_ifs with h
    · exact (hout ⟨z,h⟩ (fun hh => hz ⟨⟨z,h⟩,hh,rfl⟩)).1
    · rfl
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hint : z∈CappedInterior U
    · apply (show ContinuousOn F (CappedInterior U) from by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (CappedInterior U).domRestrict F = g := funext hF
        rw [heq]; exact hg.continuous).continuousAt
      exact (isOpen_cappedInterior U).mem_nhds hint
    · have hz : z ∉ (Subtype.val : M → CappedCylinder U) '' K := by
        rintro ⟨w,_,rfl⟩;exact hint w.2
      exact S.F_self_continuous.continuousAt.congr
        (Filter.eventually_of_mem ((hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds hz)
          (fun y hy => (hFout y hy).symm))
  have hChartF : ∀ w ∈ E, ∃ φ : OpenPartialHomeomorph M Euc5,
      w∈φ.source ∧ φ w=0 ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target,F (φ.symm y).1=F w.1+morseQuad (idx w).1 5 y := by
    intro w hw
    obtain ⟨φ,h1,h2,h3,h4,h5⟩ := hChart w hw
    exact ⟨φ,h1,h2,h3,h4,by simpa only [hF] using h5⟩
  have hbot (x : P) : F (cappedBottom U x) = -(1/2:ℝ) := by
    have hn : cappedBottom U x ∉ CappedInterior U := by rw [cappedInterior_eq_compl_ends]; simp
    simp only [F,hn,dite_false,S.F_self_bot]
  have htop (u : U) : F (cappedTop U u) = 11/2 := by
    have hn : cappedTop U u ∉ CappedInterior U := by rw [cappedInterior_eq_compl_ends]; simp
    simp only [F,hn,dite_false,S.F_self_top]
  let st : WallTrappedMorseState S.r_sm S.slabCut S.δ_wall (-(1/2:ℝ)) (11/2:ℝ) true E idx :=
    WallTrappedMorseState.mk F Y hF_cont
      (fun x => Or.inl (hbot x).le)
      (fun u => Or.inr (htop u).ge)
      (by simpa only [hF] using hbounds)
      (hFc.symm ▸ hg) (hFc.symm ▸ hg_morse)
      (by rw [hFc]) hChartF (hFc.symm ▸ hDistinct)
      (hFc.symm ▸ hY_nn) (hFc.symm ▸ hY_pos) hYwalls
  obtain ⟨m,hqm⟩ := exists_slabO1_of_no_wall S.slabCut_step
    (fun k => (S.δ_wall_bounds k).1) hqwall
  have hidx_ge : ∀ w ∈ E ∩ slabB5 S.r_sm S.slabCut m,
      (WallTrappedMorseState.F st) q.1 < (WallTrappedMorseState.F st) w.1 →
        (WallTrappedMorseState.F st) w.1 < (13/4:ℝ) → (idx w).1 ≤ (idx q).1 := by
    intro w hw hlo hhi
    have hne : w≠q := fun hh => (lt_irrefl _ (hh ▸ hlo)).elim
    obtain ⟨hc,hnp⟩ := ((hcrit w).mp hw.1).resolve_left hne
    change F w.1 < 13/4 at hhi
    rw [hF,hgOld w hc hnp] at hhi
    rw [hidxq,hidxold w hne]
    by_contra! hb
    have hlow : (4:ℝ) ≤ ((S.critIdx w).1:ℝ) := by exact_mod_cast hb
    linarith [(S.self_indexed w hc).1]
  obtain ⟨st',Kf,Kx,hKf,hKfsub,hKx,hKxsub,hFout',hXout',hqIn,hOther⟩ :=
    move_single_crit_up_wallTrapped S.r_sm_continuous S.r_sm_proper S.r_sm_smooth_int
      S.slabCut_step (fun k => (S.δ_wall_bounds k).1) (fun k => (S.δ_wall_bounds k).2)
      hfin hnw st m q hqE hqm (lo:=11/4) (hi:=13/4)
      (by norm_num) (by norm_num) (by norm_num) (by change F q.1 < 13/4;rw [hF];exact hqheight.2) hidx_ge
  let G : M → ℝ := (WallTrappedMorseState.F st') ∘ Subtype.val
  have hCE (w : M) : IsCriticalPt 5 G w ↔ w∈E :=
    Set.ext_iff.mp (WallTrappedMorseState.crit_eq st') w
  have hidxuniq (w : M) (hw : IsCriticalPt 5 G w) :
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph M Euc5),
        w ∈ φ'.source → φ' w = 0 →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, G (φ'.symm y) = G w + morseQuad k' 5 y) →
        k' = (idx w).1 := by
    intro k' hk' φ' h1 h2 h3 h4 h5
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index
      (WallTrappedMorseState.g_sm st') (WallTrappedMorseState.g_morse st') w hw
    obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ :=
      (WallTrappedMorseState.chart_ex st') w ((hCE w).mp hw)
    have he1 := huniq k' hk' φ' h1 h2 h3 h4 h5
    have he2 := huniq (idx w).1 (Nat.le_of_lt_succ (idx w).2) φ₀ hw0 hφ0w
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) hquad0
    omega
  have hself (w : M) (hw : IsCriticalPt 5 G w) :
      G w ∈ Set.Ioo (((idx w).1 : ℝ)-1/4) (((idx w).1 : ℝ)+1/4) := by
    by_cases he : w=q
    · subst w
      rw [hidxq]
      norm_num at hqIn ⊢
      exact hqIn
    · have ⟨hc,hnp⟩ := ((hcrit w).mp ((hCE w).mp hw)).resolve_left he
      change (WallTrappedMorseState.F st') w.1 ∈ _
      rw [hOther w ((hCE w).mp hw) he]
      change F w.1 ∈ _
      rw [hF,hgOld w hc hnp,hidxold w he]
      exact S.self_indexed w hc
  let K' := K ∪ (Kf ∪ Kx)
  have hK' : IsCompact K' := hK.union (hKf.union hKx)
  have hGout (w : M) (hw : w∉K') : G w = S.F_self w.1 := by
    change (WallTrappedMorseState.F st') w.1 = _
    rw [hFout' w.1 (by rintro ⟨z,hz,he⟩; exact hw (Or.inr (Or.inl (Subtype.ext he ▸ hz))))]
    change F w.1 = _
    rw [hF]
    exact (hout w (fun h => hw (Or.inl h))).1
  let Ks : Unit → Set M := fun _ => K'
  let built := mkWallTrappedSelfIndexedOfInteriorEdit_5d S C Ks (fun _ => hK')
    (locallyFinite_of_finite _) G (WallTrappedMorseState.X st') idx
    (WallTrappedMorseState.g_sm st') (fun w hw => hGout w (hw ())) (WallTrappedMorseState.F_int_bounds st')
    (WallTrappedMorseState.g_morse st') (fun k => (hfin k).subset fun w hw => ⟨(hCE w).mp hw.1,hw.2⟩)
    (fun w hw => hnw w ((hCE w).mp hw)) hidxuniq hself
    (WallTrappedMorseState.X_nn st') (WallTrappedMorseState.X_pos st') (WallTrappedMorseState.X_walls st')
  let T := built.1.1
  let CT : CappedBoundaryCollarData5D built.1.1 := built.2.1 ▸ built.1.2.2
  obtain ⟨_,hW,hr,hcut,hwall,hFG,hX,hidx⟩ := built.2
  have hTdist : W2LocalDistinctCriticalHeights5D T := by
    unfold W2LocalDistinctCriticalHeights5D
    rw [hFG,hr,hcut,(WallTrappedMorseState.crit_eq st')]
    exact WallTrappedMorseState.inj_B5 st'
  refine ⟨T,CT,K',hK',?_,hW,hr,hcut,hwall,hTdist,?_,?_,by rw [hidx,hidxq],fun w hw => by rw [hidx,hidxold w hw]⟩
  · intro w hw
    have hd := hKrad q hqK
    rcases hw with h|h|h
    · linarith [hKrad w h]
    · calc
        |S.r_sm w.1-S.r_sm p.1| = |(S.r_sm w.1-S.r_sm q.1)+(S.r_sm q.1-S.r_sm p.1)| := by congr 1;ring
        _ ≤ |S.r_sm w.1-S.r_sm q.1|+|S.r_sm q.1-S.r_sm p.1| := abs_add_le _ _
        _ ≤ d+6 := by linarith [w2_slabO5_radius_bound S m hqm (hKfsub h)]
    · calc
        |S.r_sm w.1-S.r_sm p.1| = |(S.r_sm w.1-S.r_sm q.1)+(S.r_sm q.1-S.r_sm p.1)| := by congr 1;ring
        _ ≤ |S.r_sm w.1-S.r_sm q.1|+|S.r_sm q.1-S.r_sm p.1| := abs_add_le _ _
        _ ≤ d+6 := by linarith [w2_slabO5_radius_bound S m hqm (hKxsub h)]
  · intro w hw
    refine ⟨(congrFun hFG w).trans (hGout w hw),?_⟩
    rw [hX,hXout' w (fun h => hw (Or.inr (Or.inr h)))]
    change Y.toFun w = _
    exact (hout w (fun h => hw (Or.inl h))).2
  · intro w
    rw [hFG,hCE]
    exact hcrit w

#print axioms w2_raw_trade_height_bounds
#print axioms w2_finish_raw_one_to_three_trade_5d
end Poincare4DModern.Outer
