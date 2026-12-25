import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthAssembly5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_PerRegionBarrier5D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite compact raw edits assembled with an actual spread estimate.
No strict wall sign hypothesis on the edited field is used. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

open private restrict_morse_chart_of_eventuallyEq_add_zf from
  Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2IncidenceReordering5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- A compact raw height edit with all critical values in the cylinder's
height interval has its whole image in that interval. -/
theorem w2_raw_bounded_trade_height_bounds
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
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

set_option maxHeartbeats 1500000 in
/-- A compact raw edit replacing the marked index-one critical point by
one index-three critical point in its correct height band preserves
bounded spread, with an explicit bound derived from the old spread and
the width of the compact support. -/
theorem w2_finish_raw_bounded_one_to_three_trade_5d
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C : BoundedSpreadBoundaryCollar5D S)
    (p q : CappedInterior U)
    (hp : IsCriticalPt 5 (S.F_self ∘ Subtype.val) p)
    (hip : S.critIdx p = 1)
    (hqold : ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) q)
    (K : Set (CappedInterior U)) (hK : IsCompact K) (hqK : q ∈ K)
    {d : ℝ} (hd : 0 ≤ d)
    (hKrad : ∀ w ∈ K, |S.r_sm w.1-S.r_sm p.1| ≤ d)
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
    (hqheight : 11/4 < g q ∧ g q < 13/4)
    (hbnd : ∀ w, 0 ≤ Y.lieDeriv g w)
    (hpos : ∀ w, 0 < Y.lieDeriv g w ↔ ¬ IsCriticalPt 5 g w) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.R_spread = 2*S.R_spread + 2*d ∧
      (∀ w, w ∉ K → T.F_self w.1 = S.F_self w.1 ∧ T.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w, IsCriticalPt 5 (T.F_self ∘ Subtype.val) w ↔ w=q ∨
        (IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ w≠p)) ∧
      T.critIdx q = 3 ∧ (∀ w, w ≠ q → T.critIdx w = S.critIdx w) ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → T.X_self.toFun w = S.X_self.toFun w) := by
  classical
  let M := CappedInterior U
  let idx : M → Fin 6 := fun w => if w=q then 3 else S.critIdx w
  have hidxq : idx q = 3 := if_pos rfl
  have hidxold (w : M) (h : w ≠ q) : idx w = S.critIdx w := if_neg h
  have hgOld (w : M) (hc : IsCriticalPt 5 (S.F_self ∘ Subtype.val) w) (hne : w ≠ p) :
      g w = S.F_self w.1 := (hold w hc hne).eq_of_nhds
  have hbounds := w2_raw_bounded_trade_height_bounds S K hK g hg (fun w hw => (hout w hw).1) (fun w hw => by
    rcases (hcrit w).mp hw with rfl|⟨hw,hne⟩
    · exact ⟨by linarith [hqheight.1],by linarith [hqheight.2]⟩
    · rw [hgOld w hw hne]
      exact S.F_self_int_bounds w)
  have hfin (R : ℝ) : {w : M | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ R}.Finite := by
    refine ((S.crit_in_sublevel_finite R).insert q).subset ?_
    intro w hw
    rcases (hcrit w).mp hw.1 with rfl|⟨hc,_⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨hc,hw.2⟩
  have hChart (w : M) (hw : IsCriticalPt 5 g w) :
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
  have hidxuniq (w : M) (hw : IsCriticalPt 5 g w) :
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph M Euc5),
        w ∈ φ'.source → φ' w = 0 →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g w + morseQuad k' 5 y) →
        k' = (idx w).1 := by
    intro k' hk' φ' h1 h2 h3 h4 h5
    let H : CappedCylinder U → ℝ := fun z => if hz : z∈CappedInterior U then g ⟨z,hz⟩ else 0
    have hH : (H ∘ Subtype.val : M → ℝ) = g := by funext z; simp [H]
    have hHs : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ (H ∘ Subtype.val : M → ℝ) := hH.symm ▸ hg
    have hHm : IsMorse 5 (H ∘ Subtype.val : M → ℝ) := hH.symm ▸ hg_morse
    have hHw : IsCriticalPt 5 (H ∘ Subtype.val : M → ℝ) w := hH.symm ▸ hw
    have hHv (z : M) : H z.1 = g z := congrFun hH z
    obtain ⟨k₀, _, huniq, _⟩ := morse_critical_point_chart_and_index hHs hHm w hHw
    obtain ⟨φ₀, hw0, hφ0w, hφ0_sm, hφ0s_sm, hquad0⟩ := hChart w hw
    have he1 := huniq k' hk' φ' h1 h2 h3 h4 (fun y hy => by simpa only [hHv] using h5 y hy)
    have he2 := huniq (idx w).1 (Nat.le_of_lt_succ (idx w).2) φ₀ hw0 hφ0w
      (hφ0_sm.of_le (by simp)) (hφ0s_sm.of_le (by simp)) (fun y hy => by simpa only [hHv] using hquad0 y hy)
    omega
  have hself (w : M) (hw : IsCriticalPt 5 g w) :
      g w ∈ Set.Ioo (((idx w).1 : ℝ)-1/4) (((idx w).1 : ℝ)+1/4) := by
    by_cases he : w=q
    · subst w
      rw [hidxq]
      norm_num
      exact hqheight
    · obtain ⟨hc,hnp⟩ := ((hcrit w).mp hw).resolve_left he
      rw [hgOld w hc hnp,hidxold w he]
      exact S.self_indexed w hc
  let Ks : Unit → Set M := fun _ => K
  let Rnew := 2*S.R_spread+2*d
  have hRnew : 0<Rnew := by dsimp [Rnew];linarith [S.R_spread_pos]
  have hdiam (x : M) (hx : x∈K) (y : M) (hy : y∈K) :
      |S.r_sm y.1-S.r_sm x.1| ≤ 2*d := by
    calc
      |S.r_sm y.1-S.r_sm x.1| = |(S.r_sm y.1-S.r_sm p.1)-(S.r_sm x.1-S.r_sm p.1)| := by congr 1;ring
      _ ≤ |S.r_sm y.1-S.r_sm p.1|+|S.r_sm x.1-S.r_sm p.1| := by
        simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (S.r_sm y.1-S.r_sm p.1) (-(S.r_sm x.1-S.r_sm p.1))
      _ ≤ 2*d := by linarith [hKrad x hx,hKrad y hy]
  have hspread (a b : ℝ) (hab : a≤b) (γ : ℝ → M) (hγ : IsPosCollinearCurve Y γ a b) :
      |S.r_sm (γ b).1-S.r_sm (γ a).1| ≤ Rnew := by
    have hh := uniform_global_spread_of_disjoint_F_separated_edits
      (K:=Ks) (X:=S.X_self) (Y:=Y) (r:=fun w : M => S.r_sm w.1) (Fintype.equivFin Unit)
      S.R_spread_pos.le (show 0≤2*d by positivity) (fun _ => hK.isClosed)
      (fun _ => hdiam) (fun w hw => (hout w (hw ())).2)
      S.X_self_spread (fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _) hab hγ
    simpa [Rnew,Ks,one_add_one_eq_two] using hh
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C Ks (fun _ => hK)
    (locallyFinite_of_finite _) g Y idx Rnew hRnew hg
    (fun w hw => (hout w (hw ())).1) hbounds hg_morse hfin hidxuniq hself hbnd hpos hspread
  let T := built.1.1
  obtain ⟨_,hW,hr,hFG,hX,hidx,hR⟩ := built.2
  have hFout (z : CappedCylinder U) (hz : ∀ i, z∉(Subtype.val : M → CappedCylinder U) '' Ks i) :
      T.F_self z = S.F_self z := by
    by_cases hzi : z∈CappedInterior U
    · have hh : T.F_self z = g ⟨z,hzi⟩ := congrFun hFG ⟨z,hzi⟩
      rw [hh]
      exact (hout _ (fun h => hz () ⟨⟨z,hzi⟩,h,rfl⟩)).1
    · rw [cappedInterior_eq_compl_ends] at hzi
      have h : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ _ at hzi;exact not_not.mp hzi
      rcases h with ⟨x,rfl⟩|⟨u,rfl⟩
      · rw [T.F_self_bot,S.F_self_bot]
      · rw [T.F_self_top,S.F_self_top]
  let C' := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C T Ks
    (fun _ => hK) (locallyFinite_of_finite _) hr hFout
  refine ⟨T,C',hW,hr,hR,?_,?_,by rw [hidx,hidxq],fun w hw => by rw [hidx,hidxold w hw],?_,?_,?_⟩
  · intro w hw
    exact ⟨(congrFun hFG w).trans (hout w hw).1,by rw [hX];exact (hout w hw).2⟩
  · intro w
    rw [hFG]
    exact hcrit w
  · intro z hz
    exact hz.1
  · intro z hz
    exact hz.1
  · intro w hw
    have hwK : w∉K := fun hk => by
      have hmem : w.1∈ ⋃ i, (Subtype.val : M → CappedCylinder U) '' Ks i :=
        Set.mem_iUnion.mpr ⟨(),w,hk,rfl⟩
      rcases hw with hw|hw <;> exact hw.2 hmem
    rw [hX]
    exact (hout w hwK).2

#print axioms w2_raw_bounded_trade_height_bounds
#print axioms w2_finish_raw_bounded_one_to_three_trade_5d
end Poincare4DModern.Outer
