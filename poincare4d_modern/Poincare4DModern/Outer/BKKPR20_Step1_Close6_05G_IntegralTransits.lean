-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05G_IntegralTransits.lean (sha256 d7005f506b4ed2ea6741eecb31fff7e106a4fc42bfb912c874a68fa8c3403795), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_DualTwists
import Poincare4DModern.Outer.BKKPR20_Step1_CancelLocalPart123
import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D

/-! Finite exact transit pieces through regular regions: turn a
height-parametrized positive-collinear segment into a genuine integral
curve on an open time domain, preserving its full image and endpoints.
This is the interface needed by 04B rather than merely orbit-set data. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- A complete flow agrees on a closed time interval with a continuous
segment solving the same ODE on the interior. -/
theorem w2_swarm_full_flow_matches_segment_5d
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {a b : ℝ} (hab : a < b) (γ : ℝ → M)
    (hγcont : ContinuousOn γ (Set.Icc a b))
    (hγ : X.IsIntegralCurve γ (Set.Ioo a b)) :
    ∀ t ∈ Set.Icc a b, Φ (t-a) (γ a) = γ t := by
  let m := (a+b)/2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  let β : ℝ → M := fun t => Φ (t-m) (γ m)
  have hβcont : Continuous β := hΦcont.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hβ : X.IsIntegralCurve β (Set.Ioo a b) := by
    refine ⟨hβcont.continuousOn, ?_⟩
    intro t ht e he hsrc
    have hd := (hΦcurve (γ m)).2 (t-m) (Set.mem_univ _) e he hsrc
    have htshift : HasDerivAt (fun s : ℝ => s-m) 1 t := (hasDerivAt_id t).sub_const m
    have hc := hd.scomp t htshift
    rw [one_smul] at hc
    exact hc
  have hβm : β m = γ m := by simp [β,hΦ0]
  have heq := X.integralCurve_unique_of_Ioo hm hβ hγ hβm
  have hcl : IsClosed {t ∈ Set.Icc a b | β t = γ t} :=
    isClosed_Icc.isClosed_eq hβcont.continuousOn hγcont
  have heq' : Set.Icc a b ⊆ {t ∈ Set.Icc a b | β t = γ t} := by
    have hsub := closure_minimal (s := Set.Ioo a b) (t := {t ∈ Set.Icc a b | β t = γ t})
      (fun t ht => ⟨Set.Ioo_subset_Icc_self ht,heq t ht⟩) hcl
    rwa [closure_Ioo hab.ne] at hsub
  intro t ht
  have ha := (heq' ⟨le_rfl,hab.le⟩).2
  have ht' := (heq' ht).2
  change Φ (a-m) (γ m) = γ a at ha
  change Φ (t-m) (γ m) = γ t at ht'
  rw [← ha,hΦadd,show t-a+(a-m)=t-m by ring]
  exact ht'

/-- An exact height-parametrized regular positive-collinear segment is
realized by a genuine integral curve, with no loss of points or angular
parameter at the ends. -/
theorem w2_swarm_integral_transit_of_height_path_5d
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
    (X : SmoothVectorField 5 M)
    {a b k : ℝ} (hab : a < b) (γ : ℝ → M)
    (hγ : IsPosCollinearCurve X γ a b)
    (hheight : ∀ t ∈ Set.Icc a b, F (γ t) = k+t)
    (hpos : ∀ t ∈ Set.Icc a b, 0 < X.lieDeriv F (γ t)) :
    ∃ (T : ℝ) (α : ℝ → M) (I : Set ℝ),
      0 < T ∧ IsOpen I ∧ Set.Icc (0:ℝ) T ⊆ I ∧ X.IsIntegralCurve α I ∧
      α 0 = γ a ∧ α T = γ b ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, ∃ s ∈ Set.Icc a b, α t = γ s := by
  let K := γ '' Set.Icc a b
  let U : Set M := {x | 0 < X.lieDeriv F x}
  have hKu : K ⊆ U := by rintro _ ⟨t,ht,rfl⟩; exact hpos t ht
  have hU : IsOpen U := isOpen_lt continuous_const (X.contMDiff_lieDeriv hF).continuous
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ.1
  obtain ⟨N,Wn,Kn,Φn,hWn,hKWn,hWnKn,_,hKnU,_,hN,_,hΦn0,hΦnadd,_,hΦnsm,hΦncurve,_⟩ :=
    exists_compact_normalized_collinear_flow_5d hF X hK hU hKu (fun _ hx => hx)
  obtain ⟨Y,Wy,Ky,Φy,hWy,hKWy,_,_,_,hY,_,_,hΦy0,hΦyadd,hΦysm,hΦycurve⟩ :=
    exists_w2_compact_cutoff_flow_5d X hK hU hKu
  let W := Wn ∩ Wy
  have hW : IsOpen W := hWn.inter hWy
  have hKW : K ⊆ W := fun _ hx => ⟨hKWn hx,hKWy hx⟩
  have hWpos : ∀ x ∈ W, 0 < X.lieDeriv F x := by
    -- Use the actual normalized chart field equality to force positivity
    -- on Wn, which lies inside the original positive open region.
    intro x hx
    exact by
      have : x ∈ U := by
        -- Membership in the cutoff neighborhood is in the compact support
        -- of the normalized field, which is contained in U.
        exact hKnU (hWnKn hx.1)
      exact this
  have hNcurve : N.IsIntegralCurve γ (Set.Ioo a b) := by
    refine ⟨hγ.1.mono Set.Ioo_subset_Icc_self,?_⟩
    intro t ht d hd hsrc
    obtain ⟨lam,hlam,hdγ⟩ := hγ.2 t ht
    have hfd : HasFDerivAt (F ∘ d.symm) (fderiv ℝ (F ∘ d.symm) (d (γ t))) (d (γ t)) :=
      ((contDiffOn_comp_chart_symm le_rfl hd hF).contDiffAt
        (d.open_target.mem_nhds (d.map_source hsrc))).differentiableAt (by simp) |>.hasFDerivAt
    have hchain := hfd.comp_hasDerivAt t (hdγ d hd hsrc)
    have hl := X.lieDeriv_chart hF hd (d.map_source hsrc)
    rw [d.left_inv hsrc] at hl
    rw [map_smul,smul_eq_mul,← hl] at hchain
    have hcont : ContinuousAt γ t := (hγ.1.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
    have hcomp : HasDerivAt (fun s => F (γ s)) (lam * X.lieDeriv F (γ t)) t := by
      apply hchain.congr_of_eventuallyEq
      filter_upwards [hcont.eventually (d.open_source.mem_nhds hsrc)] with s hs
      simp [d.left_inv hs]
    have hhd : HasDerivAt (fun s => F (γ s)) 1 t :=
      ((hasDerivAt_id t).const_add k).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) (fun s hs => hheight s (Set.Ioo_subset_Icc_self hs)))
    have he := hcomp.unique hhd
    have hlameq : lam = (X.lieDeriv F (γ t))⁻¹ :=
      by
        rw [← one_div]
        apply (eq_div_iff (hpos t (Set.Ioo_subset_Icc_self ht)).ne').2
        simpa only [one_div] using he
    have hxW := hKWn (show γ t ∈ K from ⟨t,Set.Ioo_subset_Icc_self ht,rfl⟩)
    have hcv : chartVec d N.toFun (d (γ t)) = lam • chartVec d X.toFun (d (γ t)) := by
      unfold chartVec
      rw [d.left_inv hsrc,hN _ hxW,hlameq,map_smul,map_smul]
    rw [hcv]
    exact hdγ d hd hsrc
  have hmatch := w2_swarm_full_flow_matches_segment_5d N Φn hΦn0 hΦnadd hΦnsm.continuous hΦncurve hab γ hγ.1 hNcurve
  have hstay : ∀ t ∈ Set.Icc (0:ℝ) (b-a), Φn t (γ a) ∈ W := by
    intro t ht
    have hs : a+t ∈ Set.Icc a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := hmatch (a+t) hs
    rw [show a+t-a=t by ring] at he
    rw [he]
    exact hKW ⟨_,hs,rfl⟩
  have hscale : ∀ x ∈ W, X.toFun x = X.lieDeriv F x • N.toFun x := by
    intro x hx
    rw [hN _ hx.1,smul_smul,mul_inv_cancel₀ (hWpos _ hx).ne',one_smul]
  obtain ⟨τ₁,T,v,hτ₁,hT,hτneg,hTpos,hvcont,hv₁,hv0,hvT,hvmap,hΦeq⟩ :=
    exists_reparam_integral_curve_pos_scale (X := N) (X_cut := N) (Y := X) (Y_cut := Y)
      hW (fun _ _ => rfl) (fun x hx => hY x hx.2)
      (X.contMDiff_lieDeriv hF).continuous.continuousOn hWpos hscale
      hΦn0 hΦnsm.continuous hΦncurve hΦy0 hΦyadd hΦysm.continuous hΦycurve
      (x := γ a) (t_a := 0) (t_b := b-a) le_rfl (sub_nonneg.mpr hab.le) hstay
  let α := fun t => Φy t (γ a)
  have hαcont : Continuous α := hΦysm.continuous.comp (continuous_id.prodMk continuous_const)
  let I := α ⁻¹' Wy
  have hαW : ∀ t ∈ Set.Icc (0:ℝ) T, α t ∈ W := fun t ht => by
    have hu : t ∈ Set.Icc τ₁ T := ⟨hτ₁.trans ht.1,ht.2⟩
    change Φy t (γ a) ∈ W
    rw [hΦeq t hu]
    exact hstay _ (hvmap t hu)
  refine ⟨T,α,I,hTpos (sub_pos.mpr hab),hWy.preimage hαcont,
    fun t ht => (hαW t ht).2,?_,hΦy0 _,?_,?_⟩
  · refine ⟨hαcont.continuousOn,?_⟩
    intro t ht e he hs
    have hd := (hΦycurve (γ a)).2 t (Set.mem_univ _) e he hs
    have hcv : chartVec e Y.toFun (e (α t)) = chartVec e X.toFun (e (α t)) := by
      unfold chartVec
      rw [e.left_inv hs,hY _ ht]
    rwa [hcv] at hd
  · change Φy T (γ a) = γ b
    rw [hΦeq T ⟨hτ₁.trans hT,le_rfl⟩,hvT]
    exact hmatch b ⟨hab.le,le_rfl⟩
  · intro t ht
    have hu : t ∈ Set.Icc τ₁ T := ⟨hτ₁.trans ht.1,ht.2⟩
    obtain hmap := hvmap t hu
    refine ⟨a+v t,⟨by linarith [hmap.1],by linarith [hmap.2]⟩,?_⟩
    change Φy t (γ a) = _
    rw [hΦeq t hu]
    have he := hmatch (a+v t) (by constructor <;> linarith [hmap.1,hmap.2])
    rw [show a+v t-a=v t by ring] at he
    exact he

#print axioms w2_swarm_full_flow_matches_segment_5d
#print axioms w2_swarm_integral_transit_of_height_path_5d
end Poincare4DModern.Outer.Close6
