-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_BirthPlacement.lean (sha256 e43152e1506aa211d42b9378cac0247a1003bc041cd3e200624f9140cd5c467e), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05E_BirthTransits
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_01C_BeltFamily
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeRadialSchedule5D

/-! Birth placement retaining the certified transit data. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

theorem w2_swarm_place_transit_strip_births_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (hr : Continuous r)
    {X : SmoothVectorField 5 M}
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hpos : ∀ x, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {l c u : ℝ} (hlc : l < c) (hcu : c < u)
    (hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    (strip : W2SwarmStripProduct5D F hF X l c u hreg)
    {R D : ℝ}
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve X γ a b → |r (γ b) - r (γ a)| ≤ R)
    (a : ι → ℝ) (ha : ∀ s, {i : ι | a i ≤ s}.Finite)
    (y : ι → {x : M // F x = c}) (hy : Function.Injective y)
    (hyr : ∀ i, |r (y i).1 - a i| ≤ D)
    (h η : ι → ℝ) (hη : ∀ i, 0 < η i)
    (hh : ∀ i, l < h i - η i ∧ h i + η i < u)
    (O : ι → Set {x : M // F x = c}) (hO : ∀ i, IsOpen (O i)) (hyO : ∀ i, y i ∈ O i) :
    let p₀ := fun i => strip.Ψ (y i, h i)
    ∃ W : ι → Set M,
      (∀ i, IsOpen (W i)) ∧ (∀ i, p₀ i ∈ W i) ∧ Pairwise (Disjoint on W) ∧ LocallyFinite W ∧
      (∀ i x, x ∈ W i → |F x - h i| < η i ∧ |r x - a i| < D + R + 1 ∧ strip.π_M4 x ∈ O i) ∧
      Nonempty (W2SwarmTransitBirthData5D F X p₀ W η) := by
  intro p₀
  let _ : ChartedSpace Euc4 {x : M // F x = c} := regularLevelChartedSpace hF hreg
  let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : M // F x = c} := (regular_level_is_smooth_4manifold hF hreg).1
  have hh' : ∀ i, h i ∈ Set.Ioo l u := fun i => ⟨by linarith [(hh i).1, hη i], by linarith [(hh i).2, hη i]⟩
  have hp₀F : ∀ i, F (p₀ i) = h i := fun i => (strip.hΨ_inv (y i) (h i) (hh' i)).2
  have hp₀π : ∀ i, strip.π_M4 (p₀ i) = y i := fun i => (strip.hΨ_inv (y i) (h i) (hh' i)).1
  have hp₀inj : Function.Injective p₀ := fun i j hij => hy (by
    rw [← hp₀π i, ← hp₀π j, hij])
  have hp₀rad : ∀ i, |r (p₀ i) - a i| ≤ R + D := by
    intro i
    have hs := strip.radial_spread ⟨hlc, hcu⟩ hband hspread (y i) (hh' i)
    calc
      |r (p₀ i) - a i| = |(r (p₀ i) - r (y i).1) + (r (y i).1 - a i)| := by ring_nf
      _ ≤ |r (p₀ i) - r (y i).1| + |r (y i).1 - a i| := abs_add_le _ _
      _ ≤ R + D := add_le_add hs (hyr i)
  let K : ι → Set M := fun i => {p₀ i}
  have hKc : ∀ i, IsCompact (K i) := fun _ => isCompact_singleton
  have hKlf : LocallyFinite K :=
    w2_swarm_locallyFinite_of_radial_bound hr ha (D := R + D) fun i x hx => by
      have he : x = p₀ i := hx
      rw [he]
      exact hp₀rad i
  have hKpw : Pairwise (Disjoint on K) := fun i j hij =>
    Set.disjoint_left.mpr fun x hx hx' => hij (hp₀inj ((show x = p₀ i from hx).symm.trans (show x = p₀ j from hx')))
  let U := {x : M | l < F x ∧ F x < u}
  have hU : IsOpen U := (isOpen_lt continuous_const hF.continuous).inter (isOpen_lt hF.continuous continuous_const)
  let W₀ : ι → Set M := fun i =>
    (U ∩ strip.π_M4 ⁻¹' O i) ∩
      {x : M | |F x - h i| < η i ∧ |r x - a i| < D + R + 1}
  have hW₀open : ∀ i, IsOpen (W₀ i) := fun i =>
    (strip.hπ_sm.continuousOn.isOpen_inter_preimage hU (hO i)).inter
      ((isOpen_lt (hF.continuous.sub continuous_const).abs continuous_const).inter
        (isOpen_lt (hr.sub continuous_const).abs continuous_const))
  have hKsub : ∀ i, K i ⊆ W₀ i := fun i x hx => by
    have he : x = p₀ i := hx
    subst x
    refine ⟨⟨by change F (p₀ i) ∈ Set.Ioo l u; rw [hp₀F]; exact hh' i,
      by change strip.π_M4 (p₀ i) ∈ O i; rw [hp₀π]; exact hyO i⟩, ?_, ?_⟩
    · rw [hp₀F, sub_self, abs_zero]; exact hη i
    · linarith [hp₀rad i]
  obtain ⟨W,hWopen,hKW,hWW₀,hWpw⟩ := w2_swarm_disjoint_open_nhds_of_compact_lf hKc hKpw hKlf hW₀open hKsub
  have hpW : ∀ i, p₀ i ∈ W i := fun i => hKW i rfl
  have hWlf : LocallyFinite W :=
    w2_swarm_locallyFinite_of_radial_bound hr ha (D := D + R + 1)
      fun i x hx => (hWW₀ i hx).2.2.le
  have hpPos : ∀ i, 0 < X.lieDeriv F (p₀ i) := fun i => by
    apply hband
    · rw [hp₀F]; exact (hh' i).1
    · rw [hp₀F]; exact (hh' i).2
  exact ⟨W,hWopen,hpW,hWpw,hWlf,
    fun i x hx => ⟨(hWW₀ i hx).2.1,(hWW₀ i hx).2.2,(hWW₀ i hx).1.2⟩,
    w2_swarm_simultaneous_adapted_23_birth_transits_5d hF hnn hpos p₀ hpPos W hWopen hpW hWpw hWlf η hη⟩


/-- The centered strip projection is a first integral of the original
positive-collinear curves between any two heights in the strip. -/
theorem w2_swarm_strip_collinear_projection
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve X γ a b)
    (ha : l < F (γ a)) (hb : F (γ b) < u) :
    strip.π_M4 (γ a) = strip.π_M4 (γ b) := by
  by_cases he : a = b
  · rw [he]
  let N := {x : M // F x = c}
  let : ChartedSpace Euc4 N := regularLevelChartedSpace hF hreg
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ N := (regular_level_is_smooth_4manifold hF hreg).1
  let V : Set M := {x | l < F x ∧ F x < u}
  have hV : IsOpen V := (isOpen_lt continuous_const hF.continuous).inter (isOpen_lt hF.continuous continuous_const)
  have hm := isPosCollinearCurve_monotoneOn hγ hF hnn
  have hγV : ∀ t ∈ Set.Icc a b, γ t ∈ V := fun t ht =>
    ⟨ha.trans_le (hm ⟨le_rfl, hab⟩ ht ht.1), (hm ht ⟨hab, le_rfl⟩ ht.2).trans_lt hb⟩
  let g : ℝ → N := strip.π_M4 ∘ γ
  have hg : ContinuousOn g (Set.Icc a b) := strip.hπ_sm.continuousOn.comp hγ.1 hγV
  have hder : ∀ (t : ℝ) (ht : t ∈ Set.Ioo a b)
      (d : OpenPartialHomeomorph N Euc4),
      d ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ N → g t ∈ d.source →
      HasDerivAt (d ∘ g) 0 t := by
    intro t ht d hd hds
    let e := chartAt Euc5 (γ t)
    have hes : γ t ∈ e.source := mem_chart_source Euc5 (γ t)
    have het : e (γ t) ∈ e.target := e.map_source hes
    have hema : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas (γ t)
    let G : Euc5 → Euc4 := d ∘ strip.π_M4 ∘ e.symm
    let V' : Set M := V ∩ strip.π_M4 ⁻¹' d.source
    have hV' : IsOpen V' := strip.hπ_sm.continuousOn.isOpen_inter_preimage hV d.open_source
    let W := e.target ∩ e.symm ⁻¹' V'
    have hW : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV'
    have htW : e (γ t) ∈ W := ⟨het, by
      change e.symm (e (γ t)) ∈ V'
      rw [e.left_inv hes]
      exact ⟨hγV t (Set.Ioo_subset_Icc_self ht), hds⟩⟩
    have hG : ContDiffOn ℝ ∞ G W := contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas hd).comp
        (strip.hπ_sm.comp ((contMDiffOn_symm_of_mem_maximalAtlas hema).mono (fun _ h => h.1))
          (fun _ h => h.2.1)) (fun _ h => h.2.2))
    have hGd := (hG.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp) |>.hasFDerivAt
    let y := g t
    let s := F (γ t)
    have hs : s ∈ Set.Ioo l u := hγV t (Set.Ioo_subset_Icc_self ht)
    have hinv : strip.Ψ (y, s) = γ t := strip.hUcol_inv _ hs.1 hs.2
    have hγcont : ContinuousAt γ t := (hγ.1.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
    have hΨcont : ContinuousAt (fun τ : ℝ => strip.Ψ (y, τ)) s :=
      (strip.hΨ_sm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ => ⟨Set.mem_univ _, hτ⟩ : ∀ τ ∈ Set.Ioo l u, (y, τ) ∈ Set.univ ×ˢ Set.Ioo l u)).continuousAt
          (isOpen_Ioo.mem_nhds hs)
    have hvs : HasDerivAt (fun τ => e (strip.Ψ (y, τ)))
        ((X.lieDeriv F (γ t))⁻¹ • chartVec e X.toFun (e (γ t))) s := by
      have h := strip.hΨ_flow y s hs e hema (by rw [hinv]; exact hes)
      rwa [hinv] at h
    have hGd' : HasFDerivAt G (fderiv ℝ G (e (γ t))) (e (strip.Ψ (y, s))) := by
      rw [hinv]
      exact hGd
    have hvc := hGd'.comp_hasDerivAt s hvs
    have hvc' : HasDerivAt (fun _ : ℝ => d y)
        (fderiv ℝ G (e (γ t)) ((X.lieDeriv F (γ t))⁻¹ • chartVec e X.toFun (e (γ t)))) s := by
      apply (hvc.congr_of_eventuallyEq ?_)
      filter_upwards [hΨcont.eventually (e.open_source.mem_nhds (by change strip.Ψ (y, s) ∈ e.source; rw [hinv]; exact hes)),
        isOpen_Ioo.mem_nhds hs] with τ hτ hτ'
      change d y = d (strip.π_M4 (e.symm (e (strip.Ψ (y, τ)))))
      rw [e.left_inv hτ, (strip.hΨ_inv y τ hτ').1]
    have hz := hvc'.deriv.symm
    rw [deriv_const, map_smul, smul_eq_zero] at hz
    have hzero : fderiv ℝ G (e (γ t)) (chartVec e X.toFun (e (γ t))) = 0 :=
      hz.resolve_left (inv_ne_zero (ne_of_gt (hband _ hs.1 hs.2)))
    obtain ⟨k, _, hk⟩ := hγ.2 t ht
    have hc := hGd.comp_hasDerivAt t (hk e hema hes)
    rw [map_smul, hzero, smul_zero] at hc
    apply hc.congr_of_eventuallyEq
    filter_upwards [hγcont.eventually (e.open_source.mem_nhds hes)] with τ hτ
    change d (strip.π_M4 (γ τ)) = d (strip.π_M4 (e.symm (e (γ τ))))
    rw [e.left_inv hτ]
  let f : Set.Ioo a b → N := fun t => g t
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    let d := chartAt Euc4 (g t.1)
    have hd : d ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ N := IsManifold.chart_mem_maximalAtlas (g t.1)
    have hds : g t.1 ∈ d.source := mem_chart_source Euc4 (g t.1)
    have hc : ContinuousAt g t.1 := (hg.mono Set.Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds t.2)
    have hh : Set.Ioo a b ∩ g ⁻¹' d.source ∈ 𝓝 t.1 :=
      inter_mem (isOpen_Ioo.mem_nhds t.2) (hc.preimage_mem_nhds (d.open_source.mem_nhds hds))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hh
    have hdiff : DifferentiableOn ℝ (d ∘ g) (Metric.ball t.1 ε) := fun z hz =>
      (hder z (hball hz).1 d hd (hball hz).2).differentiableAt.differentiableWithinAt
    have hder0 : Set.EqOn (deriv (d ∘ g)) 0 (Metric.ball t.1 ε) := fun z hz =>
      (hder z (hball hz).1 d hd (hball hz).2).deriv
    have hnear : ∀ᶠ v : Set.Ioo a b in 𝓝 t, v.1 ∈ Metric.ball t.1 ε :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    filter_upwards [hnear] with v hv
    have hEq := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball t.1 ε).isPreconnected hdiff hder0 hv (Metric.mem_ball_self hε)
    exact d.injOn (hball hv).2 hds hEq
  have hlt : a < b := lt_of_le_of_ne hab he
  have : PreconnectedSpace (Set.Ioo a b) := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo a b).isPreconnected
  let t₀ : Set.Ioo a b := ⟨(a+b)/2, by constructor <;> linarith⟩
  have hconst : Set.EqOn g (fun _ => f t₀) (Set.Ioo a b) := fun t ht =>
    hf.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ ⟨t,ht⟩) (Set.mem_univ t₀)
  have hclosed : IsClosed {t ∈ Set.Icc a b | g t = f t₀} :=
    isClosed_Icc.isClosed_eq hg continuous_const.continuousOn
  have hc : closure (Set.Ioo a b) ⊆ {t ∈ Set.Icc a b | g t = f t₀} :=
    closure_minimal (fun t ht => ⟨Set.Ioo_subset_Icc_self ht, hconst ht⟩) hclosed
  rw [closure_Ioo he] at hc
  exact (hc ⟨le_rfl, hab⟩).2.trans (hc ⟨hab, le_rfl⟩).2.symm

/-- Controlled spread of the entire actual born pair when its compact
supports project into mutually disjoint protected middle-level sets.
No radial gap between the individual birth boxes is required. -/
theorem w2_swarm_transit_birth_spread_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWlf : LocallyFinite W) (hWpw : Pairwise (Disjoint on W))
    (O : ι → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo l u ∧ strip.π_M4 x ∈ O i)
    (a : ι → ℝ) {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hWrad : ∀ i x, x ∈ W i → |r x - a i| ≤ d)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve X γ a b → |r (γ b) - r (γ a)| ≤ R) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve B.X_born γ a b → |r (γ b) - r (γ a)| ≤ 2*d+2*R := by
  refine w2_spread_of_no_crossing_supports r (by linarith : 0 ≤ 2*d) hR hspread
    B.K_box (fun i => (B.hK_cpt i).1)
    (hWlf.subset (fun i => (B.hK_cpt i).2))
    (fun i j hij => Set.disjoint_left.mpr (fun x hxi hxj =>
      Set.disjoint_left.mp (hWpw hij) ((B.hK_cpt i).2 hxi) ((B.hK_cpt j).2 hxj)))
    (fun i x y hx hy => ?_) B.hX_out ?_
  · have hx' := hWrad i x ((B.hK_cpt i).2 hx)
    have hy' := hWrad i y ((B.hK_cpt i).2 hy)
    rw [abs_le] at hx' hy' ⊢
    constructor <;> linarith
  · intro i j hij s t hst γ hγ hs ht
    have hsi := hWstrip i (γ s) ((B.hK_cpt i).2 hs)
    have htj := hWstrip j (γ t) ((B.hK_cpt j).2 ht)
    have he := w2_swarm_strip_collinear_projection hnn strip hband hst hγ hsi.1.1 htj.1.2
    exact Set.disjoint_left.mp (hOpw hij) hsi.2 (he.symm ▸ htj.2)

/-- Combine the two directed circle families before choosing protected
neighborhoods. In particular the neighborhoods are disjoint also between
the forward and reverse families. -/
theorem w2_swarm_joint_belt_neighborhoods_5d
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (T : WallTrappedSelfIndexedStructure hU D eU δ)
    (I₁ I₄ : Type)
    (p₁ : I₁ → CappedInterior U) (p₄ : I₄ → CappedInterior U)
    (hp₁ : Function.Injective p₁) (hp₄ : Function.Injective p₄)
    (hc₁ : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p₁ i))
    (hc₄ : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p₄ i))
    (hind₁ : ∀ i, (T.critIdx (p₁ i)).1 = 1)
    (hind₄ : ∀ i, (T.critIdx (p₄ i)).1 = 4)
    (dataLo : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.forward T) (p₁ i))
    (dataHi : ∀ i, W2SwarmBeltCircleData5D T (W2DirectedMorseData5D.reverse T) (p₄ i))
    (hlo : ∀ i j, i ≠ j → ∀ s t, (dataLo i).γ s ≠ (dataLo j).γ t)
    (hhi : ∀ i j, i ≠ j → ∀ s t, (dataHi i).γ s ≠ (dataHi j).γ t)
    (hcross : ∀ i j s t, (dataLo i).γ s ≠ (dataHi j).γ t) :
    let p := Sum.elim p₁ p₄
    let γ := Sum.elim (fun i => (dataLo i).γ) (fun i => (dataHi i).γ)
    let a := fun i => T.r_sm (p i).1
    (∀ i, -1 ≤ a i) ∧ (∀ s, {i : I₁ ⊕ I₄ | a i ≤ s}.Finite) ∧
    ∃ O : (I₁ ⊕ I₄) → Set (T.toBoundedSpread.intermediateLevel 2),
      (∀ i, IsOpen (O i)) ∧ (∀ i, Set.range (γ i) ⊆ O i) ∧
      Pairwise (Disjoint on O) ∧ LocallyFinite O ∧
      (∀ i x, x ∈ O i → |T.r_sm x.1.1 - a i| < 13) := by
  intro p γ a
  have hpinj : Injective p := by
    intro i j he
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (hp₁ he)
    · have h := congrArg (fun x => (T.critIdx x).1) he
      change (T.critIdx (p₁ i)).1 = (T.critIdx (p₄ j)).1 at h
      rw [hind₁, hind₄] at h
      omega
    · have h := congrArg (fun x => (T.critIdx x).1) he
      change (T.critIdx (p₄ i)).1 = (T.critIdx (p₁ j)).1 at h
      rw [hind₄, hind₁] at h
      omega
    · exact congrArg Sum.inr (hp₄ he)
  have hcrit : ∀ i, IsCriticalPt 5 (T.F_self ∘ Subtype.val) (p i) := fun i =>
    Sum.rec hc₁ hc₄ i
  obtain ⟨hlb, hfin⟩ := w2_trade_critical_anchors_finite T.toBoundedSpread p hpinj hcrit
  refine ⟨hlb,hfin,?_⟩
  let := T.toBoundedSpread.intermediateLevelChartedSpace 2
  have hγcont : ∀ i, Continuous (γ i) := fun i => by
    cases i with
    | inl i => exact (dataLo i).hγ_sm.continuous
    | inr i => exact (dataHi i).hγ_sm.continuous
  have hγper : ∀ i, Function.Periodic (γ i) (2 * Real.pi) := fun i => by
    cases i with
    | inl i => exact (dataLo i).hγ_per
    | inr i => exact (dataHi i).hγ_per
  have hrad : ∀ i t, |T.r_sm (γ i t).1.1 - a i| ≤ 12 := fun i t => by
    cases i with
    | inl i => exact ((dataLo i).hγ_rad t).le
    | inr i => exact ((dataHi i).hγ_rad t).le
  have hdis : ∀ i j, i ≠ j → ∀ s t, γ i s ≠ γ j t := by
    intro i j hij s t
    rcases i with i|i <;> rcases j with j|j
    · exact hlo i j (fun h => hij (congrArg Sum.inl h)) s t
    · exact hcross i j s t
    · exact Ne.symm (hcross j i t s)
    · exact hhi i j (fun h => hij (congrArg Sum.inr h)) s t
  have hr : Continuous (fun x : T.toBoundedSpread.intermediateLevel 2 => T.r_sm x.1.1) :=
    T.r_sm_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨O,hO,hγO,hpw,hlf,hbound⟩ :=
    w2_swarm_disjoint_circle_neighborhoods hr a hfin γ hγcont hγper hrad hdis
  exact ⟨O,hO,hγO,hpw,hlf,fun i x hx => by linarith [hbound i x hx]⟩

#print axioms w2_swarm_place_transit_strip_births_5d
#print axioms w2_swarm_strip_collinear_projection
#print axioms w2_swarm_transit_birth_spread_5d
#print axioms w2_swarm_joint_belt_neighborhoods_5d
end Poincare4DModern.Outer.Close6
