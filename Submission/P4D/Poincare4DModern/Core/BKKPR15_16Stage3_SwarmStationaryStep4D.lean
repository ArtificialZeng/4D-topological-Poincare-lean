import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3_SwarmLowerSetup4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LowerPushOffIsolatedSource4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StationaryClearingInduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActiveAxisStripAgreement4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Single-step stationary Fig. 15.9 disc push-off with exact FF signed
bookkeeping (handling both `i ≠ i_bot` and the self-intersection case `i = i_bot`),
no-triple preservation, source-local axis germ protection, and finite clearing
induction via `stage3_finite_stationary_clearing`. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section Helpers

private lemma swarm_sign_eq_pm_one
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {α β : Euc 2 → M} (orient : SmoothOrientation4D M) {x y : Euc 2}
    (hEq : α x = β y) (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨
      manifoldTransverseSign4D orient α β x y = -1 := by
  have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne
  have hts := transverseSign_eq_one_or_neg_one_of_isTransverseAt
    (show 2 + 2 = 4 by norm_num) (congrArg (chartAt Euc4 (α x)) hEq) (fun _ => htr hEq)
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (α x))
    (α x) (mem_chart_source Euc4 (α x))
  unfold manifoldTransverseSign4D
  rcases hcs with h1 | h1 <;> rcases hts with h2 | h2 <;> simp [h1, h2]

private lemma swarm_balanced_of_opposite_pair {α : Type*} (a b : α) (s : α → ℤ)
    (hab : a ≠ b) (ha_pm : s a = 1 ∨ s a = -1) (hopp : s a = -s b) :
    IsAlgebraicallyBalanced ({a, b} : Set α) s := by
  rcases ha_pm with h1 | h1
  · exact IsAlgebraicallyBalanced.of_pair a b s hab h1 (by omega)
  · have h := IsAlgebraicallyBalanced.of_pair b a s hab.symm (by omega) h1
    have hset : ({b, a} : Set α) = {a, b} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at h

private lemma swarm_disc_coincidence_open
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (V : Stage2BalancedDETData P δ)
    {j₁ j₂ : ι} {y₁ y₂ : ClosedD2}
    (hne : (j₁, y₁) ≠ (j₂, y₂)) (heq : (V.F₁ j₁).core y₁ = (V.F₁ j₂).core y₂) :
    y₁.1 ∈ OpenD2 ∧ y₂.1 ∈ OpenD2 := by
  by_cases hj : j₁ = j₂
  · subst j₂
    have hyne : y₁ ≠ y₂ := fun h => hne (by rw [h])
    obtain ⟨h1, h2⟩ := V.F₁_dp_open j₁ y₁ y₂ hyne heq
    exact ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩
  · have hOpen (a b : ι) (hab : a ≠ b) (u v : ClosedD2)
        (huv : (V.F₁ a).core u = (V.F₁ b).core v) : u.1 ∈ OpenD2 := by
      by_contra hn
      have hnorm : ‖u.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => hn (mem_ball_zero_iff.mpr h))
      let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hnorm⟩
      have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
      have hb : (V.F₁ a).core u ∈ Set.range (P.boundary a).map := by
        rw [← hz, (V.F₁ a).core_agrees_boundary z]; exact ⟨_, rfl⟩
      exact Set.disjoint_left.mp (V.F₁_disj_bdy_ne b a hab.symm)
        ((V.F₁ b).range_core_subset ⟨v, rfl⟩) (huv ▸ hb)
    exact ⟨hOpen j₁ j₂ hj y₁ y₂ heq, hOpen j₂ j₁ (Ne.symm hj) y₂ y₁ heq.symm⟩

private def swarmReplaceDiscFamily
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    [DecidableEq ι]
    (F : FFamily (P := P)) (i : ι) (D_new : CInfFramedDisc (P.boundary i)) :
    FFamily (P := P) :=
  fun j => if h : j = i then h ▸ D_new else F j

private lemma swarmReplaceDiscFamily_self
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    [DecidableEq ι]
    (F : FFamily (P := P)) (i : ι) (D_new : CInfFramedDisc (P.boundary i)) :
    swarmReplaceDiscFamily F i D_new i = D_new := by
  simp [swarmReplaceDiscFamily]

private lemma swarmReplaceDiscFamily_ne
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    [DecidableEq ι]
    (F : FFamily (P := P)) (i : ι) (D_new : CInfFramedDisc (P.boundary i))
    {j : ι} (hj : j ≠ i) :
    swarmReplaceDiscFamily F i D_new j = F j := by
  simp [swarmReplaceDiscFamily, hj]

end Helpers

section OneStep
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {V : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs V) (k : D.κ) (b : Bool)
  {ρ : ℝ} {Φ : Euc4 → M}
  (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ j, Set.range (P.boundary j).map) ρ Φ)

set_option maxHeartbeats 2400000 in
/-- One actual stationary Fig. 15.9 disc push-off removing a single strict
interior `W`-`F` intersection `(p, (i, x))`, constructing the new balanced
`Stage2BalancedDETData P δ` with exact signed FF/FG/GG bookkeeping, compact
support inside `W.compactCarrier` avoiding `B_ext`, closed source support
missing all `D.α l t` on disc `i`, new `discIntraPoints` missing all `D.α l t`,
and preserved `W` sheet genericity. -/
theorem swarm_stationary_F_one_step
    (hρ : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    {d : ℝ} (hd : 0 < d)
    (hF : ∀ q : Euc 2, |q 0| ≤ 1+d/8 → |q 1| ≤ d/8 → Φ (parabSheetF q) = D.clearDiscCore k b q)
    (hG : ∀ q : Euc 2, |q 1| ≤ 1+d/8 → |q 0| ≤ d/8 → Φ (parabSheetG q) = D.sphereStripCore k q)
    (htrD : ∀ q ∈ parabLensInt2D, ∀ j (y : ClosedD2),
      IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (V.F₁ j)) q y.1)
    (htrG : ∀ q ∈ parabLensInt2D, ∀ j (u : SphereS2),
      IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (V.G₁ j) u) q (sphereLocalCoord4D u))
    (hnoDp : ∀ q ∈ parabLensInt2D, ∀ a₁ a₂ : SheetDom ι, a₁ ≠ a₂ →
      sheetCore V.F₁ V.G₁ a₁ = sheetCore V.F₁ V.G₁ a₂ → W.wCore q ≠ sheetCore V.F₁ V.G₁ a₁)
    (hSelf : ∀ q ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore q = sheetCore V.F₁ V.G₁ a →
      ∀ q' ∈ parabLens2D, q ≠ q' → W.wCore q ≠ W.wCore q')
    (harc : ∀ q ∈ parabLensInt2D, ∀ l (t : unitInterval),
      W.wCore q ≠ D.discArc l t ∧ W.wCore q ≠ D.sphereArc l t)
    (hfinite : {qa : Euc 2 × SheetDom ι | qa.1 ∈ parabLensInt2D ∧
      W.wCore qa.1 = sheetCore V.F₁ V.G₁ qa.2}.Finite)
    (E : ι → Set M)
    (hEsmall : ∀ j, HasControlDiameter r δ (E j))
    (hElf : LocallyFinite E)
    (hEold : ∀ j, Stage3InitialCarrier V j ⊆ E j)
    {B_ext : Set M} (hBext : IsClosed B_ext)
    {Z_B : Set (Euc 2)} (hZB : Z_B.Finite)
    (hBhit : ∀ q ∈ parabLens2D, q 1 < 1-q 0^2 → W.wCore q ∈ B_ext → q ∈ Z_B)
    {p : Euc 2} (hp : p ∈ parabLensInt2D) (hpZB : p ∉ Z_B)
    (i : ι) (x : ClosedD2) (hHit : W.wCore p = (V.F₁ i).core x)
    (hWcarrier_Ei : W.compactCarrier ⊆ E i) :
    ∃ (V' : Stage2BalancedDETData P δ) (U : Set M) (CF : Set (Euc 2))
      (BF_i BF_bot : Set ClosedD2),
      IsCompact U ∧ U ⊆ W.compactCarrier ∧ Disjoint U B_ext ∧
      (stage3StrictDiscHits V' W.wCore ⊆ stage3StrictDiscHits V W.wCore \ {(p, (i, x))}) ∧
      (∀ j, CoreEditSupported (V.F₁ j).core (V'.F₁ j).core U) ∧
      (∀ j, j ≠ i → V'.F₁ j = V.F₁ j) ∧
      (∀ j, V'.G₁ j = V.G₁ j) ∧
      (∀ j, (V'.diag_dual_pt j).1 = (V.diag_dual_pt j).1) ∧
      (∀ j₁ j₂, V'.excessMixed j₁ j₂ = V.excessMixed j₁ j₂) ∧
      (∀ j₁ j₂, ∀ y ∈ V.excessMixed j₁ j₂,
        fgLocalSign V'.F₁ V'.G₁ j₁ j₂ y = fgLocalSign V.F₁ V.G₁ j₁ j₂ y) ∧
      (∀ j, Stage3InitialCarrier V' j ⊆ E j) ∧
      IsClosed CF ∧
      (∀ y : ClosedD2, y.1 ∉ CF → (V'.F₁ i).core y = (V.F₁ i).core y) ∧
      (∀ l : D.κ, (D.pair l).disc = i → ∀ t : unitInterval, (D.α l t : Euc 2) ∉ CF) ∧
      (∀ j, V'.discIntraPoints j ⊆
        V.discIntraPoints j ∪ {y | j = i ∧ y ∈ BF_i} ∪
          {y | j = (D.pair k).disc ∧ y ∈ BF_bot}) ∧
      (∀ l : D.κ, (D.pair l).disc = i → ∀ t : unitInterval, D.α l t ∉ BF_i) ∧
      (∀ l : D.κ, (D.pair l).disc = (D.pair k).disc → ∀ t : unitInterval, D.α l t ∉ BF_bot) ∧
      (∀ q ∈ parabLensInt2D, ∀ j (y : ClosedD2),
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (V'.F₁ j)) q y.1) ∧
      (∀ q ∈ parabLensInt2D, ∀ a₁ a₂ : SheetDom ι, a₁ ≠ a₂ →
        sheetCore V'.F₁ V'.G₁ a₁ = sheetCore V'.F₁ V'.G₁ a₂ →
        W.wCore q ≠ sheetCore V'.F₁ V'.G₁ a₁) ∧
      (∀ q ∈ parabLensInt2D, ∀ a : SheetDom ι, W.wCore q = sheetCore V'.F₁ V'.G₁ a →
        ∀ q' ∈ parabLens2D, q ≠ q' → W.wCore q ≠ W.wCore q') ∧
      {qa : Euc 2 × SheetDom ι | qa.1 ∈ parabLensInt2D ∧
        W.wCore qa.1 = sheetCore V'.F₁ V'.G₁ qa.2}.Finite ∧
      (∀ q ∈ parabLensInt2D, ∀ l : D.κ, ∀ t : unitInterval,
        W.wCore q ≠ (V'.F₁ (D.pair l).disc).core (D.α l t) ∧
        W.wCore q ≠ (V'.G₁ (D.pair l).sphere).core (D.β l t)) := by
  classical
  -- Step 1: Build the combined closed obstacle `B_all = B_ext ∪ stage3DiscDoubleImage V`.
  have hBdyGuide : W.wCore '' (parabLens2D \ parabLensInt2D) ⊆ D.image k :=
    swarm_wCore_boundary_in_guide D k b W hd hF hG
  have hW_no_FF : Disjoint (W.wCore '' parabLens2D) (stage3DiscDoubleImage V) :=
    D.whole_core_avoids_discDoubleImage k W.wCore hBdyGuide hnoDp
  let B_all : Set M := B_ext ∪ stage3DiscDoubleImage V
  have hBall_cl : IsClosed B_all := hBext.union (stage3DiscDoubleImage_closed V)
  have hBall_hit : ∀ q ∈ parabLens2D, q 1 < 1-q 0^2 → W.wCore q ∈ B_all → q ∈ Z_B := by
    intro q hq hbelow hmem
    rcases hmem with h1 | h2
    · exact hBhit q hq hbelow h1
    · exact (Set.disjoint_left.mp hW_no_FF ⟨q, hq, rfl⟩ h2).elim
  -- Step 2: Obtain the isolated lower setup (`SwarmStationaryLowerSetup`).
  obtain ⟨S_lo⟩ := exists_swarm_stationary_lower_setup D k b W hρ hΦsm hΦinj hd hF hG
    htrD htrG hnoDp harc hfinite i x hp hHit hBall_cl hZB hpZB hBall_hit
  let Wn := S_lo.narrowed
  have hWncore : Wn.wCore = W.wCore := S_lo.core_eq
  have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (V.F₁ i)) :=
    (V.F₁ i).contMDiff_extMap.comp
      (euc2ProdToEuc4_contDiff_local.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hEq_n : Wn.wCore p = discCoreMap4D (V.F₁ i) x.1 := by
    rw [hWncore, hHit, discCoreMap4D_eq_core]
  have htr_n : IsManifoldTransverseAt 4 Wn.wCore (discCoreMap4D (V.F₁ i)) p x.1 := by
    rw [hWncore]; exact htrD p hp i x
  have hp_nodp_n : ∀ q ∈ parabLens2D, q ≠ p → Wn.wCore q ≠ Wn.wCore p := by
    intro q hq hne he
    rw [hWncore] at he
    exact hSelf p hp (Sum.inl (i, x)) hHit q hq hne.symm he.symm
  -- Step 3: Run the compiled low-level Fig. 15.9 diffeomorphism with `K_avoid = S_lo.avoid`
  -- (avoiding any `IsClosed K` assumption!).
  obtain ⟨r_u, Ψ_q, K_supp, u_pos, u_neg, q_pos, q_neg, hru_pos, hru_le, hΨ_sm, hΨ_symm_sm,
    hKsupp_cpt, _, hKsupp_disj_avoid, hKsupp_W, hΨ_out, hKsupp_half, hdisj_W,
    hup_in, hun_in, hup_ne, hqp0, hqn0, hqp1, hqn1, hqp_ne, hqp_eq, hqn_eq, hqp_K, hqn_K,
    hsgn_ne, hsgn_opp, huniq_F⟩ :=
    exists_fig15_9_lower_diffeo_isolated_source_4d Wn hρ hρ1 hΦinj P.orient hp hp_nodp_n
      hDcore_sm hEq_n htr_n S_lo.Z_finite S_lo.p_not_Z S_lo.avoid_closed S_lo.avoid_below
      (fun q hq y h0 h1 he => (S_lo.F_clear q hq y h0 h1 he).elim)
      isOpen_univ (fun _ _ _ _ => Set.mem_univ _) S_lo.r_u0_pos S_lo.sourceClean
  -- Step 4: Replace the disc `V.F₁ i` inside `closedBall x.1 r_u` using `replaceDiscByGlobalDiffeoOnBall`.
  have hKsupp_sub_W : K_supp ⊆ W.compactCarrier := hKsupp_W.trans S_lo.carrier_sub
  have hKsupp_disj_Bext : Disjoint K_supp B_ext :=
    hKsupp_disj_avoid.mono_right (Set.subset_union_left.trans S_lo.avoid_B)
  have hKsupp_disj_FF : Disjoint K_supp (stage3DiscDoubleImage V) :=
    hKsupp_disj_avoid.mono_right (Set.subset_union_right.trans S_lo.avoid_B)
  have hKsupp_disj_G : Disjoint K_supp (⋃ j, Set.range (V.G₁ j).core) :=
    hKsupp_disj_avoid.mono_right S_lo.avoid_G
  have hKsupp_disj_K : Disjoint K_supp K :=
    hKsupp_disj_avoid.mono_right (Set.subset_union_left.trans S_lo.avoid_obstacle)
  have hKsupp_disj_bdy : Disjoint K_supp (⋃ j, Set.range (P.boundary j).map) :=
    hKsupp_disj_avoid.mono_right (Set.subset_union_right.trans S_lo.avoid_obstacle)
  have hBall_sub : Metric.closedBall x.1 (2 * r_u) ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans S_lo.sourceBall
  have hAnn_avoid : ∀ u : Euc 2, r_u / 2 ≤ ‖u - x.1‖ → ‖u - x.1‖ ≤ r_u →
      (V.F₁ i).extMap (euc2ProdToEuc4 (u, 0)) ∉ K_supp := by
    intro u h1 h2 hmem
    have hlt := Metric.mem_ball.mp (hKsupp_half u
      (Metric.closedBall_subset_closedBall hru_le (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])))
      hmem)
    rw [dist_eq_norm] at hlt; linarith
  obtain ⟨D_new, hDn_core, _, hDn_rng, hDn_int, hDn_bij⟩ :=
    replaceDiscByGlobalDiffeoOnBall (V.F₁ i) (V.F₁_bij i) hru_pos hBall_sub Ψ_q hΨ_sm hΨ_symm_sm
      hKsupp_cpt.isClosed (fun y hy => (hΨ_out y hy).1) hKsupp_disj_K hAnn_avoid
  -- Core agreement properties of `D_new`.
  have hDn_out_half : ∀ u : ClosedD2, u.1 ∉ Metric.ball x.1 (r_u / 2) →
      D_new.core u = (V.F₁ i).core u := by
    intro u hu_out
    rw [hDn_core u]
    split_ifs with hlt
    · have hge : r_u / 2 ≤ ‖u.1 - x.1‖ := by
        by_contra hnot; push Not at hnot
        exact hu_out (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      rw [← discCoreMap4D_eq_core (V.F₁ i) u]
      exact (hΨ_out _ (hAnn_avoid u.1 hge hlt.le)).1
    · rfl
  have hDn_in_ru : ∀ u ∈ Metric.closedBall x.1 r_u,
      discCoreMap4D D_new u = Ψ_q (discCoreMap4D (V.F₁ i) u) := by
    intro u hu
    have hnorm : ‖u - x.1‖ ≤ r_u := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
    have hu_cl : u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hBall_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)))
    have h1 := hDn_core ⟨u, hu_cl⟩
    rw [← discCoreMap4D_eq_core D_new ⟨u, hu_cl⟩, ← discCoreMap4D_eq_core (V.F₁ i) ⟨u, hu_cl⟩] at h1
    rcases lt_or_eq_of_le hnorm with hlt | heq
    · simpa [hlt] using h1
    · have hu_not : discCoreMap4D (V.F₁ i) u ∉ K_supp := hAnn_avoid u (by linarith) hnorm
      have h1' : discCoreMap4D D_new u = discCoreMap4D (V.F₁ i) u := by simpa [heq] using h1
      rw [h1', (hΨ_out _ hu_not).1]
  have hDn_ev_half : ∀ u ∈ Metric.ball x.1 (r_u / 2),
      discCoreMap4D D_new =ᶠ[𝓝 u] Ψ_q ∘ discCoreMap4D (V.F₁ i) := by
    intro u hu
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.ball_subset_ball (show r_u / 2 ≤ r_u by linarith) hu)] with w hw
    exact hDn_in_ru w (Metric.ball_subset_closedBall hw)
  have hDn_supp : CoreEditSupported (V.F₁ i).core D_new.core K_supp := by
    intro u
    rw [hDn_core u]
    split_ifs with hlt
    · by_cases hK : (V.F₁ i).core u ∈ K_supp
      · right
        refine ⟨hK, ?_⟩
        by_contra hnot
        have h := (hΨ_out (Ψ_q ((V.F₁ i).core u)) hnot).2
        rw [Ψ_q.symm_apply_apply] at h
        exact hnot (h ▸ hK)
      · exact Or.inl ((hΨ_out _ hK).1)
    · exact Or.inl rfl
  have hDn_disj_W : ∀ u ∈ Metric.closedBall x.1 r_u, ∀ q ∈ parabLens2D,
      discCoreMap4D D_new u ≠ W.wCore q := by
    intro u hu q hq
    rw [hDn_in_ru u hu, ← hWncore]
    exact hdisj_W u hu q hq
  -- Step 5: Assemble the updated disc family `F_next`.
  let F_next : FFamily (P := P) := swarmReplaceDiscFamily V.F₁ i D_new
  have hFn_self : F_next i = D_new := swarmReplaceDiscFamily_self V.F₁ i D_new
  have hFn_ne : ∀ j, j ≠ i → F_next j = V.F₁ j := fun j hj => swarmReplaceDiscFamily_ne V.F₁ i D_new hj
  have hFn_supp : ∀ j, CoreEditSupported (V.F₁ j).core (F_next j).core K_supp := by
    intro j
    by_cases hj : j = i
    · subst j; rw [hFn_self]; exact hDn_supp
    · rw [hFn_ne j hj]; intro y; exact Or.inl rfl
  -- Step 6: Classify EVERY disc source `(j, y)` landing in `K_supp` under `F_next`,
  -- and define the two new crossing parameter pairs.
  let i_bot : ι := (D.pair k).disc
  let T_strip : Euc 2 → Euc 2 := fun q => D.discStripBase k (flipEuc2 b q)
  have hT_inj : Function.Injective T_strip := (swarm_orientedDiscStripBase_regular_inj D k b).2.2
  have hup_open : u_pos ∈ OpenD2 :=
    hBall_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in))
  have hun_open : u_neg ∈ OpenD2 :=
    hBall_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in))
  let u_pos_d : ClosedD2 := ⟨u_pos, Metric.ball_subset_closedBall hup_open⟩
  let u_neg_d : ClosedD2 := ⟨u_neg, Metric.ball_subset_closedBall hun_open⟩
  have hq_open_in_D2 (q : Euc 2) (h0 : |q 0| < 1 + Wn.r_top / 8) (h1 : |q 1| < Wn.r_top / 8) :
      T_strip q ∈ OpenD2 := by
    let v := flipEuc2 b q
    have hr : Wn.r_top ≤ D.discMargin k := S_lo.radius_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hv0 : |v 0| ≤ 1 + Wn.r_top / 8 := by change |flipEuc2 b q 0| ≤ _; rw [flipEuc2_apply0]; exact h0.le
    have hv1 : |v 1| ≤ Wn.r_top / 8 := by change |flipEuc2 b q 1| ≤ _; rw [flipEuc2_abs1]; exact h1.le
    have hu0 : |stage3ArcAffine (D.discY k) false v 0| ≤ 1 / 4 + D.discMargin k := by
      change |v 0 / 4| ≤ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [Wn.hrtop_pos]
    have hu1 : |stage3ArcAffine (D.discY k) false v 1 - D.discY k| ≤ D.discMargin k := by
      change |D.discY k + v 1 - D.discY k| ≤ _
      rw [add_sub_cancel_left]
      linarith [Wn.hrtop_pos]
    exact (D.discRect k _ hu0 hu1).1
  have hqp0' : |q_pos 0| < 1 + Wn.r_top / 8 := by linarith [Wn.hrtop_pos]
  have hqn0' : |q_neg 0| < 1 + Wn.r_top / 8 := by linarith [Wn.hrtop_pos]
  have hqp1' : |q_pos 1| < Wn.r_top / 8 := by linarith [Wn.hrtop_pos]
  have hqn1' : |q_neg 1| < Wn.r_top / 8 := by linarith [Wn.hrtop_pos]
  let y_pos_d : ClosedD2 := ⟨T_strip q_pos, Metric.ball_subset_closedBall (hq_open_in_D2 q_pos hqp0' hqp1')⟩
  let y_neg_d : ClosedD2 := ⟨T_strip q_neg, Metric.ball_subset_closedBall (hq_open_in_D2 q_neg hqn0' hqn1')⟩
  have hGuide_core_eq (q : Euc 2) (h0 : |q 0| ≤ 1 + Wn.r_top / 8) (h1 : |q 1| ≤ Wn.r_top / 8) :
      Φ (parabSheetF q) = discCoreMap4D (V.F₁ i_bot) (T_strip q) := by
    rw [S_lo.F_model q h0 h1]
    unfold Stage3MixedWhitneyArcs.orientedDiscStripMap Stage3MixedWhitneyArcs.discStripMap
      stage3StripBaseLift discCoreMap4D
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rfl
  have hGuide_off_ru0 (q : Euc 2) (h0 : |q 0| ≤ 1 + Wn.r_top / 8) (h1 : |q 1| ≤ Wn.r_top / 8)
      (hj : i_bot = i) : T_strip q ∉ Metric.closedBall x.1 S_lo.r_u0 := by
    intro hmem
    have hcontra := S_lo.mover_off_guide (T_strip q) hmem q h0 h1
    rw [hGuide_core_eq q h0 h1, hj] at hcontra
    exact hcontra rfl
  have hGuide_Fnext_eq (q : Euc 2) (h0 : |q 0| < 1 + Wn.r_top / 8) (h1 : |q 1| < Wn.r_top / 8) :
      (F_next i_bot).core ⟨T_strip q, Metric.ball_subset_closedBall (hq_open_in_D2 q h0 h1)⟩ =
        Φ (parabSheetF q) := by
    have hOld : (V.F₁ i_bot).core ⟨T_strip q, Metric.ball_subset_closedBall (hq_open_in_D2 q h0 h1)⟩ =
        Φ (parabSheetF q) := by
      rw [← discCoreMap4D_eq_core, hGuide_core_eq q h0.le h1.le]
    by_cases hj : i_bot = i
    · have hout : T_strip q ∉ Metric.ball x.1 (r_u / 2) := fun hm =>
        hGuide_off_ru0 q h0.le h1.le hj
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hm))
      have hcore := hDn_out_half ⟨T_strip q, Metric.ball_subset_closedBall (hq_open_in_D2 q h0 h1)⟩ hout
      subst hj
      rw [hFn_self, hcore, hOld]
    · rw [hFn_ne i_bot hj, hOld]
  -- Exact classification of any `(j, y)` with `(F_next j).core y ∈ K_supp`.
  have hClassify (j : ι) (y : ClosedD2) (hIn : (F_next j).core y ∈ K_supp) :
      (j = i ∧ y.1 ∈ Metric.ball x.1 (r_u / 2) ∧ (F_next j).core y = Ψ_q ((V.F₁ i).core y)) ∨
      (j = i_bot ∧ ∃ q : Euc 2, |q 0| < 1 + Wn.r_top / 8 ∧ |q 1| < Wn.r_top / 8 ∧
        T_strip q = y.1 ∧ (F_next j).core y = Φ (parabSheetF q) ∧
        (F_next j).core y = (V.F₁ j).core y) := by
    have hOldIn : (V.F₁ j).core y ∈ K_supp := by
      rcases hFn_supp j y with heq | hboth
      · rwa [← heq]
      · exact hboth.1
    have hOldNotAvoid : (V.F₁ j).core y ∉ S_lo.avoid :=
      fun h => Set.disjoint_left.mp hKsupp_disj_avoid hOldIn h
    rcases S_lo.source_cover j y hOldNotAvoid with ⟨rfl, hyball⟩ | ⟨rfl, q, hq0, hq1, hqeq, hqpar⟩
    · left
      have hyhalf : y.1 ∈ Metric.ball x.1 (r_u / 2) :=
        hKsupp_half y.1 (Metric.ball_subset_closedBall hyball) (by rw [discCoreMap4D_eq_core]; exact hOldIn)
      refine ⟨rfl, hyhalf, ?_⟩
      rw [hFn_self, ← discCoreMap4D_eq_core D_new y, ← discCoreMap4D_eq_core (V.F₁ j) y]
      exact hDn_in_ru y.1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyhalf))
    · right
      have hySub : (⟨T_strip q, Metric.ball_subset_closedBall (hq_open_in_D2 q hq0 hq1)⟩ : ClosedD2) = y :=
        Subtype.ext hqpar
      have hEq1 : (F_next i_bot).core y = Φ (parabSheetF q) := by
        rw [← hySub]; exact hGuide_Fnext_eq q hq0 hq1
      have hEq2 : Φ (parabSheetF q) = (V.F₁ i_bot).core y :=
        (S_lo.F_model q hq0.le hq1.le).trans hqeq
      exact ⟨rfl, q, hq0, hq1, hqpar, hEq1, hEq1.trans hEq2⟩
  -- Uniqueness within Case 1 and within Case 2.
  have hCase1_unique (y₁ y₂ : ClosedD2)
      (h1 : y₁.1 ∈ Metric.ball x.1 (r_u / 2)) (h2 : y₂.1 ∈ Metric.ball x.1 (r_u / 2))
      (hIn : (F_next i).core y₁ ∈ K_supp)
      (hEq : Ψ_q ((V.F₁ i).core y₁) = Ψ_q ((V.F₁ i).core y₂)) : y₁ = y₂ := by
    have hOldEq : (V.F₁ i).core y₁ = (V.F₁ i).core y₂ := Ψ_q.injective hEq
    by_contra hne
    have hOldIn : (V.F₁ i).core y₁ ∈ K_supp := by
      rcases hFn_supp i y₁ with he | hb
      · rwa [← he]
      · exact hb.1
    exact Set.disjoint_left.mp hKsupp_disj_FF hOldIn
      ((stage3DiscDoubleImage_mem_iff V _).mpr ⟨i, i, y₁, y₂, fun h => hne (Prod.mk.inj h).2, rfl, hOldEq.symm⟩)
  have hCase2_unique (y₁ y₂ : ClosedD2)
      (hIn : (V.F₁ i_bot).core y₁ ∈ K_supp)
      (hEq : (V.F₁ i_bot).core y₁ = (V.F₁ i_bot).core y₂) : y₁ = y₂ := by
    by_contra hne
    exact Set.disjoint_left.mp hKsupp_disj_FF hIn
      ((stage3DiscDoubleImage_mem_iff V _).mpr ⟨i_bot, i_bot, y₁, y₂, fun h => hne (Prod.mk.inj h).2, rfl, hEq.symm⟩)
  -- Step 7: Prove `hNoTriple` for `(F_next, V.G₁)`.
  have hSheetSupp : CoreEditSupported (sheetCore V.F₁ V.G₁) (sheetCore F_next V.G₁) K_supp := by
    rintro (⟨j, y⟩ | ⟨j, u⟩)
    · exact hFn_supp j y
    · exact Or.inl rfl
  have hNoTriple : ∀ a₁ a₂ a₃ : SheetDom ι, a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      sheetCore F_next V.G₁ a₁ = sheetCore F_next V.G₁ a₂ →
      sheetCore F_next V.G₁ a₁ ≠ sheetCore F_next V.G₁ a₃ := by
    refine no_triple_of_supported_edit hSheetSupp V.no_triple ?_
    intro a₁ a₂ a₃ h12 h13 h23 hIn hEq12 hEq13
    have hNotG : ∀ a : SheetDom ι, sheetCore F_next V.G₁ a ∈ K_supp → ∃ j y, a = Sum.inl (j, y) := by
      rintro (⟨j, y⟩ | ⟨j, u⟩) h
      · exact ⟨j, y, rfl⟩
      · exact (Set.disjoint_left.mp hKsupp_disj_G h (Set.mem_iUnion.mpr ⟨j, ⟨u, rfl⟩⟩)).elim
    obtain ⟨j₁, y₁, rfl⟩ := hNotG a₁ hIn
    obtain ⟨j₂, y₂, rfl⟩ := hNotG a₂ (hEq12 ▸ hIn)
    obtain ⟨j₃, y₃, rfl⟩ := hNotG a₃ (hEq13 ▸ hIn)
    change (F_next j₁).core y₁ ∈ K_supp at hIn
    change (F_next j₁).core y₁ = (F_next j₂).core y₂ at hEq12
    change (F_next j₁).core y₁ = (F_next j₃).core y₃ at hEq13
    have hIn2 : (F_next j₂).core y₂ ∈ K_supp := hEq12 ▸ hIn
    have hIn3 : (F_next j₃).core y₃ ∈ K_supp := hEq13 ▸ hIn
    rcases hClassify j₁ y₁ hIn with ⟨rfl, hy1, hV1⟩ | ⟨rfl, q1, _, _, _, _, hV1⟩ <;>
    rcases hClassify j₂ y₂ hIn2 with ⟨rfl, hy2, hV2⟩ | ⟨rfl, q2, _, _, _, _, hV2⟩ <;>
    rcases hClassify j₃ y₃ hIn3 with ⟨rfl, hy3, hV3⟩ | ⟨rfl, q3, _, _, _, _, hV3⟩
    · exact h12 (congrArg Sum.inl (Prod.ext rfl (hCase1_unique y₁ y₂ hy1 hy2 hIn (hV1.symm.trans (hEq12.trans hV2)))))
    · exact h12 (congrArg Sum.inl (Prod.ext rfl (hCase1_unique y₁ y₂ hy1 hy2 hIn (hV1.symm.trans (hEq12.trans hV2)))))
    · exact h13 (congrArg Sum.inl (Prod.ext rfl (hCase1_unique y₁ y₃ hy1 hy3 hIn (hV1.symm.trans (hEq13.trans hV3)))))
    · exact h23 (congrArg Sum.inl (Prod.ext rfl (hCase2_unique y₂ y₃ (hV2 ▸ hIn2)
        (hV2.symm.trans (hEq12.symm.trans (hEq13.trans hV3))))))
    · exact h23 (congrArg Sum.inl (Prod.ext rfl (hCase1_unique y₂ y₃ hy2 hy3 hIn2
        (hV2.symm.trans (hEq12.symm.trans (hEq13.trans hV3))))))
    · exact h13 (congrArg Sum.inl (Prod.ext rfl (hCase2_unique y₁ y₃ (hV1 ▸ hIn) (hV1.symm.trans (hEq13.trans hV3)))))
    · exact h12 (congrArg Sum.inl (Prod.ext rfl (hCase2_unique y₁ y₂ (hV1 ▸ hIn) (hV1.symm.trans (hEq12.trans hV2)))))
    · exact h12 (congrArg Sum.inl (Prod.ext rfl (hCase2_unique y₁ y₂ (hV1 ▸ hIn) (hV1.symm.trans (hEq12.trans hV2)))))
  -- Step 8: Compute exact FF signs at `(u_pos_d, y_pos_d)` and `(u_neg_d, y_neg_d)`
  -- and prove `SignedLocalReplacement` for `ffLocalSet` for every `(j₁, j₂)`.
  have hSign_Dn : ∀ u ∈ Metric.ball x.1 (r_u / 2), ∀ q : Euc 2,
      manifoldTransverseSign4D P.orient (discCoreMap4D (F_next i)) (Φ ∘ parabSheetF) u q =
        manifoldTransverseSign4D P.orient (Ψ_q ∘ discCoreMap4D (V.F₁ i)) (Φ ∘ parabSheetF) u q := by
    intro u hu q
    rw [hFn_self]
    exact p1a_transverseSign_congr_nhds P.orient (hDn_ev_half u hu) EventuallyEq.rfl
  have hGuide_ev (q : Euc 2) (h0 : |q 0| < 1 + Wn.r_top / 8) (h1 : |q 1| < Wn.r_top / 8) :
      (Φ ∘ parabSheetF) =ᶠ[𝓝 q] (fun t => discCoreMap4D (F_next i_bot) (T_strip t)) := by
    let O : Set (Euc 2) := {t | |t 0| < 1 + Wn.r_top / 8 ∧ |t 1| < Wn.r_top / 8}
    have hO : IsOpen O :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    filter_upwards [hO.mem_nhds ⟨h0, h1⟩] with t ht
    change Φ (parabSheetF t) = discCoreMap4D (F_next i_bot) (T_strip t)
    rw [discCoreMap4D_eq_core (F_next i_bot) ⟨T_strip t, Metric.ball_subset_closedBall (hq_open_in_D2 t ht.1 ht.2)⟩]
    exact (hGuide_Fnext_eq t ht.1 ht.2).symm
  obtain ⟨ε_s, hεs, hStripSign⟩ := swarm_discStrip_constant_sign D k b (F_next i_bot)
  have hPos_eq_F : (F_next i).core u_pos_d = (F_next i_bot).core y_pos_d := by
    rw [hFn_self, ← discCoreMap4D_eq_core D_new u_pos_d,
      hDn_in_ru u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in)),
      hqp_eq, (hGuide_Fnext_eq q_pos hqp0' hqp1').symm]
  have hNeg_eq_F : (F_next i).core u_neg_d = (F_next i_bot).core y_neg_d := by
    rw [hFn_self, ← discCoreMap4D_eq_core D_new u_neg_d,
      hDn_in_ru u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in)),
      hqn_eq, (hGuide_Fnext_eq q_neg hqn0' hqn1').symm]
  have hPos_inK : (F_next i).core u_pos_d ∈ K_supp := by
    rw [hFn_self, ← discCoreMap4D_eq_core D_new u_pos_d,
      hDn_in_ru u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in))]
    exact hqp_K
  have hNeg_inK : (F_next i).core u_neg_d ∈ K_supp := by
    rw [hFn_self, ← discCoreMap4D_eq_core D_new u_neg_d,
      hDn_in_ru u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in))]
    exact hqn_K
  have hPos_hit_Φ : discCoreMap4D (F_next i) u_pos = (Φ ∘ parabSheetF) q_pos := by
    rw [hFn_self, hDn_in_ru u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in))]
    exact hqp_eq
  have hNeg_hit_Φ : discCoreMap4D (F_next i) u_neg = (Φ ∘ parabSheetF) q_neg := by
    rw [hFn_self, hDn_in_ru u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in))]
    exact hqn_eq
  have hSign_pos_eq :
      manifoldTransverseSign4D P.orient (Ψ_q ∘ discCoreMap4D (V.F₁ i)) (Φ ∘ parabSheetF) u_pos q_pos =
        ε_s * ffLocalSign F_next i i_bot (u_pos_d, y_pos_d) := by
    rw [← hSign_Dn u_pos hup_in q_pos]
    exact hStripSign (discCoreMap4D (F_next i)) (Φ ∘ parabSheetF) u_pos q_pos
      (hGuide_ev q_pos hqp0' hqp1') hPos_hit_Φ
  have hSign_neg_eq :
      manifoldTransverseSign4D P.orient (Ψ_q ∘ discCoreMap4D (V.F₁ i)) (Φ ∘ parabSheetF) u_neg q_neg =
        ε_s * ffLocalSign F_next i i_bot (u_neg_d, y_neg_d) := by
    rw [← hSign_Dn u_neg hun_in q_neg]
    exact hStripSign (discCoreMap4D (F_next i)) (Φ ∘ parabSheetF) u_neg q_neg
      (hGuide_ev q_neg hqn0' hqn1') hNeg_hit_Φ
  have hff_pos_ne : ffLocalSign F_next i i_bot (u_pos_d, y_pos_d) ≠ 0 := by
    intro hz
    rw [hSign_pos_eq, hz, mul_zero] at hsgn_ne
    exact hsgn_ne rfl
  have hff_pos_pm : ffLocalSign F_next i i_bot (u_pos_d, y_pos_d) = 1 ∨
      ffLocalSign F_next i i_bot (u_pos_d, y_pos_d) = -1 := by
    have hHit_cc : discCoreMap4D (F_next i) u_pos_d.1 = discCoreMap4D (F_next i_bot) y_pos_d.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hPos_eq_F
    exact swarm_sign_eq_pm_one P.orient hHit_cc hff_pos_ne
  have hff_opp : ffLocalSign F_next i i_bot (u_pos_d, y_pos_d) =
      -ffLocalSign F_next i i_bot (u_neg_d, y_neg_d) := by
    rw [hSign_pos_eq, hSign_neg_eq] at hsgn_opp
    rcases hεs with rfl | rfl <;> omega
  have hff_swap_pos : ffLocalSign F_next i_bot i (y_pos_d, u_pos_d) =
      ffLocalSign F_next i i_bot (u_pos_d, y_pos_d) := by
    have hHit_cc : discCoreMap4D (F_next i) u_pos_d.1 = discCoreMap4D (F_next i_bot) y_pos_d.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hPos_eq_F
    exact manifoldTransverseSign4D_swap P.orient hHit_cc
  have hff_swap_neg : ffLocalSign F_next i_bot i (y_neg_d, u_neg_d) =
      ffLocalSign F_next i i_bot (u_neg_d, y_neg_d) := by
    have hHit_cc : discCoreMap4D (F_next i) u_neg_d.1 = discCoreMap4D (F_next i_bot) y_neg_d.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hNeg_eq_F
    exact manifoldTransverseSign4D_swap P.orient hHit_cc
  have hPair_fwd_ne : (u_pos_d, y_pos_d) ≠ (u_neg_d, y_neg_d) := fun h =>
    hup_ne (congrArg Subtype.val (congrArg Prod.fst h))
  have hPair_rev_ne : (y_pos_d, u_pos_d) ≠ (y_neg_d, u_neg_d) := fun h =>
    hup_ne (congrArg Subtype.val (congrArg Prod.snd h))
  have hBal_fwd : IsAlgebraicallyBalanced ({(u_pos_d, y_pos_d), (u_neg_d, y_neg_d)} : Set (ClosedD2 × ClosedD2))
      (ffLocalSign F_next i i_bot) :=
    swarm_balanced_of_opposite_pair _ _ _ hPair_fwd_ne hff_pos_pm hff_opp
  have hBal_rev : IsAlgebraicallyBalanced ({(y_pos_d, u_pos_d), (y_neg_d, u_neg_d)} : Set (ClosedD2 × ClosedD2))
      (ffLocalSign F_next i_bot i) :=
    swarm_balanced_of_opposite_pair _ _ _ hPair_rev_ne
      (by rwa [hff_swap_pos]) (by rw [hff_swap_pos, hff_swap_neg]; exact hff_opp)
  -- Classify every new FF crossing inside `K_supp`.
  have hNewFF_class (j₁ j₂ : ι) (y₁ y₂ : ClosedD2) (hne : (j₁, y₁) ≠ (j₂, y₂))
      (hEq : (F_next j₁).core y₁ = (F_next j₂).core y₂) (hIn : (F_next j₁).core y₁ ∈ K_supp) :
      (j₁ = i ∧ j₂ = i_bot ∧ ((y₁ = u_pos_d ∧ y₂ = y_pos_d) ∨ (y₁ = u_neg_d ∧ y₂ = y_neg_d))) ∨
      (j₁ = i_bot ∧ j₂ = i ∧ ((y₁ = y_pos_d ∧ y₂ = u_pos_d) ∨ (y₁ = y_neg_d ∧ y₂ = u_neg_d))) := by
    rcases hClassify j₁ y₁ hIn with ⟨rfl, hy1, hV1⟩ | ⟨rfl, q1, hq1_0, hq1_1, hq1_p, hq1_Φ, hV1⟩
    · rcases hClassify j₂ y₂ (hEq ▸ hIn) with ⟨rfl, hy2, hV2⟩ | ⟨rfl, q2, hq2_0, hq2_1, hq2_p, hq2_Φ, _⟩
      · exact (hne (Prod.ext rfl (hCase1_unique y₁ y₂ hy1 hy2 hIn (hV1.symm.trans (hEq.trans hV2))))).elim
      · left
        have hIn_ru : y₁.1 ∈ Metric.closedBall x.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy1)
        have hΨeq : Ψ_q (discCoreMap4D (V.F₁ j₁) y₁.1) = Φ (parabSheetF q2) := by
          rw [discCoreMap4D_eq_core, ← hV1, hEq, hq2_Φ]
        have hΨin : Ψ_q (discCoreMap4D (V.F₁ j₁) y₁.1) ∈ K_supp := by
          rw [discCoreMap4D_eq_core, ← hV1]; exact hIn
        rcases huniq_F y₁.1 hIn_ru q2 hq2_0.le hq2_1.le hΨeq hΨin with ⟨hu, hq⟩ | ⟨hu, hq⟩
        · exact ⟨rfl, rfl, Or.inl ⟨Subtype.ext hu, Subtype.ext (by rw [← hq2_p, hq])⟩⟩
        · exact ⟨rfl, rfl, Or.inr ⟨Subtype.ext hu, Subtype.ext (by rw [← hq2_p, hq])⟩⟩
    · rcases hClassify j₂ y₂ (hEq ▸ hIn) with ⟨rfl, hy2, hV2⟩ | ⟨rfl, q2, _, _, _, _, hV2⟩
      · right
        have hIn_ru : y₂.1 ∈ Metric.closedBall x.1 r_u :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy2)
        have hΨeq : Ψ_q (discCoreMap4D (V.F₁ j₂) y₂.1) = Φ (parabSheetF q1) := by
          rw [discCoreMap4D_eq_core, ← hV2, ← hEq, hq1_Φ]
        have hΨin : Ψ_q (discCoreMap4D (V.F₁ j₂) y₂.1) ∈ K_supp := by
          rw [discCoreMap4D_eq_core, ← hV2, ← hEq]; exact hIn
        rcases huniq_F y₂.1 hIn_ru q1 hq1_0.le hq1_1.le hΨeq hΨin with ⟨hu, hq⟩ | ⟨hu, hq⟩
        · exact ⟨rfl, rfl, Or.inl ⟨Subtype.ext (by rw [← hq1_p, hq]), Subtype.ext hu⟩⟩
        · exact ⟨rfl, rfl, Or.inr ⟨Subtype.ext (by rw [← hq1_p, hq]), Subtype.ext hu⟩⟩
      · exact (hne (Prod.ext rfl (hCase2_unique y₁ y₂ (hV1 ▸ hIn) (hV1.symm.trans (hEq.trans hV2))))).elim
  have hFF : ∀ j₁ j₂, SignedLocalReplacement (ffLocalSet V.F₁ j₁ j₂) (ffLocalSet F_next j₁ j₂)
      (ffLocalSign V.F₁ j₁ j₂) (ffLocalSign F_next j₁ j₂) := by
    intro j₁ j₂
    refine SignedLocalReplacement.of_supported_coincidences (hFn_supp j₁) (hFn_supp j₂)
      {q : ClosedD2 × ClosedD2 | (j₁, q.1) ≠ (j₂, q.2)}
      (ffLocalSign V.F₁ j₁ j₂) (ffLocalSign F_next j₁ j₂) ?_ ?_ ?_
    · -- Old crossings inside `K_supp` are empty (avoided via `stage3DiscDoubleImage V`).
      have hEmp : {q : ClosedD2 × ClosedD2 |
          q ∈ {q' : ClosedD2 × ClosedD2 | (j₁, q'.1) ≠ (j₂, q'.2)} ∧
          (V.F₁ j₁).core q.1 = (V.F₁ j₂).core q.2 ∧
          (V.F₁ j₁).core q.1 ∈ K_supp} = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hne, heq, hin⟩
        exact Set.disjoint_left.mp hKsupp_disj_FF hin
          ((stage3DiscDoubleImage_mem_iff V _).mpr ⟨j₁, j₂, q.1, q.2, hne, rfl, heq.symm⟩)
      rw [hEmp]
      exact IsAlgebraicallyBalanced.empty _
    · -- New crossings inside `K_supp`: exact balanced pair(s).
      let A := {q : ClosedD2 × ClosedD2 |
        (j₁, q.1) ≠ (j₂, q.2) ∧ (F_next j₁).core q.1 = (F_next j₂).core q.2 ∧
        (F_next j₁).core q.1 ∈ K_supp}
      change IsAlgebraicallyBalanced A (ffLocalSign F_next j₁ j₂)
      by_cases h1 : j₁ = i ∧ j₂ = i_bot
      · rcases h1 with ⟨hj1, hj2⟩
        subst j₁; subst j₂
        by_cases hself : i = i_bot
        · subst hself
          have hDisj : Disjoint
              ({(u_pos_d, y_pos_d), (u_neg_d, y_neg_d)} : Set (ClosedD2 × ClosedD2))
              ({(y_pos_d, u_pos_d), (y_neg_d, u_neg_d)} : Set (ClosedD2 × ClosedD2)) := by
            rw [Set.disjoint_left]
            intro q hq1 hq2
            have hy_not_pos : y_pos_d.1 ∉ Metric.closedBall x.1 S_lo.r_u0 :=
              hGuide_off_ru0 q_pos hqp0'.le hqp1'.le rfl
            have hy_not_neg : y_neg_d.1 ∉ Metric.closedBall x.1 S_lo.r_u0 :=
              hGuide_off_ru0 q_neg hqn0'.le hqn1'.le rfl
            have hu_in_pos : u_pos_d.1 ∈ Metric.closedBall x.1 S_lo.r_u0 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in)
            have hu_in_neg : u_neg_d.1 ∈ Metric.closedBall x.1 S_lo.r_u0 :=
              Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in)
            rcases hq1 with rfl | rfl <;> rcases hq2 with h | h
            · exact hy_not_pos ((congrArg Subtype.val (congrArg Prod.fst h)) ▸ hu_in_pos)
            · exact hy_not_neg ((congrArg Subtype.val (congrArg Prod.fst h)) ▸ hu_in_pos)
            · exact hy_not_pos ((congrArg Subtype.val (congrArg Prod.fst h)) ▸ hu_in_neg)
            · exact hy_not_neg ((congrArg Subtype.val (congrArg Prod.fst h)) ▸ hu_in_neg)
          have hAeq : A = ({(u_pos_d, y_pos_d), (u_neg_d, y_neg_d)} : Set (ClosedD2 × ClosedD2)) ∪
              {(y_pos_d, u_pos_d), (y_neg_d, u_neg_d)} := by
            ext q
            constructor
            · rintro ⟨hne, heq, hin⟩
              rcases hNewFF_class i_bot i_bot q.1 q.2 hne heq hin with
                ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact Or.inl (Or.inl (Prod.ext h1 h2))
              · exact Or.inl (Or.inr (Prod.ext h1 h2))
              · exact Or.inr (Or.inl (Prod.ext h1 h2))
              · exact Or.inr (Or.inr (Prod.ext h1 h2))
            · have hne_pos : u_pos_d ≠ y_pos_d := fun h => by
                have hv : u_pos = T_strip q_pos := congrArg Subtype.val h
                exact hGuide_off_ru0 q_pos hqp0'.le hqp1'.le rfl
                  (hv ▸ Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_in))
              have hne_neg : u_neg_d ≠ y_neg_d := fun h => by
                have hv : u_neg = T_strip q_neg := congrArg Subtype.val h
                exact hGuide_off_ru0 q_neg hqn0'.le hqn1'.le rfl
                  (hv ▸ Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_in))
              rintro ((rfl | rfl) | (rfl | rfl))
              · exact ⟨fun h => hne_pos (Prod.mk.inj h).2, hPos_eq_F, hPos_inK⟩
              · exact ⟨fun h => hne_neg (Prod.mk.inj h).2, hNeg_eq_F, hNeg_inK⟩
              · exact ⟨fun h => hne_pos (Prod.mk.inj h).2.symm, hPos_eq_F.symm, hPos_eq_F ▸ hPos_inK⟩
              · exact ⟨fun h => hne_neg (Prod.mk.inj h).2.symm, hNeg_eq_F.symm, hNeg_eq_F ▸ hNeg_inK⟩
          rw [hAeq]
          exact IsAlgebraicallyBalanced.union_disjoint hBal_fwd hBal_rev hDisj
        · have hAeq : A = ({(u_pos_d, y_pos_d), (u_neg_d, y_neg_d)} : Set (ClosedD2 × ClosedD2)) := by
            ext q
            constructor
            · rintro ⟨hne, heq, hin⟩
              rcases hNewFF_class i i_bot q.1 q.2 hne heq hin with
                ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hcontra, _, _⟩
              · exact Or.inl (Prod.ext h1 h2)
              · exact Or.inr (Prod.ext h1 h2)
              · exact (hself hcontra).elim
            · rintro (rfl | rfl)
              · exact ⟨fun h => hself (Prod.mk.inj h).1, hPos_eq_F, hPos_inK⟩
              · exact ⟨fun h => hself (Prod.mk.inj h).1, hNeg_eq_F, hNeg_inK⟩
          rw [hAeq]
          exact hBal_fwd
      · by_cases h2 : j₁ = i_bot ∧ j₂ = i
        · rcases h2 with ⟨hj1, hj2⟩
          subst j₁; subst j₂
          have hself : i ≠ i_bot := fun h => h1 ⟨h.symm, h⟩
          have hAeq : A = ({(y_pos_d, u_pos_d), (y_neg_d, u_neg_d)} : Set (ClosedD2 × ClosedD2)) := by
            ext q
            constructor
            · rintro ⟨hne, heq, hin⟩
              rcases hNewFF_class i_bot i q.1 q.2 hne heq hin with
                ⟨hcontra, _, _⟩ | ⟨_, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact (hself hcontra.symm).elim
              · exact Or.inl (Prod.ext h1 h2)
              · exact Or.inr (Prod.ext h1 h2)
            · rintro (rfl | rfl)
              · exact ⟨fun h => hself (Prod.mk.inj h).1.symm, hPos_eq_F.symm, hPos_eq_F ▸ hPos_inK⟩
              · exact ⟨fun h => hself (Prod.mk.inj h).1.symm, hNeg_eq_F.symm, hNeg_eq_F ▸ hNeg_inK⟩
          rw [hAeq]
          exact hBal_rev
        · have hAeq : A = ∅ := by
            ext q
            simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨hne, heq, hin⟩
            rcases hNewFF_class j₁ j₂ q.1 q.2 hne heq hin with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
            · exact h1 ⟨ha, hb⟩
            · exact h2 ⟨ha, hb⟩
          rw [hAeq]
          exact IsAlgebraicallyBalanced.empty _
    · -- Outside `K_supp`, all old FF signs agree by germ agreement.
      intro q hne heq hout
      obtain ⟨h1open, h2open⟩ := swarm_disc_coincidence_open V hne heq
      have hg1 := CInfFramedDisc.core_germ_eq_of_supported hKsupp_cpt.isClosed (hFn_supp j₁) h1open hout
      have hg2 := CInfFramedDisc.core_germ_eq_of_supported hKsupp_cpt.isClosed (hFn_supp j₂) h2open (heq ▸ hout)
      exact p1a_transverseSign_congr_nhds P.orient hg1 hg2
  -- Step 9: Mixed preservation & `V' := V.after_signed_local_edit ...`!
  have hGdisj : ∀ j, Disjoint K_supp (Set.range (V.G₁ j).core) := fun j =>
    hKsupp_disj_G.mono_right (Set.subset_iUnion (fun m => Set.range (V.G₁ m).core) j)
  obtain ⟨hDiag, hDiagSign, hFG⟩ :=
    V.mixed_signed_edits_of_disc_edit F_next hKsupp_cpt.isClosed hFn_supp hGdisj
  obtain ⟨hMixedEq, hMixedSign⟩ :=
    V.mixed_unchanged_of_disc_edit F_next hKsupp_cpt.isClosed hFn_supp hGdisj
  have hFrange : ∀ j, Set.range (F_next j).framing ⊆ Set.range (V.F₁ j).framing ∪ K_supp := by
    intro j
    by_cases hj : j = i
    · subst j; rw [hFn_self]; exact hDn_rng
    · rw [hFn_ne j hj]; exact Set.subset_union_left
  have hFint : ∀ j, (F_next j).framing '' handleInterior ⊆ (V.F₁ j).framing '' handleInterior ∪ K_supp := by
    intro j
    by_cases hj : j = i
    · subst j; rw [hFn_self]; exact hDn_int
    · rw [hFn_ne j hj]; exact Set.subset_union_left
  have hFcarrier : ∀ j, Set.range (F_next j).framing ⊆ E j := by
    intro j
    by_cases hj : j = i
    · subst j
      exact (hFrange i).trans (Set.union_subset (Set.subset_union_left.trans (hEold i))
        (hKsupp_sub_W.trans hWcarrier_Ei))
    · rw [hFn_ne j hj]
      exact Set.subset_union_left.trans (hEold j)
  have hGcarrier : ∀ j, Set.range (V.G₁ j).framing ⊆ E j :=
    fun j => Set.subset_union_right.trans (hEold j)
  have hFbij : ∀ j (q : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((F_next j).extMap (handleToEuc4 q)) ∘ (F_next j).extMap) (handleToEuc4 q)) := by
    intro j q
    by_cases hj : j = i
    · subst j; rw [hFn_self]; exact hDn_bij q
    · rw [hFn_ne j hj]; exact V.F₁_bij j q
  let V' : Stage2BalancedDETData P δ :=
    V.after_signed_local_edit F_next V.G₁ K_supp E hKsupp_disj_bdy hEsmall hElf
      hFcarrier hGcarrier hFrange hFint (fun _ => Set.subset_union_left)
      hFbij V.G₁_bij hDiag hDiagSign hFF
      (fun j₁ j₂ => SignedLocalReplacement.of_eq rfl (fun _ _ => rfl))
      hFG hNoTriple
  -- Step 10: Verify source support `CF`, new `discIntraPoints`, strict hit deletion, and `W` genericity!
  let CF : Set (Euc 2) := Metric.closedBall x.1 (r_u / 2)
  let BF_i : Set ClosedD2 := {u_pos_d, u_neg_d}
  let BF_bot : Set ClosedD2 := {y_pos_d, y_neg_d}
  have hCF_avoid : ∀ l : D.κ, (D.pair l).disc = i → ∀ t : unitInterval, (D.α l t : Euc 2) ∉ CF := by
    intro l hl t hm
    have hm' : (D.α l t : Euc 2) ∈ Metric.closedBall x.1 S_lo.r_u0 :=
      Metric.closedBall_subset_closedBall (by linarith) hm
    have hEq := (S_lo.sourceGuideClear (D.α l t : Euc 2) hm' l t).1
    rw [discCoreMap4D_eq_core] at hEq
    exact hEq (by rw [← hl]; rfl)
  have hBFi_avoid : ∀ l : D.κ, (D.pair l).disc = i → ∀ t : unitInterval, D.α l t ∉ BF_i := by
    intro l hl t hmem
    apply hCF_avoid l hl t
    rcases hmem with h | h
    · rw [h]; exact Metric.ball_subset_closedBall hup_in
    · rw [h]; exact Metric.ball_subset_closedBall hun_in
  have hBFbot_avoid : ∀ l : D.κ, (D.pair l).disc = i_bot → ∀ t : unitInterval, D.α l t ∉ BF_bot := by
    intro l hl t hmem
    have hCheck (q_c : Euc 2) (u_c : Euc 2) (huc : u_c ∈ Metric.ball x.1 (r_u / 2))
        (hq0 : |q_c 0| < 1) (hq1 : |q_c 1| < Wn.r_top / 16)
        (hΨc : Ψ_q (discCoreMap4D (V.F₁ i) u_c) = Φ (parabSheetF q_c))
        (hEq_α : (D.α l t : Euc 2) = T_strip q_c) : False := by
      by_cases hlk : l = k
      · subst hlk
        let s : ℝ := 2 * (t : ℝ) - 1
        have hs : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        have hsabs : |s| ≤ 1 := abs_le.mpr hs
        have ht_eq : Stage3MixedWhitneyArcs.stripClock s hs = t := by
          apply Subtype.ext; change (s + 1) / 2 = (t : ℝ); dsimp [s]; ring
        let q_edge : Euc 2 := WithLp.toLp 2 ![s, s ^ 2 - 1]
        have hq_edge_lens : q_edge ∈ parabLens2D := by
          refine ⟨by simpa [q_edge] using hsabs, by simp [q_edge], ?_⟩
          have hsq : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
          change s ^ 2 - 1 ≤ 1 - s ^ 2; linarith
        have hWedge : W.wCore q_edge = D.discArc l t := by
          have hc : W.wCore q_edge = Φ (parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)])) := by
            unfold FramedWhitneyDiscOnCollar4D.wCore
            have he4 : (WithLp.toLp 2 ![(0 : ℝ), q_edge 0, q_edge 1, 0] : Euc4) =
                parabSheetF (WithLp.toLp 2 ![s, (0 : ℝ)]) := by
              ext m; fin_cases m <;> simp [q_edge, parabSheetF]
            rw [he4, W.eq_parabSheetF s 0 (by linarith [hsabs, W.hrtop_pos])
              (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num))]
          rw [hc]
          have hq0' : |(WithLp.toLp 2 ![s, (0 : ℝ)] : Euc 2) 0| ≤ 1 + d / 8 := by
            change |s| ≤ _; linarith [hsabs, hd]
          have hq1' : |(WithLp.toLp 2 ![s, (0 : ℝ)] : Euc 2) 1| ≤ d / 8 := by
            change |(0 : ℝ)| ≤ _; rw [abs_zero]; linarith [hd]
          have hF' := hF (WithLp.toLp 2 ![s, (0 : ℝ)]) hq0' hq1'
          simpa [q_edge] using hF'.trans (by
            change D.orientedDiscStripMap l b (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) = D.discArc l t
            rw [D.orientedDiscStripMap_on_arc, D.discStripMap_on_arc l s hs, ht_eq])
        have hVal : Φ (parabSheetF q_c) = D.discArc l t := by
          rw [hGuide_core_eq q_c (by linarith [Wn.hrtop_pos]) (by linarith [Wn.hrtop_pos]),
            ← hEq_α, discCoreMap4D_eq_core]
          rfl
        exact hdisj_W u_c (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) huc))
          q_edge hq_edge_lens (hΨc.trans (hVal.trans (hWedge.symm.trans (congrArg (fun f => f q_edge) hWncore.symm))))
      · have hSep := D.discSep k l (Ne.symm hlk) hl.symm
        have hMapEq := D.discMap_same k l hl.symm
        have hPre : D.discMap k (Stage3MixedWhitneyArcs.stripLine (D.discY l) t) =
            D.discMap k (stage3ArcAffine (D.discY k) false (flipEuc2 b q_c)) := by
          rw [hMapEq]
          exact hEq_α.trans (by rw [← hMapEq]; rfl)
        have hEq2 := (D.discMap k).injective hPre
        have hCoord1 := congrArg (fun v : Euc 2 => v 1) hEq2
        change D.discY l = D.discY k + (flipEuc2 b q_c) 1 at hCoord1
        have hAbs : |D.discY k - D.discY l| = |q_c 1| := by
          have : D.discY k - D.discY l = -((flipEuc2 b q_c) 1) := by linarith
          rw [this, abs_neg, flipEuc2_abs1]
        have hr : Wn.r_top ≤ D.discMargin k := S_lo.radius_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith [Wn.hrtop_pos]
    rcases hmem with h | h
    · exact hCheck q_pos u_pos hup_in hqp0 hqp1 hqp_eq (congrArg Subtype.val h)
    · exact hCheck q_neg u_neg hun_in hqn0 hqn1 hqn_eq (congrArg Subtype.val h)
  -- Check `V'.discIntraPoints`.
  have hIntra : ∀ j, V'.discIntraPoints j ⊆
      V.discIntraPoints j ∪ {y | j = i ∧ y ∈ BF_i} ∪
        {y | j = i_bot ∧ y ∈ BF_bot} := by
    intro j y hy
    obtain ⟨j₂, y₂, hne, hEq⟩ := hy
    change (F_next j).core y = (F_next j₂).core y₂ at hEq
    by_cases hIn : (F_next j).core y ∈ K_supp
    · rcases hNewFF_class j j₂ y y₂ hne hEq hIn with
        ⟨rfl, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨rfl, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact Or.inl (Or.inr ⟨rfl, Or.inr rfl⟩)
      · exact Or.inr ⟨rfl, Or.inl rfl⟩
      · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · have hOld1 := (hFn_supp j).eq_of_new_outside hIn
      have hOld2 := (hFn_supp j₂).eq_of_new_outside (hEq ▸ hIn)
      exact Or.inl (Or.inl ⟨j₂, y₂, hne, hOld1.symm.trans (hEq.trans hOld2)⟩)
  -- Check that every remaining `W`-`F` hit of `V'` lies outside `closedBall x.1 r_u` on disc `i`.
  have hHit_outside_ru (q : Euc 2) (hq : q ∈ parabLens2D) (y : ClosedD2)
      (he : W.wCore q = (V'.F₁ i).core y) : y.1 ∉ Metric.closedBall x.1 r_u := by
    intro hmem
    have hcontra := hDn_disj_W y.1 hmem q hq
    rw [discCoreMap4D_eq_core, ← hFn_self] at hcontra
    exact hcontra he.symm
  have hHit_F_eq (q : Euc 2) (hq : q ∈ parabLens2D) (j : ι) (y : ClosedD2)
      (he : W.wCore q = (V'.F₁ j).core y) : (V'.F₁ j).core y = (V.F₁ j).core y := by
    by_cases hj : j = i
    · subst j
      have hout := hHit_outside_ru q hq y he
      change (F_next i).core y = (V.F₁ i).core y
      rw [hFn_self]
      exact hDn_out_half y fun hm => hout (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hm))
    · change (F_next j).core y = (V.F₁ j).core y
      rw [hFn_ne j hj]
  have hHit_sheet_eq (q : Euc 2) (hq : q ∈ parabLens2D) (a : SheetDom ι)
      (he : W.wCore q = sheetCore V'.F₁ V'.G₁ a) :
      sheetCore V'.F₁ V'.G₁ a = sheetCore V.F₁ V.G₁ a := by
    rcases a with ⟨j, y⟩ | ⟨j, u⟩
    · exact hHit_F_eq q hq j y he
    · rfl
  refine ⟨V', K_supp, CF, BF_i, BF_bot,
    hKsupp_cpt, hKsupp_sub_W, hKsupp_disj_Bext, ?_, hFn_supp, hFn_ne, fun _ => rfl,
    fun _ => rfl, ?_, ?_, ?_, isClosed_closedBall, ?_, hCF_avoid, hIntra, hBFi_avoid, hBFbot_avoid,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `stage3StrictDiscHits V' W.wCore ⊆ stage3StrictDiscHits V W.wCore \ {(p, (i, x))}`
    rintro ⟨q, ⟨j, y⟩⟩ ⟨hq, he⟩
    have hEqOld := hHit_F_eq q (parabLensInt2D_subset_parabLens2D hq) j y he
    refine ⟨⟨hq, he.trans hEqOld⟩, ?_⟩
    intro hmem
    have hpq : (q, (j, y)) = (p, (i, x)) := Set.mem_singleton_iff.mp hmem
    have hji : j = i := congrArg (fun z : Euc 2 × (ι × ClosedD2) => z.2.1) hpq
    have hyx : y = x := congrArg (fun z : Euc 2 × (ι × ClosedD2) => z.2.2) hpq
    subst hji; subst hyx
    exact hHit_outside_ru q (parabLensInt2D_subset_parabLens2D hq) y he
      (Metric.mem_closedBall_self hru_pos.le)
  · -- `V'.excessMixed = V.excessMixed`
    intro j₁ j₂
    ext y
    change ((F_next j₁).core y.1 = (V.G₁ j₂).core y.2 ∧ (j₁ = j₂ → y ≠ (V.diag_dual_pt j₁).1)) ↔
      ((V.F₁ j₁).core y.1 = (V.G₁ j₂).core y.2 ∧ (j₁ = j₂ → y ≠ (V.diag_dual_pt j₁).1))
    rw [hMixedEq j₁ j₂ y.1 y.2]
  · -- `fgLocalSign` preserved on `V.excessMixed`
    intro j₁ j₂ y hy
    exact hMixedSign j₁ j₂ y hy.1
  · -- `Stage3InitialCarrier V' j ⊆ E j`
    intro j
    exact Set.union_subset (hFcarrier j) (hGcarrier j)
  · -- `(V'.F₁ i).core y = (V.F₁ i).core y` outside `CF`
    intro y hy
    change (F_next i).core y = (V.F₁ i).core y
    rw [hFn_self]
    exact hDn_out_half y fun hm => hy (Metric.ball_subset_closedBall hm)
  · -- `F_transv` for `W` on `V'`
    intro q hq j y he
    have hqL := parabLensInt2D_subset_parabLens2D hq
    have heCore : W.wCore q = (V'.F₁ j).core y := he.trans (discCoreMap4D_eq_core _ _)
    by_cases hj : j = i
    · subst j
      have hout := hHit_outside_ru q hqL y heCore
      have hEv : discCoreMap4D (V'.F₁ i) =ᶠ[𝓝 y.1] discCoreMap4D (V.F₁ i) := by
        have hyOpen : y.1 ∈ OpenD2 := by
          have heOld : W.wCore q = (V.F₁ i).core y := heCore.trans (hHit_F_eq q hqL i y heCore)
          by_contra hn
          have hnorm : ‖y.1‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp y.2)
              (le_of_not_gt fun h => hn (mem_ball_zero_iff.mpr h))
          let z : BoundaryS1 := ⟨y.1, mem_sphere_zero_iff_norm.mpr hnorm⟩
          have hz : boundaryS1ToD2 z = y := Subtype.ext rfl
          have hb : (V.F₁ i).core y ∈ Set.range (P.boundary i).map := by
            rw [← hz, (V.F₁ i).core_agrees_boundary z]; exact ⟨_, rfl⟩
          have hw : W.wCore q ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D :=
            ⟨WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0],
              Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hqL⟩, rfl⟩
          exact Set.disjoint_left.mp W.disj_K hw (Or.inr (Set.mem_iUnion.mpr ⟨i, heOld ▸ hb⟩))
        filter_upwards [Metric.isOpen_ball.mem_nhds hyOpen,
          isClosed_closedBall.isOpen_compl.mem_nhds hout] with w hw hwOut
        let z : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw⟩
        change discCoreMap4D (F_next i) z.1 = discCoreMap4D (V.F₁ i) z.1
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, hFn_self]
        exact hDn_out_half z fun hm => hwOut (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hm))
      have hOldTr := htrD q hq i y (he.trans hEv.eq_of_nhds)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (W.wCore q) ∘ W.wCore) q).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (W.wCore q) ∘ discCoreMap4D (V'.F₁ i)) y.1).toLinearMap = ⊤
      rw [(hEv.fun_comp (chartAt Euc4 (W.wCore q))).fderiv_eq]
      exact hOldTr
    · have hFj : V'.F₁ j = V.F₁ j := hFn_ne j hj
      rw [hFj] at he ⊢
      exact htrD q hq j y he
  · -- `no_sheet_double` for `W` on `V'`
    intro q hq a₁ a₂ hne hab hwa
    have hqL := parabLensInt2D_subset_parabLens2D hq
    have h1 := hHit_sheet_eq q hqL a₁ hwa
    have h2 := hHit_sheet_eq q hqL a₂ (hwa.trans hab)
    exact hnoDp q hq a₁ a₂ hne (h1.symm.trans (hab.trans h2)) (hwa.trans h1)
  · -- `no_self_dp_at_hit` for `W` on `V'`
    intro q hq a hwa q' hq' hne
    have h1 := hHit_sheet_eq q (parabLensInt2D_subset_parabLens2D hq) a hwa
    exact hSelf q hq a (hwa.trans h1) q' hq' hne
  · -- `finite_hits` for `W` on `V'`
    refine hfinite.subset ?_
    rintro ⟨q, a⟩ ⟨hq, he⟩
    exact ⟨hq, he.trans (hHit_sheet_eq q (parabLensInt2D_subset_parabLens2D hq) a he)⟩
  · -- `avoids_arcs` for `W` on `V'`
    intro q hq l t
    constructor
    · intro he
      have hOld : (V'.F₁ (D.pair l).disc).core (D.α l t) = D.discArc l t := by
        by_cases hj : (D.pair l).disc = i
        · have hout := hCF_avoid l hj t
          change (F_next (D.pair l).disc).core (D.α l t) = (V.F₁ (D.pair l).disc).core (D.α l t)
          rw [hj, hFn_self]
          exact hDn_out_half (D.α l t) fun hm => hout (Metric.ball_subset_closedBall hm)
        · change (F_next (D.pair l).disc).core (D.α l t) = (V.F₁ (D.pair l).disc).core (D.α l t)
          rw [hFn_ne _ hj]
      exact (harc q hq l t).1 (he.trans hOld)
    · exact (harc q hq l t).2

end OneStep

section ClearingInduction
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δS δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δS}
  (D₀ : Stage3MixedWhitneyArcs S)

/-- Reachable state invariant maintained across the finite stationary F-clearing
induction on one prepared active Whitney disc `W`. -/
structure SwarmClearingReady
    (L : Set D₀.κ) {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ j, Set.range (P.boundary j).map) ρ Φ)
    (E : ι → Set M) (I_inc : Set ι) (Z_B : Set (Euc 2))
    (V_init V : Stage2BalancedDETData P δ) : Prop where
  carrier : ∀ j, Stage3InitialCarrier V j ⊆ E j
  G_eq : ∀ j, V.G₁ j = V_init.G₁ j
  F_fix_out : ∀ j, j ∉ I_inc → V.F₁ j = V_init.F₁ j
  diag : ∀ j, (V.diag_dual_pt j).1 = (S.diag_dual_pt j).1
  exact_mixed : ∀ j₁ j₂, V.excessMixed j₁ j₂ = D₀.pendingMixed L j₁ j₂
  mixed_sign : ∀ l ∈ L, ∀ s, manifoldTransverseSign4D P.orient
    (discCoreMap4D (V.F₁ (D₀.pair l).disc))
    (sphereLocalCoreMap4D (V.G₁ (D₀.pair l).sphere) ((D₀.pair l).spherePoint s))
    ((D₀.pair l).discPoint s).1 (sphereLocalCoord4D ((D₀.pair l).spherePoint s)) = signToInt s
  axis_disc_clean : ∀ l ∈ L, ∀ t : unitInterval,
    (D₀.α l t : Euc 2) ∉ V.discCrossBad (D₀.pair l).disc
  axis_sphere_clean : ∀ l ∈ L, ∀ t : unitInterval,
    D₀.β l t ∉ V.sphereCrossBad (D₀.pair l).sphere
  axis_disc_germ : ∀ l ∈ L, ∀ t : unitInterval,
    D₀.currentRawDiscCore V l =ᶠ[𝓝 (Stage3MixedWhitneyArcs.stripLine (D₀.discY l) t)]
      D₀.currentRawDiscCore S l
  axis_sphere_germ : ∀ l ∈ L, ∀ t : unitInterval,
    D₀.currentRawSphereCore V l =ᶠ[𝓝 (Stage3MixedWhitneyArcs.stripLine (D₀.sphereY l) t)]
      D₀.currentRawSphereCore S l
  F_transv : ∀ q ∈ parabLensInt2D, ∀ j (y : ClosedD2),
    IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (V.F₁ j)) q y.1
  G_transv : ∀ q ∈ parabLensInt2D, ∀ j (u : SphereS2),
    IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (V.G₁ j) u) q (sphereLocalCoord4D u)
  no_sheet_double : ∀ q ∈ parabLensInt2D, ∀ a₁ a₂ : SheetDom ι, a₁ ≠ a₂ →
    sheetCore V.F₁ V.G₁ a₁ = sheetCore V.F₁ V.G₁ a₂ →
    W.wCore q ≠ sheetCore V.F₁ V.G₁ a₁
  no_self_dp_at_hit : ∀ q ∈ parabLensInt2D, ∀ a : SheetDom ι,
    W.wCore q = sheetCore V.F₁ V.G₁ a →
    ∀ q' ∈ parabLens2D, q ≠ q' → W.wCore q ≠ W.wCore q'
  finite_hits : {qa : Euc 2 × SheetDom ι | qa.1 ∈ parabLensInt2D ∧
    W.wCore qa.1 = sheetCore V.F₁ V.G₁ qa.2}.Finite
  avoids_arcs : ∀ q ∈ parabLensInt2D, ∀ l ∈ L, ∀ t : unitInterval,
    W.wCore q ≠ D₀.discArc l t ∧ W.wCore q ≠ D₀.sphereArc l t
  hit_not_ZB : ∀ q ∈ parabLensInt2D, ∀ j (y : ClosedD2),
    W.wCore q = (V.F₁ j).core y → q ∉ Z_B
  hit_in_Iinc : ∀ q ∈ parabLensInt2D, ∀ j (y : ClosedD2),
    W.wCore q = (V.F₁ j).core y → j ∈ I_inc

/-- Extract a rebased `Stage3MixedWhitneyArcs V` over `L` together with a
positive width `d' > 0` where `Φ` agrees with the rebased guide core strips. -/
theorem SwarmClearingReady.exists_rebased_arcs
    {L : Set D₀.κ} {k : D₀.κ} (hk : k ∈ L) (b : Bool)
    {ρ : ℝ} {Φ : Euc4 → M}
    {W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ j, Set.range (P.boundary j).map) ρ Φ}
    {d_W : ℝ} (hdW : 0 < d_W)
    (hF0 : ∀ q : Euc 2, |q 0| ≤ 1 + d_W / 8 → |q 1| ≤ d_W / 8 →
      Φ (parabSheetF q) = D₀.clearDiscCore k b q)
    (hG0 : ∀ q : Euc 2, |q 1| ≤ 1 + d_W / 8 → |q 0| ≤ d_W / 8 →
      Φ (parabSheetG q) = D₀.sphereStripCore k q)
    {E : ι → Set M} {I_inc : Set ι} {Z_B : Set (Euc 2)}
    {V_init V : Stage2BalancedDETData P δ}
    (hR : SwarmClearingReady D₀ L W E I_inc Z_B V_init V) :
    ∃ (Dcur : Stage3MixedWhitneyArcs V) (kcur : Dcur.κ) (d' : ℝ),
      0 < d' ∧
      (Dcur.pair kcur).disc = (D₀.pair k).disc ∧
      (Dcur.pair kcur).sphere = (D₀.pair k).sphere ∧
      (∀ s, (Dcur.pair kcur).discPoint s = (D₀.pair k).discPoint s) ∧
      (∀ s, (Dcur.pair kcur).spherePoint s = (D₀.pair k).spherePoint s) ∧
      (∀ l : Dcur.κ, ∃ l₀ ∈ L,
        (Dcur.pair l).disc = (D₀.pair l₀).disc ∧
        (Dcur.pair l).sphere = (D₀.pair l₀).sphere ∧
        Dcur.α l = D₀.α l₀ ∧ Dcur.β l = D₀.β l₀ ∧
        Dcur.discArc l = D₀.discArc l₀ ∧ Dcur.sphereArc l = D₀.sphereArc l₀) ∧
      (∀ q : Euc 2, |q 0| ≤ 1 + d' / 8 → |q 1| ≤ d' / 8 →
        Φ (parabSheetF q) = Dcur.clearDiscCore kcur b q) ∧
      (∀ q : Euc 2, |q 1| ≤ 1 + d' / 8 → |q 0| ≤ d' / 8 →
        Φ (parabSheetG q) = Dcur.sphereStripCore kcur q) := by
  obtain ⟨dm, gm, hdm, hgm, hD, hG⟩ :=
    D₀.exists_current_clean_equal_source_margins V L
      hR.axis_disc_clean hR.axis_sphere_clean hR.axis_disc_germ hR.axis_sphere_germ
  let Dcur := D₀.rebasePending V L dm gm hdm hgm hR.diag hR.exact_mixed hR.mixed_sign
    (fun l hl u h0 h1 => (hD l hl u h0 h1).1)
    (fun l hl u h0 h1 => (hG l hl u h0 h1).1)
  have hStrip := D₀.rebasePending_stripCore_eq_of_raw V L dm gm hdm hgm hR.diag hR.exact_mixed
    hR.mixed_sign
    (fun l hl u h0 h1 => (hD l hl u h0 h1).1)
    (fun l hl u h0 h1 => (hG l hl u h0 h1).1)
    (fun l hl u h0 h1 => (hD l hl u h0 h1).2)
    (fun l hl u h0 h1 => (hG l hl u h0 h1).2)
  have hArcs := D₀.rebasePending_arcs_eq_of_axis_values V L dm gm hdm hgm hR.diag hR.exact_mixed
    hR.mixed_sign
    (fun l hl u h0 h1 => (hD l hl u h0 h1).1)
    (fun l hl u h0 h1 => (hG l hl u h0 h1).1)
    (fun l hl t => by
      have h := (hR.axis_disc_germ l hl t).eq_of_nhds
      change discCoreMap4D (V.F₁ (D₀.pair l).disc) (D₀.α l t).1 =
        discCoreMap4D (S.F₁ (D₀.pair l).disc) (D₀.α l t).1 at h
      rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h)
    (fun l hl t => (hR.axis_sphere_germ l hl t).eq_of_nhds)
  let kcur : Dcur.κ := ⟨k, hk⟩
  let d' : ℝ := min d_W (Dcur.stripRadius kcur)
  have hd' : 0 < d' := lt_min hdW (Dcur.stripRadius_pos kcur)
  refine ⟨Dcur, kcur, d', hd', rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun l => ⟨l.1, l.2, rfl, rfl, rfl, rfl, hArcs.1 l, hArcs.2.1 l⟩, ?_, ?_⟩
  · intro q h0 h1
    have hd1 : d' ≤ d_W := min_le_left _ _
    have hd2 : d' ≤ Dcur.stripRadius kcur := min_le_right _ _
    have hq0 : |q 0| ≤ 1 + d_W / 8 := by linarith
    have hq1 : |q 1| ≤ d_W / 8 := by linarith
    have he := hF0 q hq0 hq1
    have hz : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (q, 0) := by
      ext j; fin_cases j <;> rfl
    unfold Stage3MixedWhitneyArcs.clearDiscCore at he ⊢
    rw [hz] at he ⊢
    exact he.trans (hStrip.1 kcur b q (by linarith [Dcur.stripRadius_pos kcur])
      (by linarith [Dcur.stripRadius_pos kcur])).symm
  · intro q h1 h0
    have hd1 : d' ≤ d_W := min_le_left _ _
    have hd2 : d' ≤ Dcur.stripRadius kcur := min_le_right _ _
    exact (hG0 q (by linarith) (by linarith)).trans
      (hStrip.2 kcur q (by linarith [Dcur.stripRadius_pos kcur])
        (by linarith [Dcur.stripRadius_pos kcur])).symm

set_option maxHeartbeats 1800000 in
/-- Clear EVERY strict interior `W`-`F` intersection on one prepared active
Whitney disc `W`, preserving the entire `SwarmClearingReady` package, fixing
all spheres `G` and all nonincident discs `i ∉ I_inc`, keeping the aggregate
compact support inside `W.compactCarrier` and disjoint from `B_ext`. -/
theorem swarm_finite_stationary_clearing
    {L : Set D₀.κ} {k : D₀.κ} (hk : k ∈ L) (b : Bool)
    {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ j, Set.range (P.boundary j).map) ρ Φ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1 / 4)
    (hΦsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D))
    (hΦinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    {d_W : ℝ} (hdW : 0 < d_W)
    (hF0 : ∀ q : Euc 2, |q 0| ≤ 1 + d_W / 8 → |q 1| ≤ d_W / 8 →
      Φ (parabSheetF q) = D₀.clearDiscCore k b q)
    (hG0 : ∀ q : Euc 2, |q 1| ≤ 1 + d_W / 8 → |q 0| ≤ d_W / 8 →
      Φ (parabSheetG q) = D₀.sphereStripCore k q)
    (E : ι → Set M)
    (hEsmall : ∀ j, HasControlDiameter r δ (E j))
    (hElf : LocallyFinite E)
    (I_inc : Set ι)
    (hWcarrier_I : ∀ j ∈ I_inc, W.compactCarrier ⊆ E j)
    {B_ext : Set M} (hBext : IsClosed B_ext)
    {Z_B : Set (Euc 2)} (hZB : Z_B.Finite)
    (hBhit : ∀ q ∈ parabLens2D, q 1 < 1 - q 0 ^ 2 → W.wCore q ∈ B_ext → q ∈ Z_B)
    (V_init : Stage2BalancedDETData P δ)
    (hInit : SwarmClearingReady D₀ L W E I_inc Z_B V_init V_init) :
    ∃ (V_F : Stage2BalancedDETData P δ) (U_F : Set M),
      SwarmClearingReady D₀ L W E I_inc Z_B V_init V_F ∧
      IsCompact U_F ∧ U_F ⊆ W.compactCarrier ∧ Disjoint U_F B_ext ∧
      (∀ q ∈ parabLensInt2D, ∀ j (y : ClosedD2), W.wCore q ≠ (V_F.F₁ j).core y) ∧
      (∀ j, CoreEditSupported (V_init.F₁ j).core (V_F.F₁ j).core U_F) ∧
      (∀ j, V_F.G₁ j = V_init.G₁ j) ∧
      (∀ j, j ∉ I_inc → V_F.F₁ j = V_init.F₁ j) ∧
      (∀ j, (V_F.diag_dual_pt j).1 = (V_init.diag_dual_pt j).1) ∧
      (∀ j₁ j₂, V_F.excessMixed j₁ j₂ = V_init.excessMixed j₁ j₂) ∧
      (∀ j₁ j₂, ∀ y ∈ V_init.excessMixed j₁ j₂,
        fgLocalSign V_F.F₁ V_F.G₁ j₁ j₂ y = fgLocalSign V_init.F₁ V_init.G₁ j₁ j₂ y) := by
  classical
  have hStep : ∀ V : Stage2BalancedDETData P δ,
      SwarmClearingReady D₀ L W E I_inc Z_B V_init V →
      ∀ hit ∈ stage3StrictDiscHits V W.wCore,
      ∃ (V' : Stage2BalancedDETData P δ) (U : Set M),
        SwarmClearingReady D₀ L W E I_inc Z_B V_init V' ∧
        IsCompact U ∧ U ⊆ W.compactCarrier ∧ Disjoint U B_ext ∧
        (stage3StrictDiscHits V' W.wCore ⊆ stage3StrictDiscHits V W.wCore \ {hit}) ∧
        (∀ j, CoreEditSupported (V.F₁ j).core (V'.F₁ j).core U) ∧
        (∀ j, V'.G₁ j = V.G₁ j) ∧
        (∀ j ∈ I_incᶜ, V'.F₁ j = V.F₁ j) ∧
        (∀ j, (V'.diag_dual_pt j).1 = (V.diag_dual_pt j).1) ∧
        (∀ j₁ j₂, V'.excessMixed j₁ j₂ = V.excessMixed j₁ j₂) ∧
        (∀ j₁ j₂, ∀ y ∈ V.excessMixed j₁ j₂,
          fgLocalSign V'.F₁ V'.G₁ j₁ j₂ y = fgLocalSign V.F₁ V.G₁ j₁ j₂ y) := by
    intro V hR hit hhit
    rcases hit with ⟨p, ⟨i, x⟩⟩
    obtain ⟨hp, hHit⟩ := hhit
    obtain ⟨Dcur, kcur, d', hd', hkd, hks, _, _, hL_map, hF', hG'⟩ :=
      hR.exists_rebased_arcs D₀ hk b hdW hF0 hG0
    have harc_cur : ∀ q ∈ parabLensInt2D, ∀ l : Dcur.κ, ∀ t : unitInterval,
        W.wCore q ≠ Dcur.discArc l t ∧ W.wCore q ≠ Dcur.sphereArc l t := by
      intro q hq l t
      obtain ⟨l₀, hl₀, _, _, _, _, hda, hsa⟩ := hL_map l
      rw [hda, hsa]
      exact hR.avoids_arcs q hq l₀ hl₀ t
    have hi_inc : i ∈ I_inc := hR.hit_in_Iinc p hp i x hHit
    have hpZB : p ∉ Z_B := hR.hit_not_ZB p hp i x hHit
    obtain ⟨V', U, CF, BF_i, BF_bot, hUcpt, hUsub, hUdisj, hDel, hEdit, hFne, hGeq, hDiag,
      hMixed, hMixedSign, hCarr, hCFcl, hCFout, hCFavoid, hIntra, hBFi_av, hBFbot_av,
      hFtr', hNoDp', hSelf', hFin', hArc'⟩ :=
      swarm_stationary_F_one_step Dcur kcur b W hρ hρ1 hΦsm hΦinj hd' hF' hG'
        hR.F_transv hR.G_transv hR.no_sheet_double hR.no_self_dp_at_hit harc_cur hR.finite_hits
        E hEsmall hElf hR.carrier hBext hZB hBhit hp hpZB i x hHit (hWcarrier_I i hi_inc)
    -- Reconstruct `SwarmClearingReady` for `V'`.
    have hR' : SwarmClearingReady D₀ L W E I_inc Z_B V_init V' := by
      refine {
        carrier := hCarr
        G_eq := fun j => (hGeq j).trans (hR.G_eq j)
        F_fix_out := fun j hj => (hFne j (fun h => hj (h ▸ hi_inc))).trans (hR.F_fix_out j hj)
        diag := fun j => (hDiag j).trans (hR.diag j)
        exact_mixed := fun j₁ j₂ => (hMixed j₁ j₂).trans (hR.exact_mixed j₁ j₂)
        mixed_sign := fun l hl s => by
          have hmem : ((D₀.pair l).discPoint s, (D₀.pair l).spherePoint s) ∈
              V.excessMixed (D₀.pair l).disc (D₀.pair l).sphere := by
            rw [hR.exact_mixed]; exact ⟨l, hl, rfl, rfl, ⟨s, rfl⟩⟩
          exact (hMixedSign _ _ _ hmem).trans (hR.mixed_sign l hl s)
        axis_disc_clean := fun l hl t hbad => by
          have hFind : ∃ l' : Dcur.κ,
              (Dcur.pair l').disc = (D₀.pair l).disc ∧ Dcur.α l' = D₀.α l := by
            have hmem : ((D₀.pair l).discPoint false, (D₀.pair l).spherePoint false) ∈
                V.excessMixed (D₀.pair l).disc (D₀.pair l).sphere := by
              rw [hR.exact_mixed]; exact ⟨l, hl, rfl, rfl, ⟨false, rfl⟩⟩
            obtain ⟨l', s', hd', _⟩ := Dcur.covers _ _ _ _ hmem.1 hmem.2
            obtain ⟨l₀, _, hpd0, _, hα0, _, _, _⟩ := hL_map l'
            have hll : l₀ = l := by
              have h1 : (D₀.pair l₀).disc = (D₀.pair l).disc := hpd0.symm.trans (congrArg Prod.fst hd')
              have h2 : (D₀.pair l₀).discPoint s' = (D₀.pair l).discPoint false := by
                have hv := congrArg (fun z : ι × ClosedD2 => z.2) hd'
                have hαend := Dcur.α_end l' s'
                have hαend0 := D₀.α_end l₀ s'
                rw [hα0] at hαend
                exact hαend0.symm.trans (hαend.trans hv)
              rw [← D₀.α_end l₀ s', ← D₀.α_end l false] at h2
              exact (D₀.α_tagged_inj h1 h2).1
            subst l₀
            exact ⟨l', hpd0, hα0⟩
          rcases hbad with ⟨z, hz, hzeq⟩ | hdiag
          · have hz_eq : z = D₀.α l t := Subtype.ext hzeq
            subst z
            rcases hIntra (D₀.pair l).disc hz with (hOld | ⟨hli, hBi⟩) | ⟨hlbot, hBbot⟩
            · exact hR.axis_disc_clean l hl t (Or.inl ⟨D₀.α l t, hOld, rfl⟩)
            · obtain ⟨l', hpair_d, hαeq⟩ := hFind
              exact hBFi_av l' (hpair_d.trans hli) t (by rw [hαeq]; exact hBi)
            · obtain ⟨l', hpair_d, hαeq⟩ := hFind
              exact hBFbot_av l' (hpair_d.trans hlbot) t (by rw [hαeq]; exact hBbot)
          · exact hR.axis_disc_clean l hl t (Or.inr (by rw [← hDiag]; exact hdiag))
        axis_sphere_clean := fun l hl t hbad => by
          apply hR.axis_sphere_clean l hl t
          rcases hbad with ⟨j, u, hne, heq⟩ | hdiag
          · left; exact ⟨j, u, hne, by rw [← hGeq, ← hGeq]; exact heq⟩
          · right; rwa [← hDiag]
        axis_disc_germ := fun l hl t => by
          have hStepGerm : D₀.currentRawDiscCore V' l =ᶠ[𝓝 (Stage3MixedWhitneyArcs.stripLine (D₀.discY l) t)]
              D₀.currentRawDiscCore V l := by
            by_cases hli : (D₀.pair l).disc = i
            · have hmem : ((D₀.pair l).discPoint false, (D₀.pair l).spherePoint false) ∈
                  V.excessMixed (D₀.pair l).disc (D₀.pair l).sphere := by
                rw [hR.exact_mixed]; exact ⟨l, hl, rfl, rfl, ⟨false, rfl⟩⟩
              obtain ⟨l', s', hd', _⟩ := Dcur.covers _ _ _ _ hmem.1 hmem.2
              obtain ⟨l₀, _, hpd0, _, hα0, _, _, _⟩ := hL_map l'
              have hll : l₀ = l := by
                have h1 : (D₀.pair l₀).disc = (D₀.pair l).disc := hpd0.symm.trans (congrArg Prod.fst hd')
                have h2 : (D₀.pair l₀).discPoint s' = (D₀.pair l).discPoint false := by
                  have hv := congrArg (fun z : ι × ClosedD2 => z.2) hd'
                  have hαend := Dcur.α_end l' s'
                  have hαend0 := D₀.α_end l₀ s'
                  rw [hα0] at hαend
                  exact hαend0.symm.trans (hαend.trans hv)
                rw [← D₀.α_end l₀ s', ← D₀.α_end l false] at h2
                exact (D₀.α_tagged_inj h1 h2).1
              subst l₀
              have hNotCF : (D₀.α l t : Euc 2) ∉ CF := by
                rw [← hα0]; exact hCFavoid l' (hpd0.trans hli) t
              have hO : IsOpen (OpenD2 ∩ CFᶜ) := Metric.isOpen_ball.inter hCFcl.isOpen_compl
              have hAxis : D₀.discMap l (Stage3MixedWhitneyArcs.stripLine (D₀.discY l) t) ∈ OpenD2 ∩ CFᶜ :=
                ⟨D₀.α_open l t, hNotCF⟩
              filter_upwards [(D₀.discMap l).continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hAxis)] with u hu
              let z : ClosedD2 := ⟨D₀.discMap l u, Metric.ball_subset_closedBall hu.1⟩
              change discCoreMap4D (V'.F₁ (D₀.pair l).disc) z.1 = discCoreMap4D (V.F₁ (D₀.pair l).disc) z.1
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, hli]
              exact hCFout z hu.2
            · filter_upwards with u
              change discCoreMap4D (V'.F₁ (D₀.pair l).disc) (D₀.discMap l u) =
                discCoreMap4D (V.F₁ (D₀.pair l).disc) (D₀.discMap l u)
              rw [hFne _ hli]
          exact hStepGerm.trans (hR.axis_disc_germ l hl t)
        axis_sphere_germ := fun l hl t => by
          have hEq : D₀.currentRawSphereCore V' l = D₀.currentRawSphereCore V l := by
            funext u; unfold Stage3MixedWhitneyArcs.currentRawSphereCore; rw [hGeq]
          rw [hEq]
          exact hR.axis_sphere_germ l hl t
        F_transv := hFtr'
        G_transv := fun q hq j u => by rw [hGeq j]; exact hR.G_transv q hq j u
        no_sheet_double := hNoDp'
        no_self_dp_at_hit := hSelf'
        finite_hits := hFin'
        avoids_arcs := fun q hq l hl t => hR.avoids_arcs q hq l hl t
        hit_not_ZB := fun q hq j y he => by
          have hOld := (hDel (show (q, (j, y)) ∈ stage3StrictDiscHits V' W.wCore from ⟨hq, he⟩)).1
          exact hR.hit_not_ZB q hOld.1 j y hOld.2
        hit_in_Iinc := fun q hq j y he => by
          have hOld := (hDel (show (q, (j, y)) ∈ stage3StrictDiscHits V' W.wCore from ⟨hq, he⟩)).1
          exact hR.hit_in_Iinc q hOld.1 j y hOld.2 }
    exact ⟨V', U, hR', hUcpt, hUsub, hUdisj, hDel, hEdit, hGeq,
      fun j hj => hFne j (fun h => hj (h ▸ hi_inc)), hDiag, hMixed, hMixedSign⟩
  obtain ⟨V_F, U_F, hRF, hUcpt, hUsub, hUdisj, hNoF, hEdit, hGeq, hFix, hDiag, hMixed, hSign⟩ :=
    stage3_finite_stationary_clearing W.wCore W.compactCarrier B_ext I_incᶜ
      (SwarmClearingReady D₀ L W E I_inc Z_B V_init) hStep V_init hInit
      (stage3StrictDiscHits_finite_of_sheetHits V_init W.wCore hInit.finite_hits)
  exact ⟨V_F, U_F, hRF, hUcpt, hUsub, hUdisj, hNoF, hEdit, hGeq, hFix, hDiag, hMixed, hSign⟩

end ClearingInduction

#print axioms swarm_stationary_F_one_step
#print axioms SwarmClearingReady.exists_rebased_arcs
#print axioms swarm_finite_stationary_clearing
end Poincare4DModern.Core
