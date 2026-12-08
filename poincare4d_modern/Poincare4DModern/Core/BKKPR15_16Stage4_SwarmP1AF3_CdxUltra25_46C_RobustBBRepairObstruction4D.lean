import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.TransverseChartAndFramedDisc4D

/-!
# Quantitative local crossing persistence under independent B-side repairs

No global claim: this eliminates arbitrarily small continuous chart-wise
repairs of an individual crossing, even if the repair may leave the old
cap carriers and move local boundary circles. It does not prohibit repairs
that cross the quantitative threshold.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def cdxUltra25CrossClamp (x : Euc2) : ClosedD2 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

private lemma continuous_cdxUltra25CrossClamp : Continuous cdxUltra25CrossClamp :=
  Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀
      (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)))).smul continuous_id) _

private lemma cdxUltra25CrossClamp_eq_of_le {x : Euc2} (h : ‖x‖ ≤ 1) : (cdxUltra25CrossClamp x : Euc2) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left h, inv_one, one_smul]

private lemma cdxUltra25CrossClamp_eq_of_norm_lt {x : Euc2} (h : ‖(cdxUltra25CrossClamp x : Euc2)‖ < 1) :
    (cdxUltra25CrossClamp x : Euc2) = x := by
  apply cdxUltra25CrossClamp_eq_of_le
  by_contra! hn
  change ‖(max 1 ‖x‖)⁻¹ • x‖ < 1 at h
  rw [max_eq_right hn.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (zero_lt_one.trans hn)),
    inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hn))] at h
  exact lt_irrefl _ h

/-- Robust four-dimensional crossing lemma. Unlike the exact-coordinate
crossing theorem, boundary circles may move, and the replacements need not
stay in the original immersed cap frame. The sum of each boundary's radial
error and the opposing transverse excursion must be strictly less than one. -/
theorem cdxUltra25_robust_crossing_disks_intersect
    (f g : C(ClosedD2, Euc2 × Euc2)) {a b c dd : ℝ}
    (hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → ‖(f u).1 - u.1‖ ≤ a)
    (hg : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → ‖(g v).2 - v.1‖ ≤ b)
    (hfsmall : ∀ u, ‖(f u).2‖ ≤ c) (hgsmall : ∀ v, ‖(g v).1‖ ≤ dd)
    (had : a + dd < 1) (hbc : b + c < 1) :
    ∃ u v, f u = g v := by
  let e : ClosedD2 × ClosedD2 → stdDisk 4 := fun p =>
    ⟨(1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1, p.2.1), by
      have h0 : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = 0 := by ext i; fin_cases i <;> rfl
      have hnorm : ‖euc2ProdToEuc4 (p.1.1, p.2.1)‖ ≤ ‖p.1.1‖ + ‖p.2.1‖ := by
        simpa only [h0, sub_zero, norm_zero] using norm_euc2ProdToEuc4_sub_le p.1.1 p.2.1 0 0
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2]⟩
  let d : stdDisk 4 → ClosedD2 × ClosedD2 := fun z =>
    (cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod z.1).1),
     cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod z.1).2))
  have he : Continuous e := Continuous.subtype_mk ((continuous_const (y := (1 / 2 : ℝ))).smul
    (contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))) _
  have hd : Continuous d :=
    (continuous_cdxUltra25CrossClamp.comp ((continuous_const (y := (2 : ℝ))).smul
      (continuous_fst.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val)))).prodMk
    (continuous_cdxUltra25CrossClamp.comp ((continuous_const (y := (2 : ℝ))).smul
      (continuous_snd.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val))))
  have hde (p : ClosedD2 × ClosedD2) : d (e p) = p := by
    have hz : euc4ToEuc2Prod ((1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1, p.2.1)) =
        ((1 / 2 : ℝ) • p.1.1, (1 / 2 : ℝ) • p.2.1) := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
    have hc (u : Euc2) : (2 : ℝ) • ((1 / 2 : ℝ) • u) = u := by rw [smul_smul]; norm_num
    apply Prod.ext <;> apply Subtype.ext
    · change (cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod _).1) : Euc2) = p.1.1
      rw [hz, hc, cdxUltra25CrossClamp_eq_of_le (mem_closedBall_zero_iff.mp p.1.2)]
    · change (cdxUltra25CrossClamp ((2 : ℝ) • (euc4ToEuc2Prod _).2) : Euc2) = p.2.1
      rw [hz, hc, cdxUltra25CrossClamp_eq_of_le (mem_closedBall_zero_iff.mp p.2.2)]
  let F : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
    (cdxUltra25CrossClamp (p.1.1 - (f p.1).1 + (g p.2).1), cdxUltra25CrossClamp (p.2.1 - (g p.2).2 + (f p.1).2))
  have hF : Continuous F :=
    (continuous_cdxUltra25CrossClamp.comp (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_fst.comp (f.continuous.comp continuous_fst))).add
      (continuous_fst.comp (g.continuous.comp continuous_snd)))).prodMk
    (continuous_cdxUltra25CrossClamp.comp (((continuous_subtype_val.comp continuous_snd).sub
      (continuous_snd.comp (g.continuous.comp continuous_snd))).add
      (continuous_snd.comp (f.continuous.comp continuous_fst))))
  obtain ⟨z, hz⟩ := brouwer_fixed_point_stdDisk 4 ⟨e ∘ F ∘ d, he.comp (hF.comp hd)⟩
  have hp : F (d z) = d z := (hde (F (d z))).symm.trans (congrArg d hz)
  rcases hdz : d z with ⟨u, v⟩
  rw [hdz] at hp
  have h₁ : (cdxUltra25CrossClamp (u.1 - (f u).1 + (g v).1) : Euc2) = u.1 := congrArg (fun p => p.1.1) hp
  have h₂ : (cdxUltra25CrossClamp (v.1 - (g v).2 + (f u).2) : Euc2) = v.1 := congrArg (fun p => p.2.1) hp
  have hu : ‖u.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) fun hn => by
    have hsmall : ‖u.1 - (f u).1 + (g v).1‖ < 1 := by
      calc
        ‖u.1 - (f u).1 + (g v).1‖ ≤ ‖u.1 - (f u).1‖ + ‖(g v).1‖ := norm_add_le _ _
        _ = ‖(f u).1 - u.1‖ + ‖(g v).1‖ := by rw [norm_sub_rev]
        _ ≤ a + dd := add_le_add (hf u hn) (hgsmall v)
        _ < 1 := had
    rw [cdxUltra25CrossClamp_eq_of_le hsmall.le] at h₁
    exact (ne_of_lt hsmall) (by rw [h₁, hn])
  have hv : ‖v.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) fun hn => by
    have hsmall : ‖v.1 - (g v).2 + (f u).2‖ < 1 := by
      calc
        ‖v.1 - (g v).2 + (f u).2‖ ≤ ‖v.1 - (g v).2‖ + ‖(f u).2‖ := norm_add_le _ _
        _ = ‖(g v).2 - v.1‖ + ‖(f u).2‖ := by rw [norm_sub_rev]
        _ ≤ b + c := add_le_add (hg v hn) (hfsmall u)
        _ < 1 := hbc
    rw [cdxUltra25CrossClamp_eq_of_le hsmall.le] at h₂
    exact (ne_of_lt hsmall) (by rw [h₂, hn])
  rw [cdxUltra25CrossClamp_eq_of_norm_lt (h₁.symm ▸ hu)] at h₁
  rw [cdxUltra25CrossClamp_eq_of_norm_lt (h₂.symm ▸ hv)] at h₂
  refine ⟨u, v, Prod.ext ?_ ?_⟩
  · calc (f u).1 = u.1 - (u.1 - (f u).1 + (g v).1) + (g v).1 := by abel
      _ = (g v).1 := by rw [h₁, sub_self, zero_add]
  · calc (f u).2 = v.1 - (g v).2 + (f u).2 - v.1 + (g v).2 := by abel
      _ = (g v).2 := by rw [h₂, sub_self, zero_add]

section MetricStability

variable {X : Type*} [MetricSpace X]

/-- A transverse crossing chart of two local disks gives a metric-size
threshold for arbitrary independently perturbed continuous fillings.
The perturbations may leave both old carriers. -/
theorem cdxUltra25_metric_crossing_stability
    (f₀ g₀ : C(ClosedD2, X)) {U : Set X} (hU : IsOpen U)
    (hF : Set.range f₀ ⊆ U) (hG : Set.range g₀ ⊆ U)
    (χ : X → Euc2 × Euc2) (hχ : ContinuousOn χ U) (hχinj : InjOn χ U)
    (hf₀ : ∀ u : ClosedD2, χ (f₀ u) = (u.1,0))
    (hg₀ : ∀ v : ClosedD2, χ (g₀ v) = (0,v.1)) :
    ∃ ε > 0, ∀ f g : C(ClosedD2,X),
      (∀ u, dist (f₀ u) (f u) < ε) →
      (∀ v, dist (g₀ v) (g v) < ε) →
      ∃ u v, f u = g v := by
  let L := Set.range f₀ ∪ Set.range g₀
  have hL : IsCompact L := (isCompact_range f₀.continuous).union (isCompact_range g₀.continuous)
  have hLU : L ⊆ U := union_subset hF hG
  obtain ⟨δ, hδ, hRoom⟩ := hL.exists_thickening_subset_open hU hLU
  have hUni := hL.uniformContinuousAt_of_continuousAt χ
    (fun x hx => hχ.continuousAt (hU.mem_nhds (hLU hx)))
    (Metric.dist_mem_uniformity (show (0 : ℝ) < 1/4 by norm_num))
  obtain ⟨ν,hν,hDist⟩ := Metric.mem_uniformity_dist.mp hUni
  refine ⟨min δ ν, lt_min hδ hν, ?_⟩
  intro f g hFnear hGnear
  have hfu (u : ClosedD2) : f u ∈ U := hRoom
    (Metric.mem_thickening_iff.mpr ⟨f₀ u,Or.inl ⟨u,rfl⟩,
      (dist_comm _ _).trans_lt ((hFnear u).trans_le (min_le_left _ _))⟩)
  have hgu (v : ClosedD2) : g v ∈ U := hRoom
    (Metric.mem_thickening_iff.mpr ⟨g₀ v,Or.inr ⟨v,rfl⟩,
      (dist_comm _ _).trans_lt ((hGnear v).trans_le (min_le_left _ _))⟩)
  let f' : C(ClosedD2,Euc2 × Euc2) :=
    ⟨χ ∘ f,hχ.comp_continuous f.continuous hfu⟩
  let g' : C(ClosedD2,Euc2 × Euc2) :=
    ⟨χ ∘ g,hχ.comp_continuous g.continuous hgu⟩
  have hfd (u : ClosedD2) : ‖f' u - (u.1,0)‖ < 1/4 := by
    have h := hDist ((hFnear u).trans_le (min_le_right _ _)) (Or.inl ⟨u,rfl⟩ : f₀ u ∈ L)
    change dist (χ (f₀ u)) (χ (f u)) < 1/4 at h
    rw [hf₀ u,dist_comm,dist_eq_norm] at h
    exact h
  have hgd (v : ClosedD2) : ‖g' v - (0,v.1)‖ < 1/4 := by
    have h := hDist ((hGnear v).trans_le (min_le_right _ _)) (Or.inr ⟨v,rfl⟩ : g₀ v ∈ L)
    change dist (χ (g₀ v)) (χ (g v)) < 1/4 at h
    rw [hg₀ v,dist_comm,dist_eq_norm] at h
    exact h
  obtain ⟨u,v,he⟩ := cdxUltra25_robust_crossing_disks_intersect f' g'
    (a := 1/4) (b := 1/4) (c := 1/4) (dd := 1/4)
    (fun u _ => (norm_fst_le (f' u - (u.1,0))).trans (hfd u).le)
    (fun v _ => (norm_snd_le (g' v - (0,v.1))).trans (hgd v).le)
    (fun u => by simpa only [Prod.snd_sub,sub_zero] using
      (norm_snd_le (f' u - (u.1,0))).trans (hfd u).le)
    (fun v => by simpa only [Prod.fst_sub,sub_zero] using
      (norm_fst_le (g' v - (0,v.1))).trans (hgd v).le)
    (by norm_num) (by norm_num)
  exact ⟨u,v,hχinj (hfu u) (hgu v) he⟩

end MetricStability

section ActualTransverse

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

set_option maxHeartbeats 2000000 in
/-- Any interior transverse intersection of two smooth caps persists
under all sufficiently small continuous changes of their core maps,
even without immersion, smoothness, or carrier containment of the changes.
This is a metric-neighborhood obstruction, not a control-radius obstruction. -/
theorem cdxUltra25_transverse_caps_local_repair_hits
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    (x y : ClosedD2) {V W : Set Euc2}
    (hV : IsOpen V) (hW : IsOpen W)
    (hVsub : V ⊆ OpenD2) (hWsub : W ⊆ OpenD2)
    (hx : (x : Euc2) ∈ V) (hy : (y : Euc2) ∈ W)
    (hEq : C₁.disc.core x = C₂.disc.core y)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D C₁.disc) (discCoreMap4D C₂.disc) x.1 y.1) :
    ∃ ε > 0, ∀ f g : C(ClosedD2,M),
      (∀ u, dist (C₁.disc.core u) (f u) < ε) →
      (∀ v, dist (C₂.disc.core v) (g v) < ε) →
      ∃ (u v : ClosedD2), u.1 ∈ V ∧ v.1 ∈ W ∧ f u = g v := by
  let G₁ := discCoreMap4D C₁.disc
  let G₂ := discCoreMap4D C₂.disc
  have hcp₁ : ∀ u : ClosedD2, G₁ u.1 = C₁.disc.core u := discCoreMap4D_eq_core _
  have hcp₂ : ∀ u : ClosedD2, G₂ u.1 = C₂.disc.core u := discCoreMap4D_eq_core _
  have h₁ : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ G₁ := swarmW03_contMDiff_discCoreMap4D _
  have h₂ : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ G₂ := swarmW03_contMDiff_discCoreMap4D _
  have he : G₁ x.1 = G₂ y.1 := (hcp₁ x).trans (hEq.trans (hcp₂ y).symm)
  let e := chartAt Euc4 (G₁ x.1)
  have hex : G₁ x.1 ∈ e.source := mem_chart_source _ _
  have hey : G₂ y.1 ∈ e.source := he ▸ hex
  have he_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Euc4)) (n := ∞) _)
  let U₁ := V ∩ G₁ ⁻¹' e.source
  let U₂ := W ∩ G₂ ⁻¹' e.source
  have hU₁ : IsOpen U₁ := hV.inter (e.open_source.preimage h₁.continuous)
  have hU₂ : IsOpen U₂ := hW.inter (e.open_source.preimage h₂.continuous)
  have h₁cd : ContDiffOn ℝ ∞ (e ∘ G₁) U₁ :=
    contMDiffOn_iff_contDiffOn.mp
      (he_cd.comp h₁.contMDiffOn (fun _ h => h.2))
  have h₂cd : ContDiffOn ℝ ∞ (e ∘ G₂) U₂ :=
    contMDiffOn_iff_contDiffOn.mp
      (he_cd.comp h₂.contMDiffOn (fun _ h => h.2))
  have htrans : IsTransverseAt (e ∘ G₁) (e ∘ G₂) x.1 y.1 := fun _ => htr he
  obtain ⟨ph,R,hR,_,_,hSource,_,_,hA,hB⟩ :=
    exists_euc4_smooth_transverse_straightening hU₁ hU₂ h₁cd h₂cd
      (show x.1 ∈ U₁ from ⟨hx,hex⟩) (show y.1 ∈ U₂ from ⟨hy,hey⟩)
      (congrArg e he) htrans e.open_target (e.map_source hex)
  let A (u : ClosedD2) := euc2ProdToEuc4 (R • u.1, 0)
  let B (v : ClosedD2) := euc2ProdToEuc4 (0, R • v.1)
  have h0 : euc2ProdToEuc4 ((0 : Euc2),(0 : Euc2)) = 0 := by ext i; fin_cases i <;> rfl
  have hAc (u : ClosedD2) : A u ∈ Metric.closedBall (0 : Euc4) R := by
    have hh := norm_euc2ProdToEuc4_sub_le (R • u.1) 0 0 0
    rw [h0,sub_zero,sub_zero,sub_self,norm_zero,add_zero,norm_smul,Real.norm_of_nonneg hR.le] at hh
    exact mem_closedBall_zero_iff.mpr (hh.trans (by nlinarith [mem_closedBall_zero_iff.mp u.2]))
  have hBc (v : ClosedD2) : B v ∈ Metric.closedBall (0 : Euc4) R := by
    have hh := norm_euc2ProdToEuc4_sub_le 0 (R • v.1) 0 0
    rw [h0,sub_zero,sub_self,sub_zero,norm_zero,zero_add,norm_smul,Real.norm_of_nonneg hR.le] at hh
    exact mem_closedBall_zero_iff.mpr (hh.trans (by nlinarith [mem_closedBall_zero_iff.mp v.2]))
  have hAp (u : ClosedD2) : A u ∈ PlaneA := ⟨rfl,rfl⟩
  have hBp (v : ClosedD2) : B v ∈ PlaneB := ⟨rfl,rfl⟩
  let L := projLeft (rfl : 2+2=4)
  let N := projRight (rfl : 2+2=4)
  let σ (u : ClosedD2) : ClosedD2 :=
    ⟨x.1 + L (A u), Metric.ball_subset_closedBall (hVsub ((hA (A u) (hAc u) (hAp u)).1.1))⟩
  let τ (v : ClosedD2) : ClosedD2 :=
    ⟨y.1 + N (B v), Metric.ball_subset_closedBall (hWsub ((hB (B v) (hBc v) (hBp v)).1.1))⟩
  have hAcont : Continuous A :=
    contDiff_euc2ProdToEuc4.continuous.comp (((continuous_const (y := R)).smul continuous_subtype_val).prodMk (continuous_const (y := (0 : Euc2))))
  have hBcont : Continuous B :=
    contDiff_euc2ProdToEuc4.continuous.comp ((continuous_const (y := (0 : Euc2))).prodMk ((continuous_const (y := R)).smul continuous_subtype_val))
  have hσ : Continuous σ := (continuous_const.add (L.continuous.comp hAcont)).subtype_mk _
  have hτ : Continuous τ := (continuous_const.add (N.continuous.comp hBcont)).subtype_mk _
  let U : Set M := e.source ∩ e ⁻¹' ph.target
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source ph.open_target
  let χ (m : M) := euc4ToEuc2Prod (R⁻¹ • ph.symm (e m))
  have hPhi : ContinuousOn (fun m : M => ph.symm (e m)) U :=
    ph.continuousOn_symm.comp (e.continuousOn.mono inter_subset_left) inter_subset_right
  have hPhiScale : ContinuousOn (fun m : M => R⁻¹ • ph.symm (e m)) U :=
    (continuousOn_const (c := R⁻¹)).smul hPhi
  have hχ : ContinuousOn χ U := contDiff_euc4ToEuc2Prod.continuous.comp_continuousOn hPhiScale
  have hχinj : InjOn χ U := by
    intro m hm n hn h
    have h1 := congrArg euc2ProdToEuc4 h
    change euc2ProdToEuc4 (euc4ToEuc2Prod (R⁻¹ • ph.symm (e m))) =
      euc2ProdToEuc4 (euc4ToEuc2Prod (R⁻¹ • ph.symm (e n))) at h1
    rw [euc2ProdToEuc4_euc4ToEuc2Prod,euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    exact e.injOn hm.1 hn.1 (ph.symm.injOn hm.2 hn.2 ((smul_right_injective _ (inv_ne_zero (ne_of_gt hR))) h1))
  let f₀ : C(ClosedD2,M) := ⟨fun u => C₁.disc.core (σ u), C₁.disc.core.continuous.comp hσ⟩
  let g₀ : C(ClosedD2,M) := ⟨fun v => C₂.disc.core (τ v), C₂.disc.core.continuous.comp hτ⟩
  have hf₀src (u : ClosedD2) : f₀ u ∈ e.source := by
    change C₁.disc.core (σ u) ∈ _
    rw [← hcp₁]
    exact (hA (A u) (hAc u) (hAp u)).1.2
  have hg₀src (v : ClosedD2) : g₀ v ∈ e.source := by
    change C₂.disc.core (τ v) ∈ _
    rw [← hcp₂]
    exact (hB (B v) (hBc v) (hBp v)).1.2
  have hef₀ (u : ClosedD2) : e (f₀ u) = ph (A u) := by
    change e (C₁.disc.core (σ u)) = _
    rw [← hcp₁]
    exact (hA (A u) (hAc u) (hAp u)).2.symm
  have heg₀ (v : ClosedD2) : e (g₀ v) = ph (B v) := by
    change e (C₂.disc.core (τ v)) = _
    rw [← hcp₂]
    exact (hB (B v) (hBc v) (hBp v)).2.symm
  have hf₀U (u : ClosedD2) : f₀ u ∈ U := ⟨hf₀src u, by
    change e (f₀ u) ∈ ph.target
    rw [hef₀]
    exact ph.map_source (hSource (hAc u))⟩
  have hg₀U (v : ClosedD2) : g₀ v ∈ U := ⟨hg₀src v, by
    change e (g₀ v) ∈ ph.target
    rw [heg₀]
    exact ph.map_source (hSource (hBc v))⟩
  have hfχ (u : ClosedD2) : χ (f₀ u) = (u.1,0) := by
    change euc4ToEuc2Prod (R⁻¹ • ph.symm (e (f₀ u))) = _
    rw [hef₀,ph.left_inv (hSource (hAc u))]
    have heq : R⁻¹ • A u = euc2ProdToEuc4 (u.1,0) := by
      ext j
      fin_cases j <;> simp [A, euc2ProdToEuc4, hR.ne']
    rw [heq,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hgχ (v : ClosedD2) : χ (g₀ v) = (0,v.1) := by
    change euc4ToEuc2Prod (R⁻¹ • ph.symm (e (g₀ v))) = _
    rw [heg₀,ph.left_inv (hSource (hBc v))]
    have heq : R⁻¹ • B v = euc2ProdToEuc4 (0,v.1) := by
      ext j
      fin_cases j <;> simp [B, euc2ProdToEuc4, hR.ne']
    rw [heq,euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨ε,hε,hStable⟩ := cdxUltra25_metric_crossing_stability f₀ g₀ hU
    (range_subset_iff.mpr hf₀U) (range_subset_iff.mpr hg₀U) χ hχ hχinj hfχ hgχ
  refine ⟨ε,hε,?_⟩
  intro f g hf hg
  let f' : C(ClosedD2,M) := ⟨fun u => f (σ u),f.continuous.comp hσ⟩
  let g' : C(ClosedD2,M) := ⟨fun v => g (τ v),g.continuous.comp hτ⟩
  obtain ⟨u,v,hit⟩ := hStable f' g' (fun u => hf (σ u)) (fun v => hg (τ v))
  exact ⟨σ u,τ v,(hA (A u) (hAc u) (hAp u)).1.1,(hB (B v) (hBc v) (hBp v)).1.1,hit⟩

/-- A true double point cannot be removed by a sufficiently small continuous
repair of the entire disk, since its two parameter neighborhoods can be
chosen disjoint. -/
theorem cdxUltra25_transverse_self_small_repair_hits
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (x y : ClosedD2) (hxy : x ≠ y)
    (hx : (x : Euc2) ∈ OpenD2) (hy : (y : Euc2) ∈ OpenD2)
    (hEq : C.disc.core x = C.disc.core y)
    (htr : IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1) :
    ∃ ε > 0, ∀ f : C(ClosedD2,M),
      (∀ u, dist (C.disc.core u) (f u) < ε) →
      ∃ u v, u ≠ v ∧ f u = f v := by
  have hn : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  obtain ⟨U,V,hU,hV,hxU,hyV,hDisj⟩ := t2_separation hn
  obtain ⟨ε,hε,hStable⟩ := cdxUltra25_transverse_caps_local_repair_hits C C x y
    (hU.inter Metric.isOpen_ball) (hV.inter Metric.isOpen_ball)
    inter_subset_right inter_subset_right ⟨hxU,hx⟩ ⟨hyV,hy⟩ hEq htr
  refine ⟨ε,hε,?_⟩
  intro f hf
  obtain ⟨u,v,hu,hv,hh⟩ := hStable f f hf hf
  exact ⟨u,v,fun huv => Set.disjoint_left.mp hDisj hu.1 (huv.symm ▸ hv.1),hh⟩

end ActualTransverse

section Sub25Repair

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

/-- If a fixed generic family exhibits a B-B collision, there is a
positive metric threshold below which NO simultaneous B-core repair
can produce all-Case-A, EVEN when it changes the separated cap witness
and leaves the old initial cap framings. This applies also to genuine
self-double-points. -/
theorem cdxUltra25_no_caseA_small_BB_repair
    (G : Extra05EGenericCapFamily
      (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u v : ClosedD2)
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true)
    (hne : (x,u) ≠ (y,v)) (hEq : (G.C x).disc.core u = (G.C y).disc.core v) :
    ∃ ε > 0, ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G' : Extra05EGenericCapFamily
        (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep'.hG_eq))
        (extra05E_sub25_initCap sep') P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep')),
      (∀ a (w : ClosedD2), a.2.1.isRight = true →
        dist ((G.C a).disc.core w) ((G'.C a).disc.core w) < ε) →
      ¬ ∃ Sel : Extra05EPunctureSelection G',
        ∀ z (w : Sel.P z), (Sel.partner z w).1.2.1.isRight = false := by
  have hEq' : discCoreMap4D (G.C x).disc u.1 = discCoreMap4D (G.C y).disc v.1 := by
    rw [discCoreMap4D_eq_core _ u,discCoreMap4D_eq_core _ v]
    exact hEq
  by_cases hxy : x = y
  · subst y
    have huv : u ≠ v := fun h => hne (Prod.ext rfl h)
    have ⟨hu,hv⟩ := G.hit_lt_rcol_self x u v huv hEq
    have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mp
      (G.self_tr x u v huv hEq)
    obtain ⟨ε,hε,hStable⟩ := cdxUltra25_transverse_self_small_repair_hits (G.C x) u v huv
      (mem_ball_zero_iff.mpr (hu.trans (G.hr_col x).2))
      (mem_ball_zero_iff.mpr (hv.trans (G.hr_col x).2)) hEq htr
    refine ⟨ε,hε,?_⟩
    intro sep' G' hClose hSel
    obtain ⟨a,b,hab,hHit⟩ := hStable (G'.C x).disc.core (fun w => hClose x w hx)
    exact hab (congrArg Prod.snd ((cdxUltra25_sub25_caseA_targets_iff G').mp hSel x x a b hx hx hHit))
  · have ⟨hu,hv⟩ := G.hit_lt_rcol_pair x y hxy u v hEq
    have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mp
      (G.pair_tr x y hxy u v hEq)
    obtain ⟨ε,hε,hStable⟩ := cdxUltra25_transverse_caps_local_repair_hits (G.C x) (G.C y) u v
      Metric.isOpen_ball Metric.isOpen_ball Subset.rfl Subset.rfl
      (mem_ball_zero_iff.mpr (hu.trans (G.hr_col x).2))
      (mem_ball_zero_iff.mpr (hv.trans (G.hr_col y).2)) hEq htr
    refine ⟨ε,hε,?_⟩
    intro sep' G' hClose hSel
    obtain ⟨a,b,_,_,hHit⟩ := hStable (G'.C x).disc.core (G'.C y).disc.core
      (fun w => hClose x w hx) (fun w => hClose y w hy)
    exact hxy (congrArg Prod.fst ((cdxUltra25_sub25_caseA_targets_iff G').mp hSel x y a b hx hy hHit))

end Sub25Repair

#print axioms cdxUltra25_robust_crossing_disks_intersect
#print axioms cdxUltra25_metric_crossing_stability
#print axioms cdxUltra25_transverse_caps_local_repair_hits
#print axioms cdxUltra25_transverse_self_small_repair_hits
#print axioms cdxUltra25_no_caseA_small_BB_repair

end Poincare4DModern.Core
