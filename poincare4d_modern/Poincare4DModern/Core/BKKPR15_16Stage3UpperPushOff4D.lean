import Poincare4DModern.Core.BKKPR15_16Stage3ReversedWhitney4D

/-! The actual upper-side Fig. 15.9 operation, obtained from the verified
lower-side operation on a reflected rebase of the same Whitney lens.
An arbitrary smooth probe branch can be pushed off the Whitney disc
onto the upper stationary sheet. This is an ambient local move; the
separate task of patching an entire immersed sphere remains. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma stage3_sign_congr_right
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β β' : Euc 2 → M} {x y : Euc 2}
    (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y =
      manifoldTransverseSign4D orient α β' x y := by
  unfold manifoldTransverseSign4D
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  rw [(hβ.fun_comp (chartAt Euc4 (α x))).fderiv_eq]

/-- The genuine Fig. 15.9 push-off toward the upper sheet G instead of
the lower sheet F. The two new crossings on G have opposite nonzero
sign, and the moved local branch misses the entire original Whitney
core. All support is within the original Whitney framing. In the
formula for the target sheet the coordinates are ordered `(s,t)`,
as for the lower-side move. -/
theorem exists_fig15_9_upper_diffeo_on_whitney_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hG_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 1| ≤ 1 + W.r_top / 8 → |q 0| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetG q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) :
    let f_G : Euc 2 → M := fun p => Φ_col (parabSheetG (WithLp.toLp 2 ![p 1,p 0]))
    ∃ (τ r_u : ℝ) (Ψ_q : M ≃ₜ M) (K_supp : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < τ ∧ τ < W.r_top ∧ 0 < r_u ∧ r_u ≤ r_u0 ∧
      ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Ψ_q.symm ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q (r_u / 2) ∧ u_neg ∈ Metric.ball u_q (r_u / 2) ∧ u_pos ≠ u_neg ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧ |q_pos 1| < τ / 16 ∧ |q_neg 1| < τ / 16 ∧ q_pos ≠ q_neg ∧
      Ψ_q (f_S u_pos) = f_G q_pos ∧ Ψ_q (f_S u_neg) = f_G q_neg ∧
      Ψ_q (f_S u_pos) ∈ K_supp ∧ Ψ_q (f_S u_neg) ∈ K_supp ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) f_G u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) f_G u_pos q_pos =
        -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) f_G u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + τ / 8 → |q 1| ≤ τ / 8 →
        Ψ_q (f_S u) = f_G q → Ψ_q (f_S u) ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  let R := stage3WhitneyReflect2
  have hInv : Function.Involutive R := stage3WhitneyReflect2_involutive
  let Φ' := W.Ψ_W ∘ stage3WhitneyReflect4
  let f_G : Euc 2 → M := fun p => Φ_col (parabSheetG (WithLp.toLp 2 ![p 1,p 0]))
  obtain ⟨ρ',W',hρ'0,hρ'1,hΦ'inj,hΨ',hcore',htop,himage,hF',hG'⟩ :=
    W.exists_rebased_upper_as_lower hρc0 hΦ_inj
  have hc (p : Euc 2) : W'.wCore p = W.wCore (R p) := congrFun hcore' p
  have htop_pos := W'.hrtop_pos
  let Z' := R '' Z_W
  have hZ'fin : Z'.Finite := hZ_fin.image R
  have hpq' : R p_q ∈ parabLensInt2D := stage3WhitneyReflect2_int hpq
  have hpq'Z : R p_q ∉ Z' := by
    rintro ⟨p,hp,he⟩
    exact hpq_Z (hInv.injective he ▸ hp)
  have hcq : W'.wCore (R p_q) = W.wCore p_q := by rw [hc,hInv]
  have hpq'nodp : ∀ p ∈ parabLens2D, p ≠ R p_q → W'.wCore p ≠ W'.wCore (R p_q) := by
    intro p hp hn he
    rw [hc,hcq] at he
    have hn' : R p ≠ p_q := fun e => hn (by rw [← hInv p,e])
    exact hpq_nodp (R p) (stage3WhitneyReflect2_lens hp) hn' he
  have htr' : IsManifoldTransverseAt 4 W'.wCore f_S (R p_q) u_q := by
    rw [hcore']
    intro he
    change W.wCore (R (R p_q)) = f_S u_q at he
    rw [hInv] at he
    have hc_sm : ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ W.wCore p_q := by
      let z : Euc4 := WithLp.toLp 2 ![(0:ℝ),p_q 0,p_q 1,0]
      have hz : z ∈ parabLens4D := ⟨rfl,rfl,parabLensInt2D_subset_parabLens2D hpq⟩
      have hemb : ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4)) := by
        have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun i : Fin 4 =>
            (![(0:ℝ),p 0,p 1,0] : Fin 4 → ℝ) i) := by
          rw [contDiff_pi]; intro i; fin_cases i
          · exact contDiff_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
          · exact contDiff_const
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
      exact (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening W.hrW_pos _ hz))).comp p_q hemb.contMDiff.contMDiffAt
    let e := chartAt Euc4 (W.wCore p_q)
    have he_sm : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ e (W.wCore p_q) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
        (I := 𝓘(ℝ,Euc4)) (n := ∞) _) (mem_chart_source _ _)
    have hd : DifferentiableAt ℝ (e ∘ W.wCore) p_q :=
      (contMDiffAt_iff_contDiffAt.mp (he_sm.comp p_q hc_sm)).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (e ∘ W.wCore) (R (R p_q)) := by rwa [hInv]
    have hfd := (hd'.hasFDerivAt.comp (R p_q) stage3WhitneyReflect2.hasFDerivAt).fderiv
    change fderiv ℝ ((e ∘ W.wCore) ∘ R) (R p_q) =
      (fderiv ℝ (e ∘ W.wCore) (R (R p_q))).comp R at hfd
    rw [hInv] at hfd
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (W.wCore (R (R p_q))) ∘ (W.wCore ∘ R)) (R p_q)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (W.wCore (R (R p_q))) ∘ f_S) u_q).toLinearMap = ⊤
    rw [hInv]
    change LinearMap.range (fderiv ℝ ((e ∘ W.wCore) ∘ R) (R p_q)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ f_S) u_q).toLinearMap = ⊤
    rw [hfd,ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hInv.surjective)]
    exact htr he
  have hmemZ (p : Euc 2) (hp : R p ∈ Z_W) : p ∈ Z' := ⟨R p,hp,hInv p⟩
  have heqF (q : Euc 2) (h0 : |q 0| ≤ 1 + W'.r_top/8) (h1 : |q 1| ≤ W'.r_top/8) :
      Φ' (parabSheetF q) = f_G q := by
    have hq : q = WithLp.toLp 2 ![q 0,q 1] := by ext i; fin_cases i <;> rfl
    change (W.Ψ_W ∘ stage3WhitneyReflect4) (parabSheetF q) =
      Φ_col (parabSheetG (WithLp.toLp 2 ![q 1,q 0]))
    rw [← hF' (q 0) (q 1) h0 h1,← hq]
  have hGavoid' : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2,
      |q 0| ≤ 1 + W'.r_top/8 → |q 1| ≤ W'.r_top/8 →
      W'.wCore p = Φ' (parabSheetF q) → p ∈ Z' := by
    intro p hp q h0 h1 he
    apply hmemZ
    rw [hc,heqF q h0 h1] at he
    exact hG_disj_W (R p) (stage3WhitneyReflect2_int hp)
      (WithLp.toLp 2 ![q 1,q 0])
      (by change |q 0| ≤ 1+W.r_top/8; linarith)
      (by change |q 1| ≤ W.r_top/8; linarith) he
  have hKavoid' : ∀ p ∈ parabLens2D, W'.wCore p ∈ K_avoid → p ∈ Z' := by
    intro p hp hm
    apply hmemZ
    exact hK_disj_W (R p) (stage3WhitneyReflect2_lens hp) (hc p ▸ hm)
  have hUcov' : ∀ p ∈ parabLens2D, p ∉ Z' → W'.wCore p ∈ U_nbhd := by
    intro p hp hn
    rw [hc]
    exact hU_cov_W (R p) (stage3WhitneyReflect2_lens hp) (fun hm => hn (hmemZ p hm))
  obtain ⟨r_u,Ψ_q,K_supp,u_pos,u_neg,q_pos,q_neg,hru,hru_le,hΨsm,hΨinv,hKc,hKU,hKavoid,
    hKW,hfix,hhalf,hoff,hup,hun,hune,hq0p,hq0n,hq1p,hq1n,hqne,hqep,hqen,hKp,hKn,hsign,hsignopp,huniq⟩ :=
    exists_fig15_9_diffeo_on_whitney_4d W' hρ'0 hρ'1 hΦ'inj orient hpq' hpq'nodp hfS_sm
      (hcq.trans hEq) htr' hZ'fin hpq'Z hK_cl
      hKavoid' hGavoid' hU_open hUcov' hru0
  have hKW' : K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := hKW.trans himage
  have hGev (q : Euc 2) (hq0 : |q 0| < 1) (hq1 : |q 1| < W'.r_top / 16) :
      (Φ' ∘ parabSheetF) =ᶠ[𝓝 q] f_G := by
    let U : Set (Euc 2) := {p | |p 0| < 1+W'.r_top/8 ∧ |p 1| < W'.r_top/8}
    have hU : IsOpen U := (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs)
      continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs) continuous_const)
    have hqU : q ∈ U := ⟨by linarith,by linarith⟩
    exact Filter.eventually_of_mem (hU.mem_nhds hqU) (fun p hp => heqF p hp.1.le hp.2.le)
  have hpev := hGev q_pos hq0p hq1p
  have hnev := hGev q_neg hq0n hq1n
  rw [stage3_sign_congr_right orient hpev] at hsign
  rw [stage3_sign_congr_right orient hpev,stage3_sign_congr_right orient hnev] at hsignopp
  refine ⟨W'.r_top,r_u,Ψ_q,K_supp,u_pos,u_neg,q_pos,q_neg,htop_pos,htop,hru,hru_le,hΨsm,hΨinv,
    hKc,hKU,hKavoid,hKW',hfix,hhalf,?_,hup,hun,hune,hq0p,hq0n,hq1p,hq1n,hqne,
    hqep.trans hpev.eq_of_nhds,hqen.trans hnev.eq_of_nhds,hKp,hKn,hsign,hsignopp,?_⟩
  · intro u hu p hp he
    apply hoff u hu (R p) (stage3WhitneyReflect2_lens hp)
    rw [hc,hInv]; exact he
  · intro u hu q hq0 hq1 he hmem
    exact huniq u hu q hq0 hq1 (he.trans (heqF q hq0 hq1).symm) hmem

#print axioms exists_fig15_9_upper_diffeo_on_whitney_4d

end Poincare4DModern.Core
