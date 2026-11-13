import PCSSmoothRegularity

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff NNReal
namespace Poincare4D.ParentCollarLead

/-- Smooth dependence of a continuous scalar fixed point of a smooth contraction. -/
theorem cda_scalar_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ → ℝ} {r : E → ℝ} {a : E} {K : ℝ≥0}
    (hc : ContDiffAt ℝ ∞ (Function.uncurry φ) (a, r a))
    (hr : ContinuousAt r a) (heq : ∀ᶠ z in 𝓝 a, φ z (r z) = r z)
    (hfix : φ a (r a) = r a) (hlip : LipschitzWith K (φ a)) (hK : (K : ℝ) < 1) :
    ContDiffAt ℝ ∞ r a := by
  let H : E × ℝ → ℝ := fun u => u.2 - φ u.1 u.2
  have hH : ContDiffAt ℝ ∞ H (a, r a) := contDiffAt_snd.sub hc
  have hφ : ContDiffAt ℝ ∞ (φ a) (r a) := hc.comp (r a) (contDiffAt_const.prodMk contDiffAt_id)
  have hdφ := (hφ.differentiableAt (by simp)).hasDerivAt
  have hb : |deriv (φ a) (r a)| < 1 :=
    lt_of_le_of_lt (by simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hlip) hK
  let A := fderiv ℝ H (a, r a) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hdH := (hH.differentiableAt (by simp)).hasFDerivAt
  have hpart : HasDerivAt (fun t : ℝ => H (a,t)) (A 1) (r a) := by
    exact hdH.comp_hasDerivAt (r a) ((hasDerivAt_const (r a) a).prodMk (hasDerivAt_id (r a)))
  have hA1 : A 1 = 1 - deriv (φ a) (r a) :=
    hpart.unique ((hasDerivAt_id (r a)).sub hdφ)
  have hne : A 1 ≠ 0 := by rw [hA1]; have := (abs_lt.mp hb).2; linarith
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro t ht
    have ht' : t * A 1 = 0 := by
      change t • A 1 = 0
      rw [← map_smul]
      simpa only [smul_eq_mul,mul_one] using ht
    exact (mul_eq_zero.mp ht').resolve_right hne
  let e := (LinearMap.linearEquivOfInjective (A : ℝ →ₗ[ℝ] ℝ) hinj rfl).toContinuousLinearEquiv
  have hAi : A.IsInvertible := ⟨e, by ext t; rfl⟩
  let ψ := hH.implicitFunction (by simp) hAi
  have hs : ContDiffAt ℝ ∞ ψ a := hH.contDiffAt_implicitFunction (by simp) hAi
  have hiff := hH.eventually_apply_eq_iff_implicitFunction (by simp) hAi
  have hpair : Tendsto (fun z => (z,r z)) (𝓝 a) (𝓝 (a,r a)) := continuousAt_id.prodMk hr
  have hev : r =ᶠ[𝓝 a] ψ := by
    filter_upwards [hpair hiff,heq] with z hz he
    have he0 : H (z,r z) = H (a,r a) := by simp only [H,he,hfix,sub_self]
    exact ((hz.mp he0) : ψ z = r z).symm
  exact hs.congr_of_eventuallyEq hev

/-- The depth used by the fixed-point map, smoothly dependent on all variables. -/
theorem cda_depth_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (negative : Bool) {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ) (hl : IsProfile lam δ L κ)
    {F : E → ℝ × ℝ × ℝ × ℝ} {R : E → ℝ} {a : E}
    (hF : ContDiffAt ℝ ∞ F a) (hR : ContDiffAt ℝ ∞ R a)
    (hp : 0 < regDepth lam (F a).1 ⟨R a,imOf negative (F a).2⟩) :
    ContDiffAt ℝ ∞ (fun z => regDepth lam (F z).1 ⟨R z,imOf negative (F z).2⟩) a := by
  have hm := ThreeStageSmoothAtlas.cda_complexMk hR (cda_imOf negative hF.snd)
  have hn := (cda_profile_norm hδ hl _).comp a hm
  exact ((hF.fst.pow 2).add (hn.pow 2)).sqrt (ne_of_gt (Real.sqrt_pos.1 hp))

 theorem cda_phi (negative : Bool) {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hl : IsProfile lam δ L κ) {z : ℝ × ℝ × ℝ × ℝ} {r : ℝ}
    (hp : 0 < regDepth lam z.1 ⟨r,imOf negative z.2⟩) :
    ContDiffAt ℝ ∞ (Function.uncurry (phi negative lam)) (z,r) := by
  have hd := cda_depth_comp negative hδ hl (F := Prod.fst) (R := Prod.snd) (a := (z,r)) contDiffAt_fst contDiffAt_snd hp
  exact Complex.reCLM.contDiff.contDiffAt.comp _
    ((cda_cornerInv_comp negative hd (contDiffAt_snd.comp _ contDiffAt_fst) hp.ne').snd)

 theorem cda_rStar (negative : Bool) {lam : ℝ → ℝ} {δ L κ h : ℝ}
    (hδ : 0 < δ) (hl : IsProfile lam δ L κ) (hL : 0 ≤ L) (hK : L * (1 + 16 * h) < 1)
    {z : ℝ × ℝ × ℝ × ℝ} (hz : z ∈ tSlab negative h)
    (hp : 0 < regDepth lam z.1 ⟨rStar negative lam z,imOf negative z.2⟩) :
    ContDiffAt ℝ ∞ (rStar negative lam) z := by
  have hlam := hl.2.2.2.1
  have hnonneg : 0 ≤ L * (1 + 16 * h) := by have := abs_nonneg (imOf negative z.2); dsimp [tSlab] at hz; nlinarith
  have hlip : LipschitzWith (Real.toNNReal (L * (1 + 16 * h))) (phi negative lam z) :=
    LipschitzWith.of_dist_le_mul fun r r' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hnonneg]
      exact phi_lip negative lam hL hlam hz.le r r'
  apply cda_scalar_fixedPoint (cda_phi negative hδ hl hp)
    ((rStar_continuousOn negative lam hl.1.continuous hL hK hlam).continuousAt
      ((isOpen_tSlab negative h).mem_nhds hz))
    _ (rStar_spec negative lam hL hK hlam hz.le) hlip
    (by simpa only [Real.coe_toNNReal _ hnonneg] using hK)
  filter_upwards [(isOpen_tSlab negative h).mem_nhds hz] with z hz
  exact rStar_spec negative lam hL hK hlam hz.le

end Poincare4D.ParentCollarLead
