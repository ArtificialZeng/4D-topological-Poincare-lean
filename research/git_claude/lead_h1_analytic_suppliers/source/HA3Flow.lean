import HA2Statements

/-!
# HA3Flow — PROVED tools for `HA3Collar`: calculus along integral curves of `W U`, uniform
staying times, the injectivity kernel, and the two smooth product inclusions.
(The reduction is `HA3Collar.hcCompactLevelCollarsTarget_of_levelField`.)

One field `V` (`dρ(V) = 1` near `K`, tangent to the ends) gives all three maps:
`fflow = Φ^V`, `bflow (p,t) = Φ^V ((p,t), ρ(p,0) − ρ(p,t))`, `tflow (u,t) = Φ^V ((u,1−t), ρ(u,1) − ρ(u,1−t))`.
Injectivity of the two boundary collars needs NO inverse function theorem: if two collar points
agree, their base points lie on one flow line, on which `ρ` and the end clock have the same
values, and the clock is strictly monotone along the flow.
The field supplier itself (`ha_levelFieldTarget`) is NOT proved here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Calculus along integral curves -/

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Chain rule along an integral curve. -/
theorem ha_hasDerivAt_along {V : (w : W U) → TangentSpace nativeModel w} {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ V) (f : W U → ℝ) (t : ℝ)
    (hf : MDifferentiableAt nativeModel 𝓘(ℝ) f (γ t)) :
    HasDerivAt (f ∘ γ) (haD f (γ t) (V (γ t))) t := by
  have h1 : HasFDerivAt (f ∘ γ) (_ : ℝ →L[ℝ] ℝ) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hf.hasMFDerivAt.comp t (hγ t))
  have h := h1.hasDerivAt
  refine h.congr_deriv ?_
  change mfderiv nativeModel 𝓘(ℝ) f (γ t) ((1 : ℝ) • V (γ t)) = _
  rw [one_smul]; rfl

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- If `df(V) = r` along the part of an integral curve over `(−ε, ε)`, then `f` is affine there. -/
theorem ha_flow_affine {V : (w : W U) → TangentSpace nativeModel w} {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ V) (f : W U → ℝ) {A : Set (W U)} {ε r : ℝ}
    (hfd : ∀ w ∈ A, MDifferentiableAt nativeModel 𝓘(ℝ) f w)
    (hA : ∀ s ∈ Ioo (-ε) ε, γ s ∈ A) (hrate : ∀ w ∈ A, haD f w (V w) = r) :
    ∀ s ∈ Ioo (-ε) ε, f (γ s) = f (γ 0) + r * s := by
  intro s hs
  have hε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hd : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt (fun τ => f (γ τ) - r * τ) 0 τ := by
    intro τ hτ
    have h1 := ha_hasDerivAt_along hγ f τ (hfd _ (hA τ hτ))
    rw [hrate _ (hA τ hτ)] at h1
    have h2 : HasDerivAt (fun τ => f (γ τ) - r * τ) (r - r * 1) τ :=
      h1.sub ((hasDerivAt_id' τ).const_mul r)
    exact h2.congr_deriv (by ring)
  have hconst := IsOpen.is_const_of_deriv_eq_zero (f := fun τ => f (γ τ) - r * τ) isOpen_Ioo
    isPreconnected_Ioo (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hd τ hτ).deriv) hs hε
  simp only [mul_zero, sub_zero] at hconst
  linarith

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- If `df(V) > 0` along the part of an integral curve over `(−ε, ε)`, `f` strictly increases. -/
theorem ha_flow_strictMono {V : (w : W U) → TangentSpace nativeModel w} {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ V) (f : W U → ℝ) {A : Set (W U)} {ε : ℝ}
    (hfd : ∀ w ∈ A, MDifferentiableAt nativeModel 𝓘(ℝ) f w)
    (hA : ∀ s ∈ Ioo (-ε) ε, γ s ∈ A) (hpos : ∀ w ∈ A, 0 < haD f w (V w)) :
    StrictMonoOn (fun s => f (γ s)) (Ioo (-ε) ε) := by
  have hd : ∀ τ ∈ Ioo (-ε) ε, HasDerivAt (fun τ => f (γ τ)) (haD f (γ τ) (V (γ τ))) τ :=
    fun τ hτ => ha_hasDerivAt_along hγ f τ (hfd _ (hA τ hτ))
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun τ hτ => (hd τ hτ).continuousAt.continuousWithinAt)
  intro τ hτ
  rw [interior_Ioo] at hτ
  rw [(hd τ hτ).deriv]
  exact hpos _ (hA τ hτ)

/-! ## Topology: staying in a neighbourhood for a uniform time -/

/-- A map with `F (w, 0) = w`, continuous near `K × {0}`, keeps a neighbourhood of the compact
set `K` inside a given open `A ⊇ K` for a uniform time. -/
theorem ha_stay {M : Type*} [TopologicalSpace M] {F : M × ℝ → M} {R0 : Set M} {ε0 : ℝ}
    (hR0 : IsOpen R0) (hF : ContinuousOn F (R0 ×ˢ Ioo (-ε0) ε0)) (h0 : ∀ w, F (w, 0) = w)
    (hε0 : 0 < ε0) {K A : Set M} (hK : IsCompact K) (hKR : K ⊆ R0) (hA : IsOpen A)
    (hKA : K ⊆ A) :
    ∃ R, IsOpen R ∧ K ⊆ R ∧ R ⊆ R0 ∧ ∃ ε, 0 < ε ∧ ε ≤ ε0 ∧
      ∀ w ∈ R, ∀ s ∈ Ioo (-ε) ε, F (w, s) ∈ A := by
  have hT : IsOpen ((R0 ×ˢ Ioo (-ε0) ε0) ∩ F ⁻¹' A) :=
    hF.isOpen_inter_preimage (hR0.prod isOpen_Ioo) hA
  have hsub : K ×ˢ ({0} : Set ℝ) ⊆ (R0 ×ˢ Ioo (-ε0) ε0) ∩ F ⁻¹' A := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    exact ⟨⟨hKR hw, by constructor <;> linarith⟩, by
      change F (w, 0) ∈ A
      rw [h0]; exact hKA hw⟩
  obtain ⟨u, v, hu, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hT hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  refine ⟨u ∩ R0, hu.inter hR0, fun w hw => ⟨hKu hw, hKR hw⟩, inter_subset_right,
    min δ ε0, lt_min hδ hε0, min_le_right _ _, ?_⟩
  intro w hw s hs
  have hsv : s ∈ v := hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left δ ε0], by linarith [hs.2, min_le_left δ ε0]⟩)
  exact (huv (mk_mem_prod hw.1 hsv)).2

/-- The injectivity kernel of the boundary collars: two points whose time shifts agree, the shifts
being the differences `q − ρ` of a strictly monotone clock `q` and the level function `ρ`. -/
theorem ha_collar_inj_kernel {M : Type*} {F : M × ℝ → M} (h0 : ∀ w, F (w, 0) = w)
    (hgrp : ∀ w s t, F (w, t + s) = F (F (w, s), t)) (ρ q : M → ℝ) {D : Set M} {ε : ℝ}
    (hρ : ∀ w ∈ D, ∀ s ∈ Ioo (-ε) ε, ρ (F (w, s)) = ρ w + s)
    (hq : ∀ w ∈ D, StrictMonoOn (fun s => q (F (w, s))) (Ioo (-ε) ε))
    {w w' : M} (hw : w ∈ D) {a a' : ℝ} (ha : |a| < ε / 2) (ha' : |a'| < ε / 2)
    (hqa : q w = ρ w + a) (hqa' : q w' = ρ w' + a') (heq : F (w, a) = F (w', a')) : w = w' := by
  have ha1 := abs_lt.mp ha
  have ha2 := abs_lt.mp ha'
  have hδ : -a' + a ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have h0' : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hw' : w' = F (w, -a' + a) := by
    have h1 : F (w', -a' + a') = F (F (w', a'), -a') := hgrp w' a' (-a')
    rw [neg_add_cancel, h0, ← heq, ← hgrp w a (-a')] at h1
    exact h1
  have hρw' : ρ w' = ρ w + (-a' + a) := by rw [hw']; exact hρ w hw _ hδ
  have hqq : q (F (w, -a' + a)) = q (F (w, 0)) := by
    rw [← hw', h0, hqa, hqa', hρw']; ring
  have hz : -a' + a = 0 := (hq w hw).injOn hδ h0' hqq
  rw [hw', hz, h0]

/-! ## The two product inclusions `P × [0, 1/2) → W U` and `U × [0, 1] → W U` -/

variable (U) in
/-- `(p, t) ↦ (p, t)`, height clamped to `[0, 1/2]`. -/
def haIb (q : P × ℝ) : W U :=
  ⟨(q.1, ⟨max 0 (min (1 / 2) q.2),
      ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans (by norm_num))⟩⟩),
    Or.inl (Subtype.mk_lt_mk.mpr
      (max_lt zero_lt_one (lt_of_le_of_lt (min_le_left _ _) (by norm_num))))⟩

variable (U) in
/-- `(u, t) ↦ (u, 1 − t)`, height clamped to `[0, 1]`. -/
def haIt (q : U × ℝ) : W U :=
  ⟨(q.1.val, ⟨max 0 (min 1 (1 - q.2)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩),
    Or.inr q.1.2⟩

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haIb_zero (p : P) : haIb U (p, 0) = bottom (U : Set P) p := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change max 0 (min (1 / 2) (0 : ℝ)) = 0
  norm_num

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haHeight_haIb (q : P × ℝ) (h0 : 0 ≤ q.2) (h1 : q.2 ≤ 1 / 2) :
    haHeight U (haIb U q) = q.2 := by
  change max 0 (min (1 / 2) q.2) = q.2
  rw [min_eq_right h1, max_eq_right h0]

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haIt_zero (u : U) : haIt U (u, 0) = top (U : Set P) u := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change max 0 (min 1 (1 - (0 : ℝ))) = 1
  norm_num

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haHeight_haIt (q : U × ℝ) (h0 : 0 ≤ q.2) (h1 : q.2 ≤ 1) :
    haHeight U (haIt U q) = 1 - q.2 := by
  change max 0 (min 1 (1 - q.2)) = 1 - q.2
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haIb_continuous : Continuous (haIb U) :=
  Continuous.subtype_mk (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)) _

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ha_range_bottom : range (bottom (U : Set P)) = {w | haHeight U w = 0} := by
  ext w
  constructor
  · rintro ⟨p, rfl⟩; rfl
  · intro hw
    exact ⟨haPi U w, Subtype.ext (Prod.ext rfl (Subtype.ext hw.symm))⟩

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ha_range_top : range (top (U : Set P)) = {w | haHeight U w = 1} := by
  ext w
  constructor
  · rintro ⟨p, rfl⟩; rfl
  · intro hw
    have hw' : w.val.2 = 1 := Subtype.ext hw
    have hU : w.val.1 ∈ U := w.2.resolve_left (by rw [hw']; exact lt_irrefl _)
    exact ⟨⟨w.val.1, hU⟩, Subtype.ext (Prod.ext rfl hw'.symm)⟩

variable (U) in
/-- Vertical translation towards the bottom from the top side: `(x, h) ↦ (x, h − |t|)`. -/
def haTd (x : W U × ℝ) : W U :=
  ⟨(haPi U x.1, ⟨max 0 (min 1 (haHeight U x.1 - |x.2|)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩), by
    by_cases h : haHeight U x.1 - |x.2| < 1
    · exact Or.inl (Subtype.mk_lt_mk.mpr (max_lt zero_lt_one (min_lt_of_right_lt h)))
    · refine Or.inr (x.1.2.resolve_left fun hlt => h ?_)
      have h1 : haHeight U x.1 < 1 := Subtype.coe_lt_coe.mpr hlt
      linarith [abs_nonneg x.2]⟩

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haTd_continuous : Continuous (haTd U) := by
  have hπ : Continuous (haPi U) := continuous_fst.comp continuous_subtype_val
  have hh : Continuous (haHeight U) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  exact Continuous.subtype_mk ((hπ.comp continuous_fst).prodMk (Continuous.subtype_mk
    (continuous_const.max (continuous_const.min
      ((hh.comp continuous_fst).sub (continuous_abs.comp continuous_snd)))) _)) _

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haTd_top (u : U) {t : ℝ} (ht : 0 ≤ t) : haTd U (top (U : Set P) u, t) = haIt U (u, t) := by
  refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
  change max 0 (min 1 (haHeight U (top (U : Set P) u) - |t|)) = max 0 (min 1 (1 - t))
  rw [abs_of_nonneg ht]; rfl

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haIb_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ (haIb U)
    (univ ×ˢ Ico 0 (1 / 2)) := by
  intro q hq
  let e := openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨bottom (U : Set P) q.1⟩
  let j : P × ℝ → P × unitInterval := fun q => (q.1, projIcc 0 1 zero_le_one q.2)
  have hj : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ j
      (univ ×ˢ Ico 0 (1 / 2)) :=
    contMDiffOn_fst.prodMk ((contMDiffOn_projIcc (x := (0:ℝ)) (y := 1)).comp contMDiffOn_snd
      (fun q hq => ⟨hq.2.1, hq.2.2.le.trans (by norm_num)⟩))
  have hval : ∀ q ∈ (univ : Set P) ×ˢ Ico (0:ℝ) (1 / 2), (haIb U q).val = j q := by
    intro q hq
    refine Prod.ext rfl (Subtype.ext ?_)
    change max 0 (min (1 / 2) q.2) = max 0 (min 1 q.2)
    rw [min_eq_right hq.2.2.le, min_eq_right (hq.2.2.le.trans (by norm_num))]
  have hmaps : MapsTo j (univ ×ˢ Ico 0 (1 / 2)) e.target := by
    intro q hq
    rw [openSubtypePartialDiffeomorph_target, ← hval q hq]
    exact (haIb U q).2
  have hcomp := e.contMDiffOn_invFun.comp hj hmaps
  refine (hcomp.congr ?_) q hq
  intro q hq
  apply Subtype.ext
  rw [hval q hq]
  exact (e.right_inv' (hmaps hq)).symm

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem haIt_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ (haIt U)
    (univ ×ˢ Icc 0 1) := by
  intro q hq
  let e := openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨top (U : Set P) q.1⟩
  let j : U × ℝ → P × unitInterval := fun q => (q.1.val, projIcc 0 1 zero_le_one (1 - q.2))
  have hj : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ j (univ ×ˢ Icc 0 1) :=
    ((contMDiff_subtype_val (U := U)).comp contMDiff_fst).contMDiffOn.prodMk
      ((contMDiffOn_projIcc (x := (0:ℝ)) (y := 1)).comp
        (contMDiff_const.sub contMDiff_snd).contMDiffOn
        (fun q hq => ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩))
  have hval : ∀ q : U × ℝ, (haIt U q).val = j q := fun q => rfl
  have hmaps : MapsTo j (univ ×ˢ Icc 0 1) e.target := by
    intro q _
    rw [openSubtypePartialDiffeomorph_target, ← hval q]
    exact (haIt U q).2
  have hcomp := e.contMDiffOn_invFun.comp hj hmaps
  refine (hcomp.congr ?_) q hq
  intro q hq
  apply Subtype.ext
  rw [hval q]
  exact (e.right_inv' (hmaps hq)).symm

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The top clock is differentiable over `U`. -/
theorem haQt_mdifferentiableAt {X : Set (W U)} (N : NeatFrontier U X) (w : W U)
    (hw : haPi U w ∈ U) : MDifferentiableAt nativeModel 𝓘(ℝ) (haQt N) w := by
  let e := openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨⟨haPi U w, hw⟩⟩
  have hO : IsOpen {y : W U | haPi U y ∈ U} := U.isOpen.preimage haPi_smooth.continuous
  have hmaps : MapsTo (haPi U) {y : W U | haPi U y ∈ U} e.target := by
    intro y hy
    rw [openSubtypePartialDiffeomorph_target]; exact hy
  have hg : ContMDiffOn nativeModel 𝓘(ℝ) ∞
      (fun y : W U => N.ρ (top (U : Set P) (e.invFun (haPi U y)))) {y : W U | haPi U y ∈ U} :=
    (N.smooth.comp ha_top_smooth).comp_contMDiffOn
      (e.contMDiffOn_invFun.comp haPi_smooth.contMDiffOn hmaps)
  have hcongr : ∀ y ∈ {y : W U | haPi U y ∈ U},
      haQt N y = N.ρ (top (U : Set P) (e.invFun (haPi U y))) := by
    intro y hy
    have he : e.invFun (haPi U y) = ⟨haPi U y, hy⟩ := Subtype.ext (e.right_inv' (hmaps hy))
    rw [he]
    exact dite_eq_left hy
  exact ((hg.congr hcongr).contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp)

end Poincare4D.H1.Handle
