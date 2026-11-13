import HA2Statements

/-!
# HA3Collar — PROVED: the level-field supplier gives the compact level collars

`hcCompactLevelCollarsTarget_of_levelField : ha_levelFieldTarget U → hcCompactLevelCollarsTarget U`.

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

/-! ## The reduction -/

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ha_mem_interiorStratum {w : W U} (h0 : haHeight U w ≠ 0) (h1 : haHeight U w ≠ 1) :
    w ∈ interiorStratum U := by
  change w ∈ (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
  rw [ha_range_bottom, ha_range_top]
  exact fun h => h.elim h0 h1

/-- **PROVED.** A level field gives the compact level collars (supplier 1 of HA0a). -/
theorem hcCompactLevelCollarsTarget_of_levelField (h : ha_levelFieldTarget U) :
    hcCompactLevelCollarsTarget U := by
  intro X N K hK hKlevel
  obtain ⟨D⟩ := h X N K hK hKlevel
  obtain ⟨R0, hR0, hKR0, ε0, hε0, F, hF, hF0, hstrata, hcurve, hgrp⟩ :=
    hc_uniform_capped_flow D.V D.smooth D.tangent D.compact K hK
  have hFc : ContinuousOn F (R0 ×ˢ Ioo (-ε0) ε0) := hF.continuousOn
  have hρd : ∀ w : W U, MDifferentiableAt nativeModel 𝓘(ℝ) N.ρ w :=
    fun w => N.smooth.mdifferentiableAt (by simp)
  have hcb : IsClosed (range (bottom (U : Set P))) := by
    rw [ha_range_bottom]
    exact isClosed_eq haHeight_smooth.continuous continuous_const
  have hct : IsClosed (range (top (U : Set P))) := by
    rw [ha_range_top]
    exact isClosed_eq haHeight_smooth.continuous continuous_const
  have hKb : IsCompact (K ∩ range (bottom (U : Set P))) := hK.inter_right hcb
  have hKt : IsCompact (K ∩ range (top (U : Set P))) := hK.inter_right hct
  -- uniform staying times
  obtain ⟨R1, hR1, hKR1, hR10, ε1, hε1, hε10, hst1⟩ :=
    ha_stay hR0 hFc hF0 hε0 hK hKR0 D.N0_open D.K_sub
  obtain ⟨R2, hR2, hKR2, -, ε2, hε2, -, hst2⟩ :=
    ha_stay hR0 hFc hF0 hε0 hKb (inter_subset_left.trans hKR0) (D.Nb_open.inter D.N0_open)
      (fun w hw => ⟨D.Kb_sub hw, D.K_sub hw.1⟩)
  obtain ⟨R3, hR3, hKR3, -, ε3, hε3, -, hst3⟩ :=
    ha_stay hR0 hFc hF0 hε0 hKt (inter_subset_left.trans hKR0) (D.Nt_open.inter D.N0_open)
      (fun w hw => ⟨D.Kt_sub hw, D.K_sub hw.1⟩)
  -- the level law wherever the flow stays in `N0`
  have hlevel : ∀ (A : Set (W U)) (e : ℝ), (∀ w ∈ A, ∀ s ∈ Ioo (-e) e, F (w, s) ∈ D.N0) →
      ∀ w ∈ A, ∀ s ∈ Ioo (-e) e, N.ρ (F (w, s)) = N.ρ w + s := by
    intro A e hA w hw s hs
    have := ha_flow_affine (hcurve w) N.ρ (A := D.N0) (ε := e) (r := 1) (fun y _ => hρd y)
      (hA w hw) D.rate s hs
    simpa [hF0] using this
  have hlevel1 := hlevel R1 ε1 hst1
  have hlevel2 := hlevel R2 ε2 (fun w hw s hs => (hst2 w hw s hs).2)
  have hlevel3 := hlevel R3 ε3 (fun w hw s hs => (hst3 w hw s hs).2)
  have hQb : ContMDiff nativeModel 𝓘(ℝ) ∞ (haQb N) :=
    N.smooth.comp (ha_bottom_smooth.comp haPi_smooth)
  have hmono2 : ∀ w ∈ R2, StrictMonoOn (fun s => haQb N (F (w, s))) (Ioo (-ε2) ε2) :=
    fun w hw => ha_flow_strictMono (hcurve w) (haQb N) (A := D.Nb)
      (fun y _ => hQb.mdifferentiableAt (by simp)) (fun s hs => (hst2 w hw s hs).1) D.b_clock
  have hmono3 : ∀ w ∈ R3, StrictMonoOn (fun s => haQt N (F (w, s))) (Ioo (-ε3) ε3) :=
    fun w hw => ha_flow_strictMono (hcurve w) (haQt N) (A := D.Nt)
      (fun y hy => haQt_mdifferentiableAt N y (D.t_inU y hy))
      (fun s hs => (hst3 w hw s hs).1) D.t_clock
  set η0 : ℝ := min ε1 (min (ε2 / 2) (ε3 / 2)) with hη0
  have hη0pos : 0 < η0 := lt_min hε1 (lt_min (half_pos hε2) (half_pos hε3))
  have hη01 : η0 ≤ ε1 := min_le_left _ _
  have hη02 : η0 ≤ ε2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη03 : η0 ≤ ε3 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  -- product neighbourhoods of the two ends
  have hbd : Continuous (fun x : W U × ℝ => haIb U (haPi U x.1, haHeight U x.1 + x.2)) :=
    haIb_continuous.comp ((haPi_smooth.continuous.comp continuous_fst).prodMk
      ((haHeight_smooth.continuous.comp continuous_fst).add continuous_snd))
  have hTb : IsOpen {x : W U × ℝ | haIb U (haPi U x.1, haHeight U x.1 + x.2) ∈ R1 ∩ R2 ∧
      |haQb N x.1 - N.ρ (haIb U (haPi U x.1, haHeight U x.1 + x.2))| < η0} :=
    ((hR1.inter hR2).preimage hbd).inter (isOpen_lt
      (((hQb.continuous.comp continuous_fst).sub (N.smooth.continuous.comp hbd)).abs)
      continuous_const)
  obtain ⟨Ob, vb, hOb, hvb, hKOb, h0vb, hOvb⟩ := generalized_tube_lemma hKb
    (isCompact_singleton (x := (0 : ℝ))) hTb (by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      obtain ⟨p, rfl⟩ := hw.2
      have hib : haIb U (haPi U (bottom (U : Set P) p), haHeight U (bottom (U : Set P) p) + 0) =
          bottom (U : Set P) p := by
        rw [add_zero]; exact haIb_zero p
      change haIb U (haPi U (bottom (U : Set P) p), haHeight U (bottom (U : Set P) p) + 0) ∈ R1 ∩ R2 ∧
        |haQb N (bottom (U : Set P) p) - N.ρ (haIb U (haPi U (bottom (U : Set P) p),
          haHeight U (bottom (U : Set P) p) + 0))| < η0
      rw [hib]
      refine ⟨⟨hKR1 hw.1, hKR2 hw⟩, ?_⟩
      change |N.ρ (bottom (U : Set P) p) - N.ρ (bottom (U : Set P) p)| < η0
      rw [sub_self, abs_zero]; exact hη0pos)
  obtain ⟨ηb, hηb, hballb⟩ := Metric.isOpen_iff.mp hvb 0 (h0vb rfl)
  have hTt : IsOpen {x : W U × ℝ | haTd U x ∈ R1 ∩ R3 ∧ |N.ρ x.1 - N.ρ (haTd U x)| < η0} :=
    ((hR1.inter hR3).preimage haTd_continuous).inter (isOpen_lt
      (((N.smooth.continuous.comp continuous_fst).sub
        (N.smooth.continuous.comp haTd_continuous)).abs) continuous_const)
  obtain ⟨Ot, vt, hOt, hvt, hKOt, h0vt, hOvt⟩ := generalized_tube_lemma hKt
    (isCompact_singleton (x := (0 : ℝ))) hTt (by
      rintro ⟨w, s⟩ ⟨hw, hs⟩
      rw [mem_singleton_iff] at hs
      subst hs
      obtain ⟨u, rfl⟩ := hw.2
      change haTd U (top (U : Set P) u, 0) ∈ R1 ∩ R3 ∧
        |N.ρ (top (U : Set P) u) - N.ρ (haTd U (top (U : Set P) u, 0))| < η0
      rw [haTd_top u le_rfl, haIt_zero]
      exact ⟨⟨hKR1 hw.1, hKR3 hw⟩, by rw [sub_self, abs_zero]; exact hη0pos⟩)
  obtain ⟨ηt, hηt, hballt⟩ := Metric.isOpen_iff.mp hvt 0 (h0vt rfl)
  set η : ℝ := min η0 (min ηb (min ηt (1 / 2))) with hη
  have hηpos : 0 < η := lt_min hη0pos (lt_min hηb (lt_min hηt (by norm_num)))
  have hηη0 : η ≤ η0 := min_le_left _ _
  have hηb' : η ≤ ηb := (min_le_right _ _).trans (min_le_left _ _)
  have hηt' : η ≤ ηt := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηhalf : η ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmemball : ∀ {δ t : ℝ}, η ≤ δ → t ∈ Ico 0 η → t ∈ ball (0 : ℝ) δ := by
    intro δ t hδ ht
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact lt_of_lt_of_le ht.2 hδ
  let R : Set (W U) := R1 ∩ ({w | haHeight U w ≠ 0} ∪ Ob) ∩ ({w | haHeight U w ≠ 1} ∪ Ot)
  have hRopen : IsOpen R :=
    (hR1.inter ((isOpen_ne_fun haHeight_smooth.continuous continuous_const).union hOb)).inter
      ((isOpen_ne_fun haHeight_smooth.continuous continuous_const).union hOt)
  have hKR : K ⊆ R := by
    intro w hw
    refine ⟨⟨hKR1 hw, ?_⟩, ?_⟩
    · by_cases h0 : haHeight U w = 0
      · exact Or.inr (hKOb ⟨hw, by rw [ha_range_bottom]; exact h0⟩)
      · exact Or.inl h0
    · by_cases h1 : haHeight U w = 1
      · exact Or.inr (hKOt ⟨hw, by rw [ha_range_top]; exact h1⟩)
      · exact Or.inl h1
  -- the base point and the shift of a boundary collar point
  have hb : ∀ p : P, bottom (U : Set P) p ∈ R → ∀ t ∈ Ico 0 η, haIb U (p, t) ∈ R1 ∩ R2 ∧
      |N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, t))| < η0 := by
    intro p hp t ht
    have hpO : bottom (U : Set P) p ∈ Ob := hp.1.2.resolve_left (fun h => h rfl)
    have h1 : haIb U (p, 0 + t) ∈ R1 ∩ R2 ∧
        |N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, 0 + t))| < η0 :=
      hOvb (mk_mem_prod hpO (hballb (hmemball hηb' ht)))
    rwa [zero_add] at h1
  have ht : ∀ u : U, top (U : Set P) u ∈ R → ∀ t ∈ Ico 0 η, haIt U (u, t) ∈ R1 ∩ R3 ∧
      |N.ρ (top (U : Set P) u) - N.ρ (haIt U (u, t))| < η0 := by
    intro u hu t ht
    have huO : top (U : Set P) u ∈ Ot := hu.2.resolve_left (fun h => h rfl)
    have h1 : haTd U (top (U : Set P) u, t) ∈ R1 ∩ R3 ∧
        |N.ρ (top (U : Set P) u) - N.ρ (haTd U (top (U : Set P) u, t))| < η0 :=
      hOvt (mk_mem_prod huO (hballt (hmemball hηt' ht)))
    rwa [haTd_top u ht.1] at h1
  have hIoo : ∀ {a e : ℝ}, |a| < η0 → η0 ≤ e → a ∈ Ioo (-e) e := by
    intro a e ha he
    have := abs_lt.mp ha
    exact ⟨by linarith, by linarith⟩
  have hQt : ∀ q : U × ℝ, haQt N (haIt U q) = N.ρ (top (U : Set P) q.1) := by
    intro q
    unfold haQt
    split_ifs with hU
    · rfl
    · exact absurd q.1.2 hU
  refine ⟨R, hRopen, hKR, η, hηpos, ⟨{
    fflow := F
    fflow_smooth := hF.mono (prod_mono (fun w hw => hR10 hw.1.1)
      (Ioo_subset_Ioo (by linarith) (by linarith)))
    fflow_zero := fun w _ => hF0 w
    fflow_level := fun w hw s hs => hlevel1 w hw.1.1 s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    fflow_strata := fun w _ s _ e => hstrata w s e
    bflow := fun q => F (haIb U q, N.ρ (bottom (U : Set P) q.1) - N.ρ (haIb U q))
    bflow_smooth := ?_, bflow_zero := ?_, bflow_level := ?_, bflow_off := ?_, bflow_inj := ?_
    tflow := fun q => F (haIt U q, N.ρ (top (U : Set P) q.1) - N.ρ (haIt U q))
    tflow_smooth := ?_, tflow_zero := ?_, tflow_level := ?_, tflow_off := ?_, tflow_inj := ?_ }⟩⟩
  · have hg : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) (nativeModel.prod 𝓘(ℝ)) ∞
        (fun q : P × ℝ => (haIb U q, N.ρ (bottom (U : Set P) q.1) - N.ρ (haIb U q)))
        (univ ×ˢ Ico 0 (1 / 2)) :=
      haIb_smooth.prodMk (((N.smooth.comp (ha_bottom_smooth.comp contMDiff_fst)).contMDiffOn).sub
        (N.smooth.comp_contMDiffOn haIb_smooth))
    exact hF.comp (hg.mono (prod_mono (subset_univ _)
      (Ico_subset_Ico_right hηhalf))) (fun q hq =>
        ⟨hR10 (hb q.1 hq.1 q.2 hq.2).1.1, hIoo (hb q.1 hq.1 q.2 hq.2).2 (hη01.trans hε10)⟩)
  · intro p _
    change F (haIb U (p, 0), N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, 0))) = _
    rw [haIb_zero, sub_self, hF0]
  · intro p hp t ht'
    have h := hb p hp t ht'
    have := hlevel1 _ h.1.1 _ (hIoo h.2 hη01)
    change N.ρ (F (haIb U (p, t), N.ρ (bottom (U : Set P) p) - N.ρ (haIb U (p, t)))) = _
    rw [this]; ring
  · intro p hp t ht'
    have hh : haHeight U (haIb U (p, t)) = t :=
      haHeight_haIb (p, t) ht'.1.le (ht'.2.le.trans hηhalf)
    change F (haIb U (p, t), _) ∈ (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
    rintro (h | h)
    · have := (hstrata _ _ Side.bottom).mp h
      rw [show sideSet U Side.bottom = range (bottom (U : Set P)) from rfl, ha_range_bottom] at this
      rw [mem_setOf_eq, hh] at this
      linarith [ht'.1]
    · have := (hstrata _ _ Side.top).mp h
      rw [show sideSet U Side.top = range (top (U : Set P)) from rfl, ha_range_top] at this
      rw [mem_setOf_eq, hh] at this
      linarith [ht'.2, hηhalf]
  · rintro ⟨p, t⟩ hx ⟨p', t'⟩ hy heq
    have h1 := hb p hx.1 t hx.2
    have h2 := hb p' hy.1 t' hy.2
    have hi : haIb U (p, t) = haIb U (p', t') :=
      ha_collar_inj_kernel hF0 hgrp N.ρ (haQb N) hlevel2 hmono2 h1.1.2
        (lt_of_lt_of_le h1.2 hη02) (lt_of_lt_of_le h2.2 hη02)
        (by change N.ρ (bottom (U : Set P) p) = _; ring)
        (by change N.ρ (bottom (U : Set P) p') = _; ring) heq
    have hp : p = p' := congrArg (haPi U) hi
    have htt : t = t' := by
      have := congrArg (haHeight U) hi
      rwa [haHeight_haIb (p, t) hx.2.1 (hx.2.2.le.trans hηhalf),
        haHeight_haIb (p', t') hy.2.1 (hy.2.2.le.trans hηhalf)] at this
    rw [hp, htt]
  · have hg : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) (nativeModel.prod 𝓘(ℝ)) ∞
        (fun q : U × ℝ => (haIt U q, N.ρ (top (U : Set P) q.1) - N.ρ (haIt U q)))
        (univ ×ˢ Icc 0 1) :=
      haIt_smooth.prodMk (((N.smooth.comp (ha_top_smooth.comp contMDiff_fst)).contMDiffOn).sub
        (N.smooth.comp_contMDiffOn haIt_smooth))
    exact hF.comp (hg.mono (prod_mono (subset_univ _)
      (fun t ht' => ⟨ht'.1, by linarith [ht'.2, hηhalf]⟩))) (fun q hq =>
        ⟨hR10 (ht q.1 hq.1 q.2 hq.2).1.1, hIoo (ht q.1 hq.1 q.2 hq.2).2 (hη01.trans hε10)⟩)
  · intro u _
    change F (haIt U (u, 0), N.ρ (top (U : Set P) u) - N.ρ (haIt U (u, 0))) = _
    rw [haIt_zero, sub_self, hF0]
  · intro u hu t ht'
    have h := ht u hu t ht'
    have := hlevel1 _ h.1.1 _ (hIoo h.2 hη01)
    change N.ρ (F (haIt U (u, t), N.ρ (top (U : Set P) u) - N.ρ (haIt U (u, t)))) = _
    rw [this]; ring
  · intro u hu t ht'
    have hh : haHeight U (haIt U (u, t)) = 1 - t :=
      haHeight_haIt (u, t) ht'.1.le (by linarith [ht'.2, hηhalf])
    change F (haIt U (u, t), _) ∈ (range (bottom (U : Set P)) ∪ range (top (U : Set P)))ᶜ
    rintro (h | h)
    · have := (hstrata _ _ Side.bottom).mp h
      rw [show sideSet U Side.bottom = range (bottom (U : Set P)) from rfl, ha_range_bottom] at this
      rw [mem_setOf_eq, hh] at this
      linarith [ht'.2, hηhalf]
    · have := (hstrata _ _ Side.top).mp h
      rw [show sideSet U Side.top = range (top (U : Set P)) from rfl, ha_range_top] at this
      rw [mem_setOf_eq, hh] at this
      linarith [ht'.1]
  · rintro ⟨u, t⟩ hx ⟨u', t'⟩ hy heq
    have h1 := ht u hx.1 t hx.2
    have h2 := ht u' hy.1 t' hy.2
    have hi : haIt U (u, t) = haIt U (u', t') :=
      ha_collar_inj_kernel hF0 hgrp N.ρ (haQt N) hlevel3 hmono3 h1.1.2
        (lt_of_lt_of_le h1.2 hη03) (lt_of_lt_of_le h2.2 hη03)
        (by rw [hQt]; ring) (by rw [hQt]; ring) heq
    have hp : u = u' := Subtype.ext (congrArg (haPi U) hi)
    have htt : t = t' := by
      have := congrArg (haHeight U) hi
      rw [haHeight_haIt (u, t) hx.2.1 (by linarith [hx.2.2, hηhalf]),
        haHeight_haIt (u', t') hy.2.1 (by linarith [hy.2.2, hηhalf])] at this
      linarith
    rw [hp, htt]

end Poincare4D.H1.Handle
