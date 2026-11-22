import R10FSmoothPushR45
import DifferentialGeometry.Topology.Diffeomorph.LocalFlowExtension

/-!
# T4 (Part 3a) — Compactly Supported Product Arc Push & Chart Extension

Provides the local building blocks for unconditional smooth embedded arc engulfing
in any smooth boundaryless finite-dimensional manifold:
1. `exists_supported_arc_push_prod` and `exists_supported_arc_push_prod_rev`:
   compactly supported smooth diffeomorphism of `ℝ × V` pushing `Icc u₀ u₁ ×ˢ {0}` onto
   `Icc u₀ v₂ ×ˢ {0}` (and reversed orientation `Icc u₁ u₀ ×ˢ {0}` onto `Icc v₂ u₀ ×ˢ {0}`),
   supported inside `Ioo u₀ v₃ ×ˢ ball 0 r` (built via
   `Diffeomorph.exists_contDiff_compact_isotopy_eqOn_integralCurve_of_mem_submodule`).
2. `extendPartialChartProd`: extends any compactly supported smooth diffeomorphism
   `f : F ≃ₘ[ℝ] F` across an arbitrary smooth `OpenPartialHomeomorph W F` to a global
   smooth diffeomorphism `W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W`.
3. `strictMonoOn_or_strictAntiOn_of_continuousOn_injOn`: 1D IVT classification of
   continuous injective functions on `Icc a b`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R45

section ProductArcPush

/-- Smooth involution `(s, w) ↦ (-s, w)` on `ℝ × V`. -/
def negFstDiffeo (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (ℝ × V) ≃ₘ[ℝ] (ℝ × V) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := ((contDiff_fst.neg).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.neg).prodMk contDiff_snd).contMDiff

/-- Forward compactly supported smooth push along the core axis `ℝ × {0}` in `ℝ × V`:
engulfs `Icc u₀ v₂ ×ˢ {0}` from `Icc u₀ u₁ ×ˢ {0}` while fixing `Kᶜ` pointwise for a
compact `K ⊆ Ioo u₀ v₃ ×ˢ ball 0 r`. -/
theorem exists_supported_arc_push_prod {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {u₀ u₁ v₂ v₃ r : ℝ}
    (hu₀₁ : u₀ < u₁) (hu₁₂ : u₁ < v₂) (hv₂₃ : v₂ < v₃) (hr : 0 < r) :
    ∃ (f : (ℝ × V) ≃ₘ[ℝ] (ℝ × V)) (K : Set (ℝ × V)),
      IsCompact K ∧ K ⊆ Ioo u₀ v₃ ×ˢ ball (0 : V) r ∧
      EqOn f id Kᶜ ∧ EqOn f.symm id Kᶜ ∧
      Icc u₀ v₂ ×ˢ {(0 : V)} ⊆ f '' (Icc u₀ u₁ ×ˢ {(0 : V)}) := by
  let O : Set (ℝ × V) := Ioo u₀ v₃ ×ˢ ball (0 : V) r
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_ball
  let T : ℝ := v₂ - u₁
  have hT : 0 < T := sub_pos.mpr hu₁₂
  let C : Set (ℝ × (ℝ × V)) := Icc (0 : ℝ) T ×ˢ (Icc u₁ v₂ ×ˢ {(0 : V)})
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hCO : C ⊆ univ ∩ univ ×ˢ O := by
    rintro ⟨t, x, w⟩ ⟨_, hx, hw⟩
    rw [mem_singleton_iff] at hw
    refine ⟨trivial, trivial, ⟨lt_of_lt_of_le hu₀₁ hx.1, lt_of_le_of_lt hx.2 hv₂₃⟩, ?_⟩
    rw [hw]; exact mem_ball_self hr
  let W : ℝ × (ℝ × V) → ℝ × V := fun _ => ((1 : ℝ), (0 : V))
  let L : Submodule ℝ (ℝ × V) := LinearMap.ker (LinearMap.snd ℝ ℝ V)
  let γ : Unit → ℝ → ℝ × V := fun _ t => (u₁ + t, (0 : V))
  have hγ_cont : ∀ _p : Unit, ContinuousOn (γ _p) (Icc 0 T) := fun _ =>
    ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
  have hγ_deriv : ∀ (_p : Unit) (t : ℝ), t ∈ Ico 0 T →
      HasDerivWithinAt (γ _p) (W (t, γ _p t)) (Ici t) t := fun _ t _ => by
    have h1 : HasDerivAt (fun s : ℝ => u₁ + s) 1 t := (hasDerivAt_id t).const_add u₁
    exact (h1.prodMk (hasDerivAt_const t (0 : V))).hasDerivWithinAt
  have hγ_mem : ∀ (_p : Unit) (t : ℝ), t ∈ Icc 0 T → (t, γ _p t) ∈ C := by
    intro _ t ht
    exact ⟨ht, ⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_singleton _⟩
  obtain ⟨Φ, _, _, hΦ0, hΦγ, _, hΦL, K, hKc, hKO, hKfix⟩ :=
    Diffeomorph.exists_contDiff_compact_isotopy_eqOn_integralCurve_of_mem_submodule
      hO isOpen_univ hC hCO (W := W) contDiffOn_const
      (S := (∅ : Set (ℝ × V))) (fun _ _ h => False.elim h) L (fun _ _ => rfl)
      (a := 0) hγ_cont hγ_deriv hγ_mem
  let f : (ℝ × V) ≃ₘ[ℝ] (ℝ × V) := Φ T
  have hf_u1 : f (u₁, (0 : V)) = (v₂, (0 : V)) := by
    have h := hΦγ () T ⟨hT.le, le_rfl⟩
    rw [hΦ0] at h
    simpa [f, γ, T] using h
  have hf_u0 : f (u₀, (0 : V)) = (u₀, (0 : V)) := by
    apply (hKfix T).1
    intro hmem
    exact (lt_irrefl u₀) (hKO hmem).1.1
  have hf_snd (s : ℝ) : (f (s, (0 : V))).2 = 0 := by
    have hL : (f (s, (0 : V)) - (s, (0 : V))).2 = 0 := hΦL T (s, (0 : V))
    simpa using hL
  let g : ℝ → ℝ := fun s => (f (s, (0 : V))).1
  have hg_cont : Continuous g :=
    continuous_fst.comp (f.continuous.comp (continuous_id.prodMk continuous_const))
  have hIVT : Icc u₀ v₂ ⊆ g '' Icc u₀ u₁ := by
    have h := intermediate_value_Icc hu₀₁.le hg_cont.continuousOn
    simpa [g, hf_u0, hf_u1] using h
  refine ⟨f, K, hKc, hKO, (hKfix T).1, (hKfix T).2, ?_⟩
  rintro ⟨y, w⟩ ⟨hy, hw⟩
  rw [mem_singleton_iff] at hw; subst hw
  obtain ⟨s, hs, hgs⟩ := hIVT hy
  refine ⟨(s, (0 : V)), ⟨hs, mem_singleton _⟩, ?_⟩
  exact Prod.ext hgs (hf_snd s)

/-- Reversed-orientation compactly supported smooth push along `ℝ × {0}` in `ℝ × V`:
engulfs `Icc v₂ u₀ ×ˢ {0}` from `Icc u₁ u₀ ×ˢ {0}`, supported in `Ioo v₃ u₀ ×ˢ ball 0 r`. -/
theorem exists_supported_arc_push_prod_rev {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {v₃ v₂ u₁ u₀ r : ℝ}
    (hv₃₂ : v₃ < v₂) (hv₂₁ : v₂ < u₁) (hu₁₀ : u₁ < u₀) (hr : 0 < r) :
    ∃ (f : (ℝ × V) ≃ₘ[ℝ] (ℝ × V)) (K : Set (ℝ × V)),
      IsCompact K ∧ K ⊆ Ioo v₃ u₀ ×ˢ ball (0 : V) r ∧
      EqOn f id Kᶜ ∧ EqOn f.symm id Kᶜ ∧
      Icc v₂ u₀ ×ˢ {(0 : V)} ⊆ f '' (Icc u₁ u₀ ×ˢ {(0 : V)}) := by
  obtain ⟨f₀, K₀, hK₀c, hK₀O, hfix₀, hfix₀s, hcov₀⟩ :=
    exists_supported_arc_push_prod (V := V) (neg_lt_neg hu₁₀) (neg_lt_neg hv₂₁) (neg_lt_neg hv₃₂) hr
  let R := negFstDiffeo V
  let f : (ℝ × V) ≃ₘ[ℝ] (ℝ × V) := R.trans (f₀.trans R)
  let K : Set (ℝ × V) := R '' K₀
  have hKc : IsCompact K := hK₀c.image R.continuous
  have hKO : K ⊆ Ioo v₃ u₀ ×ˢ ball (0 : V) r := by
    rintro _ ⟨⟨x, w⟩, hxw, rfl⟩
    have hmem := hK₀O hxw
    change (-x, w) ∈ Ioo v₃ u₀ ×ˢ ball (0 : V) r
    exact ⟨⟨by linarith [hmem.1.2], by linarith [hmem.1.1]⟩, hmem.2⟩
  have hR_invol (p : ℝ × V) : R (R p) = p := R.left_inv p
  have hnot (p : ℝ × V) (hp : p ∉ K) : R p ∉ K₀ := fun h => hp ⟨R p, h, hR_invol p⟩
  have hfix : EqOn f id Kᶜ := fun p hp => by
    change R (f₀ (R p)) = p
    rw [hfix₀ (hnot p hp), id_eq, hR_invol p]
  have hfixs : EqOn f.symm id Kᶜ := fun p hp => by
    change R.symm (f₀.symm (R.symm p)) = p
    have hRs : R.symm p = R p := rfl
    rw [hRs, hfix₀s (hnot p hp), id_eq]; exact hR_invol p
  refine ⟨f, K, hKc, hKO, hfix, hfixs, ?_⟩
  rintro ⟨y, w⟩ ⟨hy, hw⟩
  rw [mem_singleton_iff] at hw; subst hw
  have hneg : (-y, (0 : V)) ∈ Icc (-u₀) (-v₂) ×ˢ {(0 : V)} :=
    ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, mem_singleton _⟩
  obtain ⟨⟨s, w'⟩, ⟨hs, hw'⟩, hf₀s⟩ := hcov₀ hneg
  rw [mem_singleton_iff] at hw'; subst hw'
  refine ⟨(-s, (0 : V)), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, mem_singleton _⟩, ?_⟩
  change R (f₀ (R (-s, (0 : V)))) = (y, (0 : V))
  have hRns : R (-s, (0 : V)) = (s, (0 : V)) := Prod.ext (neg_neg s) rfl
  rw [hRns, hf₀s]
  exact Prod.ext (neg_neg y) rfl

end ProductArcPush

section GeneralChartExtension

private theorem mapsTo_of_fixes_compl_prod {X : Type*} {f : X → X} (hf : Injective f)
    {U : Set X} (hfix : ∀ x ∉ U, f x = x) : MapsTo f U U := by
  intro x hx; by_contra hfx
  exact hfx ((hf (hfix (f x) hfx)).symm ▸ hx)

/-- Extend any compactly supported smooth diffeomorphism `f : F ≃ₘ[ℝ] F` across an
arbitrary smooth `OpenPartialHomeomorph W F` to a global diffeomorphism of `W`. -/
theorem extendPartialChartProd {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace W] [T2Space W] [ChartedSpace E W]
    (e : OpenPartialHomeomorph W F)
    (he_to : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e e.source)
    (he_inv : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm e.target)
    (f : F ≃ₘ[ℝ] F) {S : Set F} (hS : IsCompact S) (hSt : S ⊆ e.target)
    (hfix : EqOn f id Sᶜ) (hfix_symm : EqOn f.symm id Sᶜ) :
    ∃ Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      (∀ x ∈ e.source, Φ x = e.symm (f (e x))) ∧
      EqOn Φ id (e.symm '' S)ᶜ ∧ EqOn Φ.symm id (e.symm '' S)ᶜ := by
  classical
  have hf_maps : MapsTo f e.target e.target :=
    mapsTo_of_fixes_compl_prod f.injective (fun z hz => hfix (fun h => hz (hSt h)))
  have hfs_maps : MapsTo f.symm e.target e.target :=
    mapsTo_of_fixes_compl_prod f.symm.injective (fun z hz => hfix_symm (fun h => hz (hSt h)))
  let K : Set W := e.symm '' S
  have hK_closed : IsClosed K :=
    (hS.image_of_continuousOn (he_inv.continuousOn.mono hSt)).isClosed
  have hK_src : K ⊆ e.source := by rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hSt hz)
  let toF (x : W) : W := if x ∈ e.source then e.symm (f (e x)) else x
  let invF (x : W) : W := if x ∈ e.source then e.symm (f.symm (e x)) else x
  have hto_off : EqOn toF id Kᶜ := fun x hx => by
    by_cases hs : x ∈ e.source
    · dsimp only [toF]; rw [ite_eq_left hs]
      rw [hfix (fun hmem => hx ⟨e x, hmem, e.left_inv hs⟩), id_eq]; exact e.left_inv hs
    · dsimp only [toF]; rw [ite_eq_right hs]; rfl
  have hinv_off : EqOn invF id Kᶜ := fun x hx => by
    by_cases hs : x ∈ e.source
    · dsimp only [invF]; rw [ite_eq_left hs]
      rw [hfix_symm (fun hmem => hx ⟨e x, hmem, e.left_inv hs⟩), id_eq]; exact e.left_inv hs
    · dsimp only [invF]; rw [ite_eq_right hs]; rfl
  have hto_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ toF := fun x => by
    by_cases hs : x ∈ e.source
    · have hev : toF =ᶠ[𝓝 x] (fun y => e.symm (f (e y))) := by
        filter_upwards [e.open_source.mem_nhds hs] with y hy; dsimp only [toF]; rw [ite_eq_left hy]
      exact ((he_inv.contMDiffAt (e.open_target.mem_nhds (hf_maps (e.map_source hs)))).comp x
        (f.contMDiff.contMDiffAt.comp x
          (he_to.contMDiffAt (e.open_source.mem_nhds hs)))).congr_of_eventuallyEq hev
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (by filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun h => hs (hK_src h))] with y hy
            exact hto_off hy)
  have hinv_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ invF := fun x => by
    by_cases hs : x ∈ e.source
    · have hev : invF =ᶠ[𝓝 x] (fun y => e.symm (f.symm (e y))) := by
        filter_upwards [e.open_source.mem_nhds hs] with y hy; dsimp only [invF]; rw [ite_eq_left hy]
      exact ((he_inv.contMDiffAt (e.open_target.mem_nhds (hfs_maps (e.map_source hs)))).comp x
        (f.symm.contMDiff.contMDiffAt.comp x
          (he_to.contMDiffAt (e.open_source.mem_nhds hs)))).congr_of_eventuallyEq hev
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (by filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun h => hs (hK_src h))] with y hy
            exact hinv_off hy)
  let Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W :=
    { toFun := toF
      invFun := invF
      left_inv := fun x => by
        dsimp only [toF, invF]
        by_cases hs : x ∈ e.source
        · have hy : e.symm (f (e x)) ∈ e.source := e.map_target (hf_maps (e.map_source hs))
          rw [ite_eq_left hs, ite_eq_left hy]
          have hr : e (e.symm (f (e x))) = f (e x) := e.right_inv (hf_maps (e.map_source hs))
          rw [show e.symm (f.symm (e (e.symm (f (e x))))) = e.symm (f.symm (f (e x))) from
            congrArg (fun u => e.symm (f.symm u)) hr, f.symm_apply_apply]
          exact e.left_inv hs
        · rw [ite_eq_right hs, ite_eq_right hs]
      right_inv := fun x => by
        dsimp only [toF, invF]
        by_cases hs : x ∈ e.source
        · have hy : e.symm (f.symm (e x)) ∈ e.source := e.map_target (hfs_maps (e.map_source hs))
          rw [ite_eq_left hs, ite_eq_left hy]
          have hr : e (e.symm (f.symm (e x))) = f.symm (e x) := e.right_inv (hfs_maps (e.map_source hs))
          rw [show e.symm (f (e (e.symm (f.symm (e x))))) = e.symm (f (f.symm (e x))) from
            congrArg (fun u => e.symm (f u)) hr, f.apply_symm_apply]
          exact e.left_inv hs
        · rw [ite_eq_right hs, ite_eq_right hs]
      contMDiff_toFun := hto_sm
      contMDiff_invFun := hinv_sm }
  exact ⟨Φ, fun x hs => by dsimp only [Φ, toF]; exact if_pos hs, hto_off, hinv_off⟩

end GeneralChartExtension

section OneDimMonotonicity

private theorem strictMonoOn_of_continuousOn_injOn_lt {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (hinj : InjOn g (Icc a b)) (hga : g a < g b) :
    StrictMonoOn g (Icc a b) := by
  have hmid : ∀ z ∈ Ioo a b, g a < g z := by
    intro z hz
    by_contra hle
    push Not at hle
    have hsub : Icc z b ⊆ Icc a b := fun t ht => ⟨hz.1.le.trans ht.1, ht.2⟩
    have hmem : g a ∈ Icc (g z) (g b) := ⟨hle, hga.le⟩
    obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hz.2.le (hcont.mono hsub) hmem
    have hwa : w = a := hinj (hsub hw) ⟨le_rfl, hab.le⟩ hgw
    linarith [hz.1, hw.1]
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hlt : g y < g x := lt_of_le_of_ne hle (fun heq => hxy.ne (hinj hy hx heq).symm)
  have hgay : g a < g y := by
    rcases eq_or_lt_of_le hy.2 with rfl | hyb
    · exact hga
    · exact hmid y ⟨lt_of_le_of_lt hx.1 hxy, hyb⟩
  have hsub : Icc a x ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.trans hx.2⟩
  have hmem : g y ∈ Icc (g a) (g x) := ⟨hgay.le, hlt.le⟩
  obtain ⟨w, hw, hgw⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) hmem
  have hwy : w = y := hinj (hsub hw) hy hgw
  linarith [hw.2, hxy]

/-- Every continuous injective function on a closed interval `[a, b]` (`a < b`) is
either strictly increasing or strictly decreasing on `[a, b]`. -/
theorem strictMonoOn_or_strictAntiOn_of_continuousOn_injOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (hinj : InjOn g (Icc a b)) :
    StrictMonoOn g (Icc a b) ∨ StrictAntiOn g (Icc a b) := by
  have hne : g a ≠ g b := fun h => hab.ne (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (strictMonoOn_of_continuousOn_injOn_lt hab hcont hinj hlt)
  · right
    have hmono := strictMonoOn_of_continuousOn_injOn_lt (g := fun t => -g t) hab
      hcont.neg (fun x hx y hy h => hinj hx hy (neg_inj.mp h)) (neg_lt_neg hgt)
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (hmono hx hy hxy)

end OneDimMonotonicity

end Poincare4D.R10F.R45
