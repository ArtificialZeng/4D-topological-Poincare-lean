import ActualBoundaryPsiTargetSeams

/-!
# CP2.8: the gluing map `χ : BoundarySphere 1 → small filling`

Same task (CL-ACTUAL-BOUNDARY-PSI), `CP2-GLUING-DESIGN.md`. The target `BoundarySphere 1` is covered by four
parametrized pieces (receipt 98), with source values:

| piece | parameter | target `Etgt` | source `Gsrc` |
|---|---|---|---|
| parent | `a : OuterTorus 1` | `parentOuter a` | `smallSourceOuter a` |
| coface | `a : Parameters` | `target s true s a` | `smallSourceCoface a` |
| slab | `(θ, q) ∈ slabDomain` | `(q, nr e^{iθ})` | `slabPoint Λ_n θ q` |
| window | `q : Page × I` | `J (Φ (Ξ q))` | `lower (windowCol q)` |

* `Φ` is Codex's window product, taken here as **data** (`WindowProduct s`). Its existence is exactly Codex's typed
  open obligation `FullProductExists s` (`nonempty_windowProduct`).
* `Ξ` is the E2 window parametrization of receipt 93 (`WindowParam s`, `nonempty_windowParam`).

**Every seam agrees** (`compat`): `Etgt p = Etgt p' → Gsrc p = Gsrc p'`. The cases are:
- the outer circle (`slabPoint_outer`);
- the hole circles (`slabPoint_arcI/III`, with the thickness bound `4·wtr·‖z‖ ≥ 1/32`);
- the floor and the ceiling of the window (`floor_page`, `ceil_page`);
- the floor and ceiling coface bands (`floor_band`, `ceil_band`, via `window_longitude`);
- the outer window cylinder (`windowCol_outer`, Codex's outer equation and `Ξ` fixed over the corner).

So **`exists_chi`**: there is a continuous `χ` with `χ ∘ Etgt = Gsrc` (receipt 99, `exists_glue`).

Not claimed: injectivity of `χ` (the source separation), that `χ` lands on the small boundary, ψ. Every statement here
is conditional on the window product data `Φ`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)
open TorusCore (π Tor torSurf)

variable (s : Bool)

section Chi

open Poincare4D.BingShrinking.Whitehead

/-! ### The window data -/

/-- **The window product of Codex's contract `FullProductExists`, as data.** -/
structure WindowProduct where
  Φ : (torSurf × I) ≃ₜ TargetWindowProduct.targetWindowCoord s
  floor : ∀ m : torSurf, (Φ (m, 0) : ℝ × ℂ) = ((TorusCore.floorSurfHomeo (xor s true)).symm m : ℝ × ℂ)
  ceil : ∀ m : torSurf, (Φ (m, 1) : ℝ × ℂ) = TargetWindowProduct.windowR s
    ((TorusCore.floorSurfHomeo (xor s true)).symm (TargetWindowProduct.rhoSurf s m) : ℝ × ℂ)
  outer : ∀ f : TorusCore.floorSurf (xor s true), ‖(f : ℝ × ℂ).2‖ = 8 → ∀ t : I,
    (Φ (TorusCore.floorSurfHomeo (xor s true) f, t) : ℝ × ℂ) = (TorusCore.thF' + (t : ℝ) / 2, (f : ℝ × ℂ).2)

theorem nonempty_windowProduct (h : TargetWindowProduct.FullProductExists s) : Nonempty (WindowProduct s) := by
  obtain ⟨Φ, h0, h1, h2⟩ := h
  exact ⟨⟨Φ, h0, h1, h2⟩⟩

/-- **The E2 window parametrization of receipt 93, as data.** -/
structure WindowParam where
  Ξ : (Page s × I) ≃ₜ (torSurf × I)
  snd : ∀ q, (Ξ q).2 = q.2
  zero : ∀ p, Ξ (p, 0) = (Achart s (kW0 s) (hRegion s) p, 0)
  one : ∀ p, Ξ (p, 1) = ((G1 s (kW0 s) (hRegion s)).symm p, 1)
  corner : ∀ p, ((Achart s (kW0 s) (hRegion s) p : torSurf) : Tor) ∈ closedCorner →
    ∀ t, Ξ (p, t) = (Achart s (kW0 s) (hRegion s) p, t)

theorem nonempty_windowParam : Nonempty (WindowParam s) := by
  obtain ⟨Ξ, h1, h2, h3, h4⟩ := exists_window_param s
  exact ⟨⟨Ξ, h1, h2, h3, h4⟩⟩

variable {s}

theorem WindowParam.eq_zero (X : WindowParam s) {q : Page s × I} {m : torSurf} (h : X.Ξ q = (m, 0)) :
    q = ((Achart s (kW0 s) (hRegion s)).symm m, 0) := by
  apply X.Ξ.injective
  rw [h, X.zero, Homeomorph.apply_symm_apply]

theorem WindowParam.eq_one (X : WindowParam s) {q : Page s × I} {m : torSurf} (h : X.Ξ q = (m, 1)) :
    q = (G1 s (kW0 s) (hRegion s) m, 1) := by
  apply X.Ξ.injective
  rw [h, X.one, Homeomorph.symm_apply_apply]

theorem WindowParam.eq_corner (X : WindowParam s) {q : Page s × I} {m : torSurf} {t : I} (h : X.Ξ q = (m, t))
    (hm : (m : Tor) ∈ closedCorner) : q = ((Achart s (kW0 s) (hRegion s)).symm m, t) := by
  apply X.Ξ.injective
  rw [h, X.corner _ (by rw [Homeomorph.apply_symm_apply]; exact hm), Homeomorph.apply_symm_apply]

theorem WindowProduct.eq_of_val (W : WindowProduct s) {m m' : torSurf × I}
    (h : (W.Φ m : ℝ × ℂ) = (W.Φ m' : ℝ × ℂ)) : m = m' :=
  W.Φ.injective (Subtype.ext h)

variable (s)

/-! ### The four pieces -/

/-- The parameter space of the target cover. -/
abbrev Piece := FiniteKinkPorts.OuterTorus 1 ⊕ Parameters ⊕ slabDomain s ⊕ (Page s × I)

variable {s}

/-- The realized window point `J (Φ (Ξ q))`. -/
def windowRealize (W : WindowProduct s) (X : WindowParam s) (q : Page s × I) : BoundarySphere 1 :=
  (TargetWindowProduct.actualWindowHomeo s (W.Φ (X.Ξ q)) : BoundarySphere 1)

theorem windowRealize_base (W : WindowProduct s) (X : WindowParam s) (q : Page s × I) :
    ((windowRealize W X q).val.1 : ℂ) = (W.Φ (X.Ξ q) : ℝ × ℂ).2 := rfl

theorem windowRealize_normal (W : WindowProduct s) (X : WindowParam s) (q : Page s × I) :
    ((windowRealize W X q).val.2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (W.Φ (X.Ξ q) : ℝ × ℂ).1 : Circle) : ℂ) := rfl

theorem continuous_windowRealize (W : WindowProduct s) (X : WindowParam s) : Continuous (windowRealize W X) :=
  continuous_subtype_val.comp ((TargetWindowProduct.actualWindowHomeo s).continuous.comp
    (W.Φ.continuous.comp X.Ξ.continuous))

theorem windowRealize_injective (W : WindowProduct s) (X : WindowParam s) : Function.Injective (windowRealize W X) :=
  fun _ _ h => X.Ξ.injective (W.Φ.injective ((TargetWindowProduct.actualWindowHomeo s).injective (Subtype.ext h)))

variable (s) in
/-- The corrected coface point of `BoundarySphere 1`. -/
def cofaceRealize (a : Parameters) : BoundarySphere 1 := ⟨target s true s a, target_mem_boundary s true s a⟩

variable (s) in
theorem continuous_cofaceRealize : Continuous (cofaceRealize s) :=
  (continuous_target s true s).subtype_mk _

/-- **The target of the cover.** -/
def Etgt (W : WindowProduct s) (X : WindowParam s) : Piece s → BoundarySphere 1 :=
  Sum.elim parentOuter (Sum.elim (cofaceRealize s) (Sum.elim (slabRealize s) (windowRealize W X)))

variable (s)

/-- **The source values.** -/
def Gsrc : Piece s → GeneratorRadiusChange.Filled s (rho_protected s) :=
  Sum.elim (fun a => ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)))
    (Sum.elim (fun a => ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
        GeneratorRadiusChange.Filled s (rho_protected s)))
      (Sum.elim (fun p : slabDomain s => slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2)
        (fun q : Page s × I => lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
          GlobalSelfPlumbing.Space s))))

theorem continuous_smallSourceOuter : Continuous (fun a => ((smallSourceOuter s a :
    radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s))) := by
  have he : (fun a => ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s))) =
      fun a => ((actualSmallBoundaryHomeomorph s (sourceOuter s a) : radiusBoundary s (rho_pos s) (rho_protected s)) :
        GeneratorRadiusChange.Filled s (rho_protected s)) :=
    funext fun a => by rw [actualSmallBoundaryHomeomorph_sourceOuter]
  rw [he]
  exact continuous_subtype_val.comp ((actualSmallBoundaryHomeomorph s).continuous.comp (continuous_sourceOuter s))

theorem continuous_smallSourceCoface : Continuous (fun a => ((smallSourceCoface s a :
    radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s))) := by
  have he : (fun a => ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s))) =
      fun a => ((actualSmallBoundaryHomeomorph s (sourceCoface s a) :
        radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s)) :=
    funext fun a => by rw [actualSmallBoundaryHomeomorph_sourceCoface]
  rw [he]
  exact continuous_subtype_val.comp ((actualSmallBoundaryHomeomorph s).continuous.comp (continuous_sourceCoface s))

theorem continuous_Gsrc : Continuous (Gsrc s) := by
  have hN : Continuous (fun p : slabDomain s =>
      slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_slabPoint s (lamNMap s (kW0 s) (hRegion s)))
  have hB : Continuous (fun q : Page s × I => lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
      GlobalSelfPlumbing.Space s)) :=
    (continuous_adjunctionLower _ _).comp (continuous_subtype_val.comp (continuous_windowCol s))
  exact continuous_sumElim.2 ⟨continuous_smallSourceOuter s, continuous_sumElim.2 ⟨continuous_smallSourceCoface s,
    continuous_sumElim.2 ⟨hN, hB⟩⟩⟩

variable {s}

theorem continuous_Etgt (W : WindowProduct s) (X : WindowParam s) : Continuous (Etgt W X) := by
  unfold Etgt
  exact continuous_sumElim.2 ⟨continuous_parentOuter, continuous_sumElim.2 ⟨continuous_cofaceRealize s,
    continuous_sumElim.2 ⟨continuous_slabRealize s, continuous_windowRealize W X⟩⟩⟩

/-! ### The target cover, as a surjection -/

theorem surjective_Etgt (W : WindowProduct s) (X : WindowParam s) : Function.Surjective (Etgt W X) := by
  intro y
  rcases target_cover s y with h8 | ⟨a, ha⟩ | ⟨θ, hθ, hq, hv⟩ | hw
  · refine ⟨Sum.inl (⟨(y.val.1 : ℂ), outer8_mem h8⟩, y.val.2), ?_⟩
    show parentOuter _ = y
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)
  · refine ⟨Sum.inr (Sum.inl a), ?_⟩
    show cofaceRealize s a = y
    exact Subtype.ext ha
  · refine ⟨Sum.inr (Sum.inr (Sum.inl ⟨(θ, (y.val.1 : ℂ)), hθ, hq⟩)), ?_⟩
    show slabRealize s _ = y
    exact slab_case s hθ hq hv
  · set x := (TargetWindowProduct.actualWindowHomeo s).symm ⟨y, hw⟩ with hx
    refine ⟨Sum.inr (Sum.inr (Sum.inr (X.Ξ.symm (W.Φ.symm x)))), ?_⟩
    show windowRealize W X (X.Ξ.symm (W.Φ.symm x)) = y
    unfold windowRealize
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hx, Homeomorph.apply_symm_apply]

/-! ### The seams -/

/-- The outer circle seam. -/
theorem compat_PN (a : FiniteKinkPorts.OuterTorus 1) (p : slabDomain s) (h : parentOuter a = slabRealize s p) :
    ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2 := by
  have hb : (a.1 : ℂ) = (p : ℝ × ℂ).2 := congrArg (fun y : BoundarySphere 1 => (y.val.1 : ℂ)) h
  have hn : (a.2 : ℂ) = GlobalSelfPlumbing.normalRadius • ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ) :=
    congrArg (fun y : BoundarySphere 1 => (y.val.2 : ℂ)) h
  have hq8 : ‖(p : ℝ × ℂ).2‖ = 8 := by
    rw [← hb, mem_sphere_zero_iff_norm.1 a.1.2]; norm_num [FiniteKinkPorts.outerRadius]
  have ha : a = outerParam (p : ℝ × ℂ).1 hq8 := Prod.ext (Subtype.ext hb) (Subtype.ext hn)
  rw [slabPoint_outer s _ _ hq8, ha]

/-- The hole circle seams. -/
theorem compat_CN (a : Parameters) (p : slabDomain s) (h : cofaceRealize s a = slabRealize s p) :
    ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2 := by
  have hb : ((target s true s a).1 : ℂ) = (p : ℝ × ℂ).2 := congrArg (fun y : BoundarySphere 1 => (y.val.1 : ℂ)) h
  have hn : ((target s true s a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ) := congrArg (fun y : BoundarySphere 1 => (y.val.2 : ℂ)) h
  have hθ : (p : ℝ × ℂ).1 ∈ levelRange := p.2.1
  have hq : (p : ℝ × ℂ).2 ∈ levelPants s (p : ℝ × ℂ).1 := p.2.2
  have hz2 : ‖(a.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 a.2.2
  obtain ⟨_, hqh⟩ := hq
  simp only [mem_union, mem_ball_iff_norm, not_or, not_lt] at hqh
  have hw : (4 : ℝ) * wtr = 1 / 64 := by unfold wtr; norm_num
  rcases target_level_classify s s hθ a hn with h1 | h1
  · have ha : a = ((((Real.pi - vL (p : ℝ × ℂ).1 : ℝ)) : Real.Angle), a.2) := Prod.ext h1 rfl
    rw [ha] at hb
    have hd := target_hole_arcI s s hθ a.2
    rw [hb, hw] at hd
    have hz : ‖(a.2 : ℂ)‖ = 2 := by linarith [hqh.1]
    rw [← hb, ha]
    exact (slabPoint_arcI s _ hθ a.2 hz).symm
  · have ha : a = ((((vR (p : ℝ × ℂ).1 : ℝ)) : Real.Angle), a.2) := Prod.ext h1 rfl
    rw [ha] at hb
    have hd := target_hole_arcIII s s hθ a.2
    rw [hb, hw] at hd
    have hz : ‖(a.2 : ℂ)‖ = 2 := by linarith [hqh.2]
    rw [← hb, ha]
    exact (slabPoint_arcIII s _ hθ a.2 hz).symm

theorem rhoSurf_eq (m : torSurf) : TargetWindowProduct.rhoSurf s m = rhoHomeo s m := Subtype.ext rfl

theorem floorSurf_page_mem {q : ℂ} (hq : q ∈ TorusCore.floorPage) :
    (TorusCore.thF', q) ∈ TorusCore.floorSurf (xor s true) := Or.inl ⟨Set.mem_singleton _, hq⟩

theorem floorSurfHomeo_page {q : ℂ} (hq : q ∈ TorusCore.floorPage) :
    ((TorusCore.floorSurfHomeo (xor s true) ⟨(TorusCore.thF', q), floorSurf_page_mem hq⟩ : torSurf) : Tor) =
      TorusCore.floorChart q :=
  TorusCore.surfChart_page ⟨Set.mem_singleton _, hq⟩ _

theorem floorSurfHomeo_band {p : ℝ × ℂ} (hp : p ∈ TorusCore.Bpar) :
    ((TorusCore.floorSurfHomeo (xor s true) ⟨TorusCore.bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩ : torSurf) : Tor) =
      TorusCore.bandChart (xor s true) p :=
  TorusCore.surfChart_band _ hp

/-- The window floor: a window point with the floor value `f` is the column bottom over `A⁻¹ (Θ f)`. -/
theorem window_floor (W : WindowProduct s) (X : WindowParam s) {q : Page s × I} (f : TorusCore.floorSurf (xor s true))
    (h : (f : ℝ × ℂ) = (W.Φ (X.Ξ q) : ℝ × ℂ)) :
    q = ((Achart s (kW0 s) (hRegion s)).symm (TorusCore.floorSurfHomeo (xor s true) f), 0) := by
  apply X.eq_zero
  refine (W.eq_of_val ?_).symm
  rw [W.floor, Homeomorph.symm_apply_apply]
  exact h

/-- The window ceiling: a window point with the ceiling value `windowR f` is the column top over
`G1 (ρ⁻¹ (Θ f))`. -/
theorem window_ceil (W : WindowProduct s) (X : WindowParam s) {q : Page s × I} (f : TorusCore.floorSurf (xor s true))
    (h : TargetWindowProduct.windowR s (f : ℝ × ℂ) = (W.Φ (X.Ξ q) : ℝ × ℂ)) :
    q = (G1 s (kW0 s) (hRegion s) ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true) f)), 1) := by
  apply X.eq_one
  refine (W.eq_of_val ?_).symm
  rw [W.ceil, rhoSurf_eq, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  exact h

/-- The window floor and ceiling seams with the slab. -/
theorem compat_NB (W : WindowProduct s) (X : WindowParam s) (p : slabDomain s) (q : Page s × I)
    (h : slabRealize s p = windowRealize W X q) :
    slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2 =
      lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) := by
  set x := W.Φ (X.Ξ q) with hx
  have hb : (p : ℝ × ℂ).2 = (x : ℝ × ℂ).2 := congrArg (fun y : BoundarySphere 1 => (y.val.1 : ℂ)) h
  have hn : Circle.exp (p : ℝ × ℂ).1 = Circle.exp (x : ℝ × ℂ).1 :=
    normal_exp_eq (congrArg (fun y : BoundarySphere 1 => (y.val.2 : ℂ)) h)
  have hx1 : (x : ℝ × ℂ).1 ∈ TargetWindowProduct.windowInterval := x.2.1
  rcases level_window_coincide p.2.1 hx1 hn with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · -- the floor
    have hq : (p : ℝ × ℂ).2 ∈ TorusCore.floorPage := by
      have := p.2.2; rw [e1, levelPants_floor] at this; exact this
    have hfx : ((⟨(TorusCore.thF', (p : ℝ × ℂ).2), floorSurf_page_mem hq⟩ : TorusCore.floorSurf (xor s true)) :
        ℝ × ℂ) = (x : ℝ × ℂ) := Prod.ext e2.symm hb
    have hq' := window_floor W X _ hfx
    have hm := floorSurfHomeo_page (s := s) hq
    have hmm : TorusCore.floorSurfHomeo (xor s true) ⟨(TorusCore.thF', (p : ℝ × ℂ).2), floorSurf_page_mem hq⟩ =
        ⟨TorusCore.floorChart (p : ℝ × ℂ).2, hm ▸ (TorusCore.floorSurfHomeo (xor s true) _).2⟩ := Subtype.ext hm
    rw [hq', hmm, e1]
    exact (floor_page s (kW0 s) (hRegion s) hq _).symm
  · -- the ceiling
    have hq := p.2.2
    rw [e1] at hq
    obtain ⟨hq1, hRq⟩ := levelPants_ceiling s hq
    set q₁ := -TorusCore.bconj (xor s true) Complex.I * (p : ℝ × ℂ).2 with hq₁
    have hfx : TargetWindowProduct.windowR s ((⟨(TorusCore.thF', q₁), floorSurf_page_mem hq1⟩ :
        TorusCore.floorSurf (xor s true)) : ℝ × ℂ) = (x : ℝ × ℂ) := by
      refine Prod.ext ?_ ?_
      · show 4 * Real.pi - TorusCore.thF' = _
        rw [e2]; unfold TorusCore.thF'; ring
      · show TorusCore.bconj (xor s true) Complex.I * q₁ = _
        rw [← Rq_eq, hRq, hb]
    have hq' := window_ceil W X _ hfx
    have hm : (rhoHomeo s ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true)
        ⟨(TorusCore.thF', q₁), floorSurf_page_mem hq1⟩)) : Tor) = TorusCore.floorChart q₁ := by
      rw [Homeomorph.apply_symm_apply]; exact floorSurfHomeo_page hq1
    rw [hq', e1]
    have hc := ceil_page s (kW0 s) (hRegion s) hq1 hm
    rw [hRq] at hc
    exact hc.symm

/-- The outer window cylinder seam. -/
theorem compat_PB (W : WindowProduct s) (X : WindowParam s) (a : FiniteKinkPorts.OuterTorus 1) (q : Page s × I)
    (h : parentOuter a = windowRealize W X q) :
    ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) := by
  set x := W.Φ (X.Ξ q) with hx
  have hb : (a.1 : ℂ) = (x : ℝ × ℂ).2 := congrArg (fun y : BoundarySphere 1 => (y.val.1 : ℂ)) h
  have hn : (a.2 : ℂ) = GlobalSelfPlumbing.normalRadius • ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ) :=
    congrArg (fun y : BoundarySphere 1 => (y.val.2 : ℂ)) h
  have hx8 : ‖(x : ℝ × ℂ).2‖ = 8 := by
    rw [← hb, mem_sphere_zero_iff_norm.1 a.1.2]; norm_num [FiniteKinkPorts.outerRadius]
  obtain ⟨hx1, hx2⟩ : (x : ℝ × ℂ).1 ∈ TargetWindowProduct.windowInterval := x.2.1
  set t' : I := ⟨2 * ((x : ℝ × ℂ).1 - TorusCore.thF'), by
    constructor
    · linarith
    · unfold TorusCore.thF'; linarith⟩ with ht'
  have hq8 := outer_mem_floorPage hx8
  set f : TorusCore.floorSurf (xor s true) := ⟨(TorusCore.thF', (x : ℝ × ℂ).2), floorSurf_page_mem hq8⟩ with hf
  have hout := W.outer f hx8 t'
  have hΞ : X.Ξ q = (TorusCore.floorSurfHomeo (xor s true) f, t') := by
    refine (W.eq_of_val ?_).symm
    rw [hout]
    refine Prod.ext ?_ rfl
    show TorusCore.thF' + 2 * ((x : ℝ × ℂ).1 - TorusCore.thF') / 2 = _
    ring
  have hm := floorSurfHomeo_page (s := s) hq8
  have hq' := X.eq_corner hΞ (by rw [hm]; exact floorChart_outer_mem hx8)
  have hmm : TorusCore.floorSurfHomeo (xor s true) f =
      ⟨TorusCore.floorChart (x : ℝ × ℂ).2, hm ▸ (TorusCore.floorSurfHomeo (xor s true) f).2⟩ := Subtype.ext hm
  rw [hq', hmm, Achart_symm_outer s (kW0 s) (hRegion s) hx8,
    windowCol_outer s hx8 (p := lamN s (kW0 s) (hRegion s) (x : ℝ × ℂ).2)
      ((lamNMap s (kW0 s) (hRegion s)).outer _ hx8), lowerS_flow_outerPage]
  have ha : a = outerParam (thF + (t' : ℝ) / 2) hx8 := by
    refine Prod.ext (Subtype.ext hb) (Subtype.ext ?_)
    rw [hn]
    show _ = GlobalSelfPlumbing.normalRadius • ((Circle.exp (thF + 2 * ((x : ℝ × ℂ).1 - TorusCore.thF') / 2) :
      Circle) : ℂ)
    rw [thF_eq]; unfold TorusCore.thF'; congr 3; ring
  rw [ha]

/-- The coface band seams. -/
theorem compat_CB (W : WindowProduct s) (X : WindowParam s) (a : Parameters) (q : Page s × I)
    (h : cofaceRealize s a = windowRealize W X q) :
    ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) := by
  set x := W.Φ (X.Ξ q) with hx
  have hb : ((target s true s a).1 : ℂ) = (x : ℝ × ℂ).2 := congrArg (fun y : BoundarySphere 1 => (y.val.1 : ℂ)) h
  have hn : ((target s true s a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (x : ℝ × ℂ).1 : Circle) : ℂ) := congrArg (fun y : BoundarySphere 1 => (y.val.2 : ℂ)) h
  have hx1 : (x : ℝ × ℂ).1 ∈ TargetWindowProduct.windowInterval := x.2.1
  -- the transverse parameter is on the lateral surface
  have hz : ‖(a.2 : ℂ)‖ = 2 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 a.2.2) ?_
    by_contra hlt
    rw [not_le] at hlt
    apply x.2.2.2
    refine ⟨parameterGauge true false (parameterGauge true s a), ?_, ?_, ?_⟩
    · rw [TargetWindowProduct.norm_parameterGauge_snd, TargetWindowProduct.norm_parameterGauge_snd]; exact hlt
    · rw [TargetWindowProduct.target_reparametrize]; exact hb
    · rw [TargetWindowProduct.target_reparametrize]; exact hn
  rcases window_longitude s a hx1 hn with ⟨u, h1, h2, hu⟩ | ⟨σ', h1, h2, hσ⟩
  · -- the floor band
    have ha : a = (((u : ℝ) : Real.Angle), a.2) := Prod.ext hu rfl
    have hbp := bandPar_mem s hz h1 h2
    obtain ⟨tb, tn⟩ := target_floorBand s a.2 u hbp
    rw [← ha] at tb tn
    have hlev : TorusCore.bandLev (bandPar s a.2 u) = (x : ℝ × ℂ).1 :=
      TargetWindowProduct.circle_exp_injective_window (TargetWindowProduct.bandLev_mem_windowInterval hbp) hx1
        (normal_exp_eq (tn.symm.trans hn))
    have hfx : ((⟨TorusCore.bandPt (xor s true) (bandPar s a.2 u), Or.inr ⟨_, hbp, rfl⟩⟩ :
        TorusCore.floorSurf (xor s true)) : ℝ × ℂ) = (x : ℝ × ℂ) := Prod.ext hlev (tb.symm.trans hb)
    have hq' := window_floor W X _ hfx
    have hm := floorSurfHomeo_band (s := s) hbp
    have hmm : TorusCore.floorSurfHomeo (xor s true) ⟨TorusCore.bandPt (xor s true) (bandPar s a.2 u),
        Or.inr ⟨_, hbp, rfl⟩⟩ = ⟨TorusCore.bandChart (xor s true) (bandPar s a.2 u),
          hm ▸ (TorusCore.floorSurfHomeo (xor s true) _).2⟩ := Subtype.ext hm
    rw [hq', hmm]
    conv_lhs => rw [ha]
    exact (floor_band s (kW0 s) (hRegion s) hz h1 h2 _).symm
  · -- the ceiling band
    set p : ℝ × ℂ := (σ', Complex.exp ((((-2) * (σ' + 3 / 8) : ℝ) : ℂ) * Complex.I) * gaugeNormal s a.2) with hpdef
    have hp : p ∈ TorusCore.Bpar := by
      refine ⟨h1, h2, ?_⟩
      show ‖Complex.exp _ * gaugeNormal s a.2‖ = 2
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_gaugeNormal, hz]
    have hgz : gaugeNormal s a.2 = Complex.exp (((2 * (p.1 + 3 / 8) : ℝ) : ℂ) * Complex.I) * p.2 := by
      show _ = Complex.exp (((2 * (σ' + 3 / 8) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((((-2) * (σ' + 3 / 8) : ℝ) : ℂ) * Complex.I) * gaugeNormal s a.2)
      rw [← mul_assoc, ← Complex.exp_add,
        show (((2 * (σ' + 3 / 8) : ℝ) : ℂ) * Complex.I + ((((-2) * (σ' + 3 / 8) : ℝ) : ℂ) * Complex.I)) = 0 by
          push_cast; ring,
        Complex.exp_zero, one_mul]
    have ha : a = ((((p.1 + 3 / 8 : ℝ)) : Real.Angle), a.2) := Prod.ext hσ rfl
    obtain ⟨tb, tn⟩ := target_ceilBand s hp hgz
    rw [← ha] at tb tn
    have hlev : (TargetWindowProduct.windowR s (TorusCore.bandPt (xor s true) p)).1 = (x : ℝ × ℂ).1 :=
      TargetWindowProduct.circle_exp_injective_window
        (TargetWindowProduct.windowR_interval s (TargetWindowProduct.bandLev_mem_windowInterval hp)) hx1
        (normal_exp_eq (tn.symm.trans hn))
    have hfx : TargetWindowProduct.windowR s ((⟨TorusCore.bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩ :
        TorusCore.floorSurf (xor s true)) : ℝ × ℂ) = (x : ℝ × ℂ) := Prod.ext hlev (tb.symm.trans hb)
    have hq' := window_ceil W X _ hfx
    have hm : (rhoHomeo s ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true)
        ⟨TorusCore.bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩)) : Tor) = TorusCore.bandChart (xor s true) p := by
      rw [Homeomorph.apply_symm_apply]; exact floorSurfHomeo_band hp
    rw [hq']
    conv_lhs => rw [ha]
    exact (ceil_band s (kW0 s) (hRegion s) hp hm hgz).symm

/-- **All seams agree.** -/
theorem compat (W : WindowProduct s) (X : WindowParam s) :
    ∀ p p' : Piece s, Etgt W X p = Etgt W X p' → Gsrc s p = Gsrc s p' := by
  have hPC : ∀ (a : FiniteKinkPorts.OuterTorus 1) (b : Parameters), parentOuter a ≠ cofaceRealize s b :=
    fun a b h => target_ne_parentOuter s true s b a (congrArg Subtype.val h).symm
  rintro (a | a | a | a) (b | b | b | b) h
  · rw [parentOuter_injective h]
  · exact (hPC a b h).elim
  · exact compat_PN a b h
  · exact compat_PB W X a b h
  · exact (hPC b a h.symm).elim
  · rw [injective_target s true s (congrArg Subtype.val h)]
  · exact compat_CN a b h
  · exact compat_CB W X a b h
  · exact (compat_PN b a h.symm).symm
  · exact (compat_CN b a h.symm).symm
  · rw [slabRealize_injective s h]
  · exact compat_NB W X a b h
  · exact (compat_PB W X b a h.symm).symm
  · exact (compat_CB W X b a h.symm).symm
  · exact (compat_NB W X b a h.symm).symm
  · rw [windowRealize_injective W X h]

/-! ### The gluing map -/

/-- **The gluing map `χ`.** It is continuous, with `χ ∘ Etgt = Gsrc` on all four pieces. -/
theorem exists_chi (W : WindowProduct s) (X : WindowParam s) :
    ∃ χ : BoundarySphere 1 → GeneratorRadiusChange.Filled s (rho_protected s),
      Continuous χ ∧ ∀ p, χ (Etgt W X p) = Gsrc s p :=
  exists_glue (continuous_Etgt W X) (continuous_Gsrc s) (surjective_Etgt W X) (compat W X)

end Chi

end Poincare4D.ActualBoundaryPsi
