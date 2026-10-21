import ActualBoundaryPsiSourceSep

/-!
# CP2.10 and CP3: the boundary identification ψ (conditional on Codex's window product)

Same task (CL-ACTUAL-BOUNDARY-PSI), `CP2-GLUING-DESIGN.md` step 7, and CP3.

* **`sep`**: equal sources have equal targets, `Gsrc p = Gsrc p' → Etgt p = Etgt p'`. On each piece `Gsrc` is
  injective. Across pieces the source separation of receipt 102 shows that the target point lies on the other target
  piece too. The seams `compat` of receipt 101 and the injectivity of that piece then finish.
* **`Gsrc_mem`**: every source value is on the small boundary (`lowerS_mem_radiusBoundary`, `slabMap_not_tube`,
  `windowCol_tube_closed`). **`Gsrc_surj`**: every small-boundary point is a source value (`sourceCover`,
  `slab_eq_slabPoint`).
* **`exists_psi_small`**: the glued `χ` is a continuous bijection from the compact `BoundarySphere 1` onto the small
  boundary, so a homeomorphism. Its inverse sends `smallSourceOuter a ↦ parentOuter a` and
  `smallSourceCoface a ↦ target s true s a`.
* **`exists_actual_boundary_psi_of`**: `ψ := (actualSmallBoundaryHomeomorph s).trans ψ_small` on the FIXED original
  actual boundary. It preserves the whole parent torus, `ψ (outerIn a) = parentOuter a`, and sends the whole coface
  to the corrected zero-framed target. The gauge is computed: `reverseLongitude = true`, `reverseNormal = s`, for
  both signs.
* **`corrected_signed_framed_checkpoint_of`**: `CorrectedSignedFramedCheckpoint true` via the existing bridge
  `framedFaceStatement_of_filledBoundary`.

**Status.** Every statement takes Codex's window product as a hypothesis: `TargetWindowProduct.FullProductExists s`,
the typed contract of `CX-CLAUDE-TARGET-WINDOW-PRODUCT`. It is still OPEN, and nothing here proves, assumes as an
axiom, or replaces it. All other inputs are proved: E1, E2 (`isoRel_mono`, `Ξ`), the source and target covers, all
seams and the separation.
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

variable {s : Bool}

section Assembly

open Poincare4D.BingShrinking.Whitehead

/-! ### Injectivity of the source values on each piece -/

variable (s) in
theorem smallOuterVal_injective : Function.Injective (fun a => ((smallSourceOuter s a :
    radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s))) :=
  Subtype.val_injective.comp (smallSourceOuter_injective s)

variable (s) in
theorem smallCofaceVal_injective : Function.Injective (fun a => ((smallSourceCoface s a :
    radiusBoundary s (rho_pos s) (rho_protected s)) : GeneratorRadiusChange.Filled s (rho_protected s))) :=
  Subtype.val_injective.comp (smallSourceCoface_injective s)

variable (s) in
theorem windowSrc_injective : Function.Injective (fun q : Page s × I =>
    lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) :=
  (lowerS_injective s).comp (Subtype.val_injective.comp (injective_windowCol s))

variable (s) in
theorem slabSrc_injective : Function.Injective (fun p : slabDomain s =>
    slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) := by
  intro p p' h
  obtain ⟨h1, h2⟩ := slabPoint_injOn s _ p.2 p'.2 h
  exact Subtype.ext (Prod.ext h1 h2)

theorem eq_of_base_normal {y y' : BoundarySphere 1} (hb : (y.val.1 : ℂ) = (y'.val.1 : ℂ))
    (hn : (y.val.2 : ℂ) = (y'.val.2 : ℂ)) : y = y' :=
  Subtype.ext (Prod.ext (Subtype.ext hb) (Subtype.ext hn))

/-! ### Window points over the floor and the ceiling surfaces -/

theorem windowRealize_floorSurf (W : WindowProduct s) (X : WindowParam s) (f : TorusCore.floorSurf (xor s true)) :
    ((windowRealize W X (X.Ξ.symm (TorusCore.floorSurfHomeo (xor s true) f, 0))).val.1 : ℂ) = (f : ℝ × ℂ).2 ∧
    ((windowRealize W X (X.Ξ.symm (TorusCore.floorSurfHomeo (xor s true) f, 0))).val.2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (f : ℝ × ℂ).1 : Circle) : ℂ) := by
  rw [windowRealize_base, windowRealize_normal, Homeomorph.apply_symm_apply, W.floor, Homeomorph.symm_apply_apply]
  exact ⟨rfl, rfl⟩

theorem windowRealize_ceilSurf (W : WindowProduct s) (X : WindowParam s) (f : TorusCore.floorSurf (xor s true)) :
    ((windowRealize W X (X.Ξ.symm ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true) f), 1))).val.1 : ℂ) =
      (TargetWindowProduct.windowR s (f : ℝ × ℂ)).2 ∧
    ((windowRealize W X (X.Ξ.symm ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true) f), 1))).val.2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp (TargetWindowProduct.windowR s (f : ℝ × ℂ)).1 : Circle) : ℂ) := by
  rw [windowRealize_base, windowRealize_normal, Homeomorph.apply_symm_apply, W.ceil, rhoSurf_eq,
    Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-! ### Separation across the pieces -/

/-- Parent and slab. -/
theorem sep_PN (a : FiniteKinkPorts.OuterTorus 1) (p : slabDomain s)
    (h : ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) :
    parentOuter a = slabRealize s p := by
  have hθ : (p : ℝ × ℂ).1 ∈ levelRange := p.2.1
  have hq : (p : ℝ × ℂ).2 ∈ levelPants s (p : ℝ × ℂ).1 := p.2.2
  have hm := levelNormal_mem_refPants s _ hq
  set k := (lamNMap s (kW0 s) (hRegion s)).toFun (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) with hkdef
  have hk : slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2 =
      lowerS s ((slabMap s (p : ℝ × ℂ).1 k : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
        GlobalSelfPlumbing.Space s) := rfl
  have hout := outer_eq_lowerS s (h.trans hk)
  have hout' : ((pageStr s (p : ℝ × ℂ).1 k : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∈ outerRegion s :=
    flow_mem_outer s _ hout
  obtain ⟨x, hx, hpx⟩ := page_outer s hout'
  have hnr : pageStr s (p : ℝ × ℂ).1 k ∉ range (pageChart s) := outerPage_not_mem_range s hx _ hpx
  have hk' : k ∉ range (pageChart s) := fun h' => hnr ((pageStr_mem_range_iff s _ k).2 h')
  rw [pageStr_of_not_mem s _ hk'] at hpx
  have hxm : x ∈ refPants := by rw [← floorPage_eq_refPants]; exact outer_mem_floorPage hx
  have hΛ : (lamNMap s (kW0 s) (hRegion s)).toFun (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) =
      (lamNMap s (kW0 s) (hRegion s)).toFun x :=
    Subtype.ext (hpx.trans ((lamNMap s (kW0 s) (hRegion s)).outer x hx).symm)
  have hlq := (lamNMap s (kW0 s) (hRegion s)).injOn hm hxm hΛ
  have hqx : (p : ℝ × ℂ).2 = x := (levelNormal_bijective s _).injective
    (hlq.trans (levelNormal_of_far s _ (by rw [hx]; norm_num)).symm)
  have hq8 : ‖(p : ℝ × ℂ).2‖ = 8 := hqx ▸ hx
  have he : parentOuter (outerParam (p : ℝ × ℂ).1 hq8) = slabRealize s p := eq_of_base_normal rfl rfl
  have hc := compat_PN (outerParam (p : ℝ × ℂ).1 hq8) p he
  have ha : a = outerParam (p : ℝ × ℂ).1 hq8 := smallOuterVal_injective s (h.trans hc.symm)
  rw [ha]; exact he

/-- Parent and window. -/
theorem sep_PB (W : WindowProduct s) (X : WindowParam s) (a : FiniteKinkPorts.OuterTorus 1) (q : Page s × I)
    (h : ((smallSourceOuter s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) :
    parentOuter a = windowRealize W X q := by
  have hout := outer_eq_lowerS s h
  have hout' : ((q.1 : Page s) : GlobalPlumbingBoundaryDefs.BoundarySpace s) ∈ outerRegion s := flow_mem_outer s _ hout
  obtain ⟨x, hx, hpx⟩ := page_outer s hout'
  have hq1 : q.1 = lamN s (kW0 s) (hRegion s) x :=
    Subtype.ext (hpx.trans ((lamNMap s (kW0 s) (hRegion s)).outer x hx).symm)
  have hq8 := outer_mem_floorPage hx
  set f : TorusCore.floorSurf (xor s true) := ⟨(TorusCore.thF', x), floorSurf_page_mem hq8⟩ with hf
  have hm := floorSurfHomeo_page (s := s) hq8
  have hmT : TorusCore.floorChart x ∈ torSurf := hm ▸ (TorusCore.floorSurfHomeo (xor s true) f).2
  have hA : Achart s (kW0 s) (hRegion s) q.1 = TorusCore.floorSurfHomeo (xor s true) f := by
    rw [hq1, ← Achart_symm_outer s (kW0 s) (hRegion s) hx hmT, Homeomorph.apply_symm_apply]
    exact (Subtype.ext hm).symm
  have hΞ : X.Ξ q = (TorusCore.floorSurfHomeo (xor s true) f, q.2) := by
    have hc := X.corner q.1 (by rw [hA, hm]; exact floorChart_outer_mem hx) q.2
    rw [hA] at hc
    exact hc
  have hout2 := W.outer f hx q.2
  have he : parentOuter (outerParam (TorusCore.thF' + (q.2 : ℝ) / 2) hx) = windowRealize W X q := by
    apply eq_of_base_normal
    · show x = (W.Φ (X.Ξ q) : ℝ × ℂ).2
      rw [hΞ, hout2]
    · show GlobalSelfPlumbing.normalRadius • ((Circle.exp (TorusCore.thF' + (q.2 : ℝ) / 2) : Circle) : ℂ) =
        GlobalSelfPlumbing.normalRadius • ((Circle.exp (W.Φ (X.Ξ q) : ℝ × ℂ).1 : Circle) : ℂ)
      rw [hΞ, hout2]
  have hc := compat_PB W X _ q he
  have ha : a = outerParam (TorusCore.thF' + (q.2 : ℝ) / 2) hx := smallOuterVal_injective s (h.trans hc.symm)
  rw [ha]; exact he

/-- Coface and slab. -/
theorem sep_CN (a : Parameters) (p : slabDomain s)
    (h : ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) :
    cofaceRealize s a = slabRealize s p := by
  have hθ : (p : ℝ × ℂ).1 ∈ levelRange := p.2.1
  have hq : (p : ℝ × ℂ).2 ∈ levelPants s (p : ℝ × ℂ).1 := p.2.2
  have hm := levelNormal_mem_refPants s _ hq
  set k := (lamNMap s (kW0 s) (hRegion s)).toFun (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) with hkdef
  have hk : slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2 =
      lowerS s ((slabMap s (p : ℝ × ℂ).1 k : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
        GlobalSelfPlumbing.Space s) := rfl
  obtain ⟨hz, hP⟩ := coface_eq_lowerS s (h.trans hk)
  have hP' : slabMap s (p : ℝ × ℂ).1 k = tubeAt s (loopOf a.2 hz) (rho s • ((a.1.toCircle : Circle) : ℂ))
      (norm_rho_toCircle_le s a.1) := Subtype.ext hP
  have hkept : k ∈ keptPage s := (lamNMap s (kW0 s) (hRegion s)).mem_kept _ hm
  rcases slabMap_tube_closed s hθ hkept _ _ _ (norm_rho_toCircle s a.1).le hP' with hR | hL
  · -- the right band edge: arc III
    have hΛ : (lamNMap s (kW0 s) (hRegion s)).toFun (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) =
        (lamNMap s (kW0 s) (hRegion s)).toFun (refHoleIII s s a.2) :=
      hR.trans ((lamNMap s (kW0 s) (hRegion s)).holeIII a.2 hz).symm
    have hlq := (lamNMap s (kW0 s) (hRegion s)).injOn hm (refHoleIII_mem (s := s) s a.2 hz) hΛ
    have hq' : (p : ℝ × ℂ).2 = ((target s true s (((vR (p : ℝ × ℂ).1 : ℝ) : Real.Angle), a.2)).1 : ℂ) :=
      (levelNormal_bijective s _).injective (hlq.trans (levelNormal_arcIII s s hθ a.2).symm)
    have he : cofaceRealize s (((vR (p : ℝ × ℂ).1 : ℝ) : Real.Angle), a.2) = slabRealize s p :=
      eq_of_base_normal hq'.symm (target_normal_arcIII s s hθ a.2)
    have hc := compat_CN _ p he
    have ha : a = (((vR (p : ℝ × ℂ).1 : ℝ) : Real.Angle), a.2) := smallCofaceVal_injective s (h.trans hc.symm)
    rw [ha]; exact he
  · -- the left band edge: arc I
    have hΛ : (lamNMap s (kW0 s) (hRegion s)).toFun (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) =
        (lamNMap s (kW0 s) (hRegion s)).toFun (refHoleI s s a.2) :=
      hL.trans ((lamNMap s (kW0 s) (hRegion s)).holeI a.2 hz).symm
    have hlq := (lamNMap s (kW0 s) (hRegion s)).injOn hm (refHoleI_mem (s := s) s a.2 hz) hΛ
    have hq' : (p : ℝ × ℂ).2 =
        ((target s true s (((Real.pi - vL (p : ℝ × ℂ).1 : ℝ) : Real.Angle), a.2)).1 : ℂ) :=
      (levelNormal_bijective s _).injective (hlq.trans (levelNormal_arcI s s hθ a.2).symm)
    have he : cofaceRealize s (((Real.pi - vL (p : ℝ × ℂ).1 : ℝ) : Real.Angle), a.2) = slabRealize s p :=
      eq_of_base_normal hq'.symm (target_normal_arcI s s hθ a.2)
    have hc := compat_CN _ p he
    have ha : a = (((Real.pi - vL (p : ℝ × ℂ).1 : ℝ) : Real.Angle), a.2) :=
      smallCofaceVal_injective s (h.trans hc.symm)
    rw [ha]; exact he

/-- Coface and window. -/
theorem sep_CB (W : WindowProduct s) (X : WindowParam s) (a : Parameters) (q : Page s × I)
    (h : ((smallSourceCoface s a : radiusBoundary s (rho_pos s) (rho_protected s)) :
      GeneratorRadiusChange.Filled s (rho_protected s)) =
      lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) :
    cofaceRealize s a = windowRealize W X q := by
  obtain ⟨hz, hcase⟩ := coface_window_longitude s h
  obtain ⟨q', hq'⟩ : ∃ q', cofaceRealize s a = windowRealize W X q' := by
    rcases hcase with ⟨u, h1, h2, hu⟩ | ⟨u, h1, h2, hu⟩
    · -- the floor band
      have ha : a = (((u : ℝ) : Real.Angle), a.2) := Prod.ext hu rfl
      have hbp := bandPar_mem s hz h1 h2
      obtain ⟨tb, tn⟩ := target_floorBand s a.2 u hbp
      rw [← ha] at tb tn
      set f : TorusCore.floorSurf (xor s true) :=
        ⟨TorusCore.bandPt (xor s true) (bandPar s a.2 u), Or.inr ⟨_, hbp, rfl⟩⟩ with hf
      refine ⟨X.Ξ.symm (TorusCore.floorSurfHomeo (xor s true) f, 0), ?_⟩
      obtain ⟨wb, wn⟩ := windowRealize_floorSurf W X f
      exact eq_of_base_normal (tb.trans wb.symm) (tn.trans wn.symm)
    · -- the ceiling band
      have hsI : TorusCore.sI ≤ u - 3 / 8 := by
        have : Real.pi - vL thC = (5 * Real.pi + 1 / 2) / 4 := by unfold vL; rw [thC_eq]; ring
        show (5 * Real.pi - 1) / 4 ≤ _
        linarith
      have hsIII : u - 3 / 8 ≤ TorusCore.sIII := by
        have : 2 * Real.pi + vR thC = (7 * Real.pi + 1) / 4 := by unfold vR; rw [thC_eq]; ring
        show _ ≤ (7 * Real.pi - 1 / 2) / 4
        linarith
      set p : ℝ × ℂ := (u - 3 / 8, Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) * gaugeNormal s a.2) with hpdef
      have hp : p ∈ TorusCore.Bpar := by
        refine ⟨hsI, hsIII, ?_⟩
        show ‖Complex.exp _ * gaugeNormal s a.2‖ = 2
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_gaugeNormal, hz]
      have hgz : gaugeNormal s a.2 = Complex.exp (((2 * (p.1 + 3 / 8) : ℝ) : ℂ) * Complex.I) * p.2 := by
        show _ = Complex.exp (((2 * (u - 3 / 8 + 3 / 8) : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((((-2) * u : ℝ) : ℂ) * Complex.I) * gaugeNormal s a.2)
        rw [← mul_assoc, ← Complex.exp_add,
          show (((2 * (u - 3 / 8 + 3 / 8) : ℝ) : ℂ) * Complex.I + ((((-2) * u : ℝ) : ℂ) * Complex.I)) = 0 by
            push_cast; ring,
          Complex.exp_zero, one_mul]
      have ha : a = ((((p.1 + 3 / 8 : ℝ)) : Real.Angle), a.2) :=
        Prod.ext (by rw [hu]; congr 1; show u = u - 3 / 8 + 3 / 8; ring) rfl
      obtain ⟨tb, tn⟩ := target_ceilBand s hp hgz
      rw [← ha] at tb tn
      set f : TorusCore.floorSurf (xor s true) := ⟨TorusCore.bandPt (xor s true) p, Or.inr ⟨p, hp, rfl⟩⟩ with hf
      refine ⟨X.Ξ.symm ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true) f), 1), ?_⟩
      obtain ⟨wb, wn⟩ := windowRealize_ceilSurf W X f
      exact eq_of_base_normal (tb.trans wb.symm) (tn.trans wn.symm)
  have hc := compat_CB W X a q' hq'
  have hqq : q' = q := windowSrc_injective s (hc.symm.trans h)
  rw [hq', hqq]

/-- Slab and window. -/
theorem sep_NB (W : WindowProduct s) (X : WindowParam s) (p : slabDomain s) (q : Page s × I)
    (h : slabPoint s (lamNMap s (kW0 s) (hRegion s)) (p : ℝ × ℂ).1 (p : ℝ × ℂ).2 =
      lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s)) :
    slabRealize s p = windowRealize W X q := by
  have hθ : (p : ℝ × ℂ).1 ∈ levelRange := p.2.1
  have hq : (p : ℝ × ℂ).2 ∈ levelPants s (p : ℝ × ℂ).1 := p.2.2
  set k := (lamNMap s (kW0 s) (hRegion s)).toFun (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2) with hkdef
  have h' : slabMap s (p : ℝ × ℂ).1 k = windowCol s q := Subtype.ext (lowerS_injective s h)
  obtain ⟨q', hq'⟩ : ∃ q', slabRealize s p = windowRealize W X q' := by
    rcases slab_eq_window s hθ k q h' with ⟨e1, _⟩ | ⟨e1, _⟩
    · -- the floor
      have hq1 : (p : ℝ × ℂ).2 ∈ TorusCore.floorPage := by
        have := hq; rw [e1, thF_eq, ← TorusCore.thF'.eq_def, levelPants_floor] at this; exact this
      set f : TorusCore.floorSurf (xor s true) := ⟨(TorusCore.thF', (p : ℝ × ℂ).2), floorSurf_page_mem hq1⟩ with hf
      refine ⟨X.Ξ.symm (TorusCore.floorSurfHomeo (xor s true) f, 0), ?_⟩
      obtain ⟨wb, wn⟩ := windowRealize_floorSurf W X f
      refine eq_of_base_normal wb.symm (wn.trans ?_).symm
      show _ = GlobalSelfPlumbing.normalRadius • ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ)
      rw [e1]; rfl
    · -- the ceiling
      rw [e1] at hq
      obtain ⟨hq1, hRq⟩ := levelPants_ceiling s hq
      set q₁ := -TorusCore.bconj (xor s true) Complex.I * (p : ℝ × ℂ).2 with hq₁
      set f : TorusCore.floorSurf (xor s true) := ⟨(TorusCore.thF', q₁), floorSurf_page_mem hq1⟩ with hf
      refine ⟨X.Ξ.symm ((rhoHomeo s).symm (TorusCore.floorSurfHomeo (xor s true) f), 1), ?_⟩
      obtain ⟨wb, wn⟩ := windowRealize_ceilSurf W X f
      refine eq_of_base_normal (Eq.symm (wb.trans ?_)) (Eq.symm (wn.trans ?_))
      · show TorusCore.bconj (xor s true) Complex.I * q₁ = _
        rw [← Rq_eq, hRq]; rfl
      · show GlobalSelfPlumbing.normalRadius • ((Circle.exp (4 * Real.pi - TorusCore.thF') : Circle) : ℂ) =
          GlobalSelfPlumbing.normalRadius • ((Circle.exp (p : ℝ × ℂ).1 : Circle) : ℂ)
        rw [e1, thC_eq, show 4 * Real.pi - TorusCore.thF' = 1 / 4 + 2 * Real.pi by unfold TorusCore.thF'; ring,
          Circle.exp_add_two_pi]
  have hc := compat_NB W X p q' hq'
  have hqq : q' = q := windowSrc_injective s (hc.symm.trans h)
  rw [hq', hqq]

/-- **Equal sources have equal targets.** -/
theorem sep (W : WindowProduct s) (X : WindowParam s) :
    ∀ p p' : Piece s, Gsrc s p = Gsrc s p' → Etgt W X p = Etgt W X p' := by
  rintro (a | a | a | a) (b | b | b | b) h
  · rw [smallOuterVal_injective s h]
  · exact (smallSourceOuter_ne_smallSourceCoface s a b (Subtype.ext h)).elim
  · exact sep_PN a b h
  · exact sep_PB W X a b h
  · exact (smallSourceOuter_ne_smallSourceCoface s b a (Subtype.ext h.symm)).elim
  · rw [smallCofaceVal_injective s h]
  · exact sep_CN a b h
  · exact sep_CB W X a b h
  · exact (sep_PN b a h.symm).symm
  · exact (sep_CN b a h.symm).symm
  · rw [slabSrc_injective s h]
  · exact sep_NB W X a b h
  · exact (sep_PB W X b a h.symm).symm
  · exact (sep_CB W X b a h.symm).symm
  · exact (sep_NB W X b a h.symm).symm
  · rw [windowSrc_injective s h]

/-! ### The source values fill exactly the small boundary -/

variable (s) in
/-- **Every source value is on the small boundary.** -/
theorem Gsrc_mem (p : Piece s) : Gsrc s p ∈ radiusBoundary s (rho_pos s) (rho_protected s) := by
  rcases p with a | a | p | q
  · exact (smallSourceOuter s a).2
  · exact (smallSourceCoface s a).2
  · show lowerS s ((slabMap s (p : ℝ × ℂ).1 ((lamNMap s (kW0 s) (hRegion s)).toFun
      (levelNormal s (p : ℝ × ℂ).1 (p : ℝ × ℂ).2)) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
        GlobalSelfPlumbing.Space s) ∈ _
    apply lowerS_mem_radiusBoundary s
    intro z w hw2 hlt hEq
    exact slabMap_not_tube s p.2.1 ((lamNMap s (kW0 s) (hRegion s)).mem_kept _
      (levelNormal_mem_refPants s _ p.2.2)) z w hlt hEq
  · show lowerS s ((windowCol s q : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈ _
    apply lowerS_mem_radiusBoundary s
    intro z w hw2 hlt hEq
    have := (windowCol_tube_closed s q z w hw2 hlt.le hEq).1
    linarith

variable (s) in
/-- **Every small-boundary point is a source value.** -/
theorem Gsrc_surj (y : GeneratorRadiusChange.Filled s (rho_protected s))
    (hy : y ∈ radiusBoundary s (rho_pos s) (rho_protected s)) : ∃ p, Gsrc s p = y := by
  rcases sourceCover s y hy with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨θ, hθ, k, hk, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr (Sum.inl a), rfl⟩
  · obtain ⟨q, hq, he⟩ := slab_eq_slabPoint s (kW0 s) (hRegion s) hk
    exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨(θ, q), hθ, hq⟩)), he.symm⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr q)), rfl⟩

/-! ### The small boundary identification -/

/-- **The small boundary identification `ψ_small`**, from the window product data. -/
theorem exists_psi_small (W : WindowProduct s) :
    ∃ ψ : radiusBoundary s (rho_pos s) (rho_protected s) ≃ₜ BoundarySphere 1,
      (∀ a, ψ (smallSourceOuter s a) = parentOuter a) ∧
      (∀ a, (ψ (smallSourceCoface s a) : CompactHandle 1) = target s true s a) := by
  obtain ⟨X⟩ := nonempty_windowParam s
  obtain ⟨χ, hχc, hχ⟩ := exists_chi W X
  have hmem : ∀ y, χ y ∈ radiusBoundary s (rho_pos s) (rho_protected s) := by
    intro y
    obtain ⟨p, rfl⟩ := surjective_Etgt W X y
    rw [hχ]
    exact Gsrc_mem s p
  let χ' : BoundarySphere 1 → radiusBoundary s (rho_pos s) (rho_protected s) := fun y => ⟨χ y, hmem y⟩
  have hc' : Continuous χ' := hχc.subtype_mk _
  have hinj : Function.Injective χ' := fun y y' he =>
    glue_injective (surjective_Etgt W X) (sep W X) hχ (congrArg Subtype.val he)
  have hsurj : Function.Surjective χ' := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp⟩ := Gsrc_surj s y hy
    exact ⟨Etgt W X p, Subtype.ext ((hχ p).trans hp)⟩
  have : CompactSpace (BoundarySphere 1) :=
    Function.Surjective.compactSpace (continuous_Etgt W X) (surjective_Etgt W X)
  let H : BoundarySphere 1 ≃ₜ radiusBoundary s (rho_pos s) (rho_protected s) :=
    hc'.homeoOfEquivCompactToT2 (f := Equiv.ofBijective χ' ⟨hinj, hsurj⟩)
  have hHo : ∀ a, H (parentOuter a) = smallSourceOuter s a := fun a => Subtype.ext (hχ (Sum.inl a))
  have hHc : ∀ a, H (cofaceRealize s a) = smallSourceCoface s a := fun a => Subtype.ext (hχ (Sum.inr (Sum.inl a)))
  refine ⟨H.symm, fun a => ?_, fun a => ?_⟩
  · rw [Homeomorph.symm_apply_eq, hHo]
  · have : H.symm (smallSourceCoface s a) = cofaceRealize s a := by rw [Homeomorph.symm_apply_eq, hHc]
    rw [this]
    rfl

/-! ### The actual boundary identification ψ and CP3 -/

variable (s) in
/-- **The actual boundary identification ψ, with the computed gauge `reverseLongitude = true`,
`reverseNormal = s`**, from Codex's window product. -/
theorem exists_actual_boundary_psi_gauge (hΦ : TargetWindowProduct.FullProductExists s) :
    ∃ ψ : actualBoundary s ≃ₜ BoundarySphere 1,
      (∀ a : FiniteKinkPorts.OuterTorus 1, ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a) ∧
      (∀ a : Parameters, (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) =
        cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge true s a))) := by
  obtain ⟨W⟩ := nonempty_windowProduct s hΦ
  obtain ⟨ψs, hP, hC⟩ := exists_psi_small W
  refine ⟨(actualSmallBoundaryHomeomorph s).trans ψs, fun a => ?_, fun a => ?_⟩
  · show ψs (actualSmallBoundaryHomeomorph s (sourceOuter s a)) = parentOuter a
    rw [actualSmallBoundaryHomeomorph_sourceOuter]
    exact hP a
  · show (ψs (actualSmallBoundaryHomeomorph s (sourceCoface s a)) : CompactHandle 1) = _
    rw [actualSmallBoundaryHomeomorph_sourceCoface]
    exact hC a

variable (s) in
/-- **`exists_actual_boundary_psi` at one sign**, conditional on Codex's window product at that sign. -/
theorem exists_actual_boundary_psi_of (hΦ : TargetWindowProduct.FullProductExists s) :
    ∃ (reverseLongitude reverseNormal : Bool) (ψ : actualBoundary s ≃ₜ BoundarySphere 1),
      (∀ a : FiniteKinkPorts.OuterTorus 1, ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a) ∧
      (∀ a : Parameters, (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) =
        cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge reverseLongitude reverseNormal a))) :=
  ⟨true, s, exists_actual_boundary_psi_gauge s hΦ⟩

/-- **The BRIEF's main theorem `exists_actual_boundary_psi`**, conditional on Codex's window product
`FullProductExists` at both signs. -/
theorem exists_actual_boundary_psi_of_product (hΦ : ∀ s : Bool, TargetWindowProduct.FullProductExists s) :
    ∀ s : Bool, ∃ (reverseLongitude reverseNormal : Bool) (ψ : actualBoundary s ≃ₜ BoundarySphere 1),
      (∀ a : FiniteKinkPorts.OuterTorus 1, ψ ⟨_, filledToSingle_outerIn_mem s a⟩ = parentOuter a) ∧
      (∀ a : Parameters, (ψ ⟨_, filledToSingle_coface_mem s a⟩ : CompactHandle 1) =
        cofaceParam 1 (signedTubeParam₀ (xor s true) (parameterGauge reverseLongitude reverseNormal a))) :=
  fun s => exists_actual_boundary_psi_of s (hΦ s)

/-- **CP3: `corrected_signed_framed_checkpoint`**, through the existing bridge `framedFaceStatement_of_filledBoundary`,
conditional on Codex's window product at both signs. -/
theorem corrected_signed_framed_checkpoint_of_product
    (hΦ : ∀ s : Bool, TargetWindowProduct.FullProductExists s) : CorrectedSignedFramedCheckpoint true := by
  intro s
  obtain ⟨rL, rN, ψ, hP, hC⟩ := exists_actual_boundary_psi_of s (hΦ s)
  exact ⟨rL, rN, framedFaceStatement_of_filledBoundary s _ ψ hP hC⟩

end Assembly

end Poincare4D.ActualBoundaryPsi
