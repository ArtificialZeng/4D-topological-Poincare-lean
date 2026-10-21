import ActualBoundaryPsiTargetCover
import Poincare4D.CutCocoreCoordinates

/-!
# CP2.6: tools for the global gluing

Same task (CL-ACTUAL-BOUNDARY-PSI), `CP2-GLUING-DESIGN.md`.

* **`exists_glue`**: a continuous surjection `E : K → Y` from a compact space onto a Hausdorff space is a quotient map.
  So a continuous `G : K → Z` that is constant on the fibres of `E` descends to a continuous `χ : Y → Z` with
  `χ ∘ E = G`. `glue_injective`: if moreover `G p = G p' → E p = E p'`, then `χ` is injective.
* **`lowerS_mem_radiusBoundary`**: the lower point of a plumbing-boundary point is on the small filled boundary, unless
  the plumbing point is in the OPEN small tube. This is the converse of the lower half of `radiusBoundary_cases`. It
  uses the library fibres of the ball fold, `ballCocore_mem_sphere` and `cutBall_boundary_iff`.
* The small filling is Hausdorff (`t2Space_filled`, via the existing cancellation homeomorphism).
* The forced small pieces are injective and disjoint: `smallSourceOuter_injective`, `smallSourceCoface_injective`,
  `smallSourceOuter_ne_smallSourceCoface`, via Codex's transport `actualSmallBoundaryHomeomorph` and CP1.

Not claimed: the gluing map of ψ, its seams, its injectivity, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge
open Poincare4D.CassonDesignRealization.ArbitraryFinite (CompactHandle)

/-! ### Gluing through a compact parametrized cover -/

section Glue

variable {K Y Z : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]

/-- **Gluing through a compact cover.** A continuous surjection from a compact space onto a Hausdorff space is a
quotient map, so a continuous map constant on its fibres descends continuously. -/
theorem exists_glue {E : K → Y} {G : K → Z} (hE : Continuous E) (hG : Continuous G) (hs : Function.Surjective E)
    (hc : ∀ p p', E p = E p' → G p = G p') : ∃ χ : Y → Z, Continuous χ ∧ ∀ p, χ (E p) = G p := by
  have hχ : ∀ p, G (Function.surjInv hs (E p)) = G p := fun p => hc _ _ (Function.surjInv_eq hs (E p))
  refine ⟨fun y => G (Function.surjInv hs y), ?_, hχ⟩
  have hq := (hE.isClosedMap).isQuotientMap hE hs
  rw [hq.continuous_iff]
  have he : (fun y => G (Function.surjInv hs y)) ∘ E = G := funext hχ
  rw [he]
  exact hG

end Glue

/-- **Injectivity of the glued map** from the separation of the pieces. -/
theorem glue_injective {K Y Z : Type*} {E : K → Y} {G : K → Z} (hs : Function.Surjective E)
    (hsep : ∀ p p', G p = G p' → E p = E p') {χ : Y → Z} (hχ : ∀ p, χ (E p) = G p) : Function.Injective χ := by
  intro y y' h
  obtain ⟨p, rfl⟩ := hs y
  obtain ⟨p', rfl⟩ := hs y'
  rw [hχ, hχ] at h
  exact hsep p p' h


variable (s : Bool)

/-! ### The small filling is Hausdorff -/

instance t2Space_filled : T2Space (GeneratorRadiusChange.Filled s (rho_protected s)) :=
  (SingleKinkCancellation.cancellation s (rho_pos s) (rho_le_periodic s)).symm.t2Space

/-! ### Lower points on the small boundary -/

/-- **A plumbing-boundary point off the open small tube is on the small filled boundary.** -/
theorem lowerS_mem_radiusBoundary (P : GlobalPlumbingBoundaryDefs.BoundarySpace s)
    (hP : ∀ (z : loopCircle) (w : ℂ) (hw : ‖w‖ ≤ rhoTwo s), ‖w‖ < rho s → P ≠ tubeAt s z w hw) :
    lowerS s (P : GlobalSelfPlumbing.Space s) ∈ radiusBoundary s (rho_pos s) (rho_protected s) := by
  obtain ⟨x, hx⟩ := (CutParentBall.isQuotientMap_ballFold s).surjective (P : GlobalSelfPlumbing.Space s)
  have hlow : lowerS s (P : GlobalSelfPlumbing.Space s) = lowerPoint s (rho_le_periodic s) x := by
    rw [← hx]; rfl
  rw [hlow]
  refine (lower_mem_filledBoundary_iff s (rho_pos s) (rho_le_periodic s) x).2 ⟨?_, ?_, ?_⟩
  · by_cases hF : x ∈ feet s
    · rcases hF with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact mem_sphere_zero_iff_norm.1 (CutParentCocore.ballCocore_mem_sphere s false q)
      · exact mem_sphere_zero_iff_norm.1 (CutParentCocore.ballCocore_mem_sphere s true q)
    · have hcut : ActualParentKirbyBridge.fold s ((CutParentBall.homeomorph s).symm x) ∉
          ActualParentKirbyBridge.cutSet s := by
        rintro ⟨q, hq⟩
        have h1 : CutParentBall.ballFold s (CutParentBall.ballCocore s false q) = CutParentBall.ballFold s x := by
          rw [CutParentBall.ballFold_ballCocore]; exact hq
        rcases (CutParentBall.ballFold_eq_iff s _ x).1 h1 with he | ⟨q', ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · exact hF (Or.inl ⟨q, he⟩)
        · exact hF (Or.inr ⟨q', h3.symm⟩)
        · exact hF (Or.inl ⟨q', h3.symm⟩)
      have hb : ActualParentKirbyBridge.fold s ((CutParentBall.homeomorph s).symm x) ∈
          GlobalPlumbingBoundaryDefs.boundarySet s := by
        change CutParentBall.ballFold s x ∈ _
        rw [hx]; exact P.2
      have hsph := (CutFoldBoundaryHomeomorph.cutBall_boundary_iff s _ hcut).2 hb
      rw [Homeomorph.apply_symm_apply] at hsph
      exact mem_sphere_zero_iff_norm.1 hsph
  · intro b p hxp
    have hxe : x = CutParentBall.ballCocore s b p := Subtype.ext hxp
    have hc : ActualParentKirbyBridge.cocore s p ∈ GlobalPlumbingBoundaryDefs.boundarySet s := by
      rw [← CutParentBall.ballFold_ballCocore s b p, ← hxe, hx]; exact P.2
    exact (ActualParentKirbyBridge.cocore_mem_boundary_iff s p).1 hc
  · intro t w hw hxw
    have hxe : x = CutParentBall.ballTube s (t, w) :=
      Subtype.ext (hxw.trans (ActualCutGeneratorBallTube.ballTube_explicit s t w).symm)
    have hw2 : ‖(w : ℂ)‖ ≤ rhoTwo s := by unfold rhoTwo; linarith [rho_pos s]
    apply hP ((((3 / 4 + (t : ℝ)) : ℝ) : loopCircle)) (w : ℂ) hw2 hw
    apply Subtype.ext
    rw [← hx, hxe, CutParentBall.ballFold_ballTube]
    rfl

/-! ### The forced small pieces -/

theorem smallSourceOuter_injective : Function.Injective (smallSourceOuter s) := by
  intro a b h
  rw [← actualSmallBoundaryHomeomorph_sourceOuter, ← actualSmallBoundaryHomeomorph_sourceOuter] at h
  exact injective_sourceOuter s ((actualSmallBoundaryHomeomorph s).injective h)

theorem smallSourceCoface_injective : Function.Injective (smallSourceCoface s) := by
  intro a b h
  rw [← actualSmallBoundaryHomeomorph_sourceCoface, ← actualSmallBoundaryHomeomorph_sourceCoface] at h
  exact injective_sourceCoface s ((actualSmallBoundaryHomeomorph s).injective h)

theorem smallSourceOuter_ne_smallSourceCoface (a : FiniteKinkPorts.OuterTorus 1) (b : Parameters) :
    smallSourceOuter s a ≠ smallSourceCoface s b := by
  intro h
  rw [← actualSmallBoundaryHomeomorph_sourceOuter, ← actualSmallBoundaryHomeomorph_sourceCoface] at h
  exact sourceOuter_ne_sourceCoface s a b ((actualSmallBoundaryHomeomorph s).injective h)

theorem parentOuter_injective : Function.Injective parentOuter := by
  intro a b h
  have e := congrArg Subtype.val h
  have e1 := congrArg (fun p : CompactHandle 1 => ((p.1 : ℂ))) e
  have e2 := congrArg (fun p : CompactHandle 1 => p.2) e
  exact Prod.ext (Subtype.ext e1) e2

theorem continuous_parentOuter : Continuous parentOuter := by
  unfold parentOuter
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd

end Poincare4D.ActualBoundaryPsi
