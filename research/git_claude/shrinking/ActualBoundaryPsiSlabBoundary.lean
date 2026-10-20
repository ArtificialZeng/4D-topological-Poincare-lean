import ActualBoundaryPsiPantsBuild
import Poincare4D.FoldBoundaryRecognition

/-!
# E1.4: the big slab lies on the small filled boundary

Same task. `radiusBoundary` at `ρ` is the fixed filled boundary (receipt CP2, `ActualFilledCutBallBoundary`).
`lower_mem_radiusBoundary`: every plumbing boundary point off the OPEN `ρ`-tube is on it. The proof is through the
cut ball:
* a sub-tube point is a cell point with `‖w‖ = ρ`;
* a foot point has its co-core parameter on the co-core boundary;
* otherwise the cut-ball point is on the sphere by `cutBall_boundary_iff`.

`slabPoint_mem_radiusBoundary`: hence the big slab of receipts 53–57 lies on `radiusBoundary`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

section SlabBoundary

theorem rho_le_periodic : rho s ≤ ExplicitPeriodicTube.radius s :=
  ((rho_protected s).trans (ExplicitProtectedTube.radius_lt s)).le

/-- **Plumbing boundary points off the open `ρ`-tube are on the small filled boundary.** -/
theorem lower_mem_radiusBoundary (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)
    (hp : ∀ (z : loopCircle) (w : closedBall (0 : ℂ) (ExplicitPeriodicTube.radius s)), ‖(w : ℂ)‖ < rho s →
      p ≠ ExplicitPeriodicTube.tube s (z, w)) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
      radiusBoundary s (rho_pos s) (rho_protected s) := by
  obtain ⟨x, hx⟩ := (CutParentBall.isQuotientMap_ballFold s).surjective (p : GlobalSelfPlumbing.Space s)
  have hpB : (p : GlobalSelfPlumbing.Space s) ∈ GlobalPlumbingBoundaryDefs.boundarySet s := p.2
  have hgoal : adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
      (GeneratorRadiusChange.restrictedTube s (rho_protected s))
      ((p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      lowerPoint s (rho_le_periodic s) x := by
    unfold lowerPoint; rw [hx]; rfl
  rw [hgoal]
  change lowerPoint s (rho_le_periodic s) x ∈ filledBoundary s (rho_pos s) (rho_le_periodic s)
  by_cases hT : (x : StandardKirbyReference.E4) ∈ subTube s (rho s)
  · obtain ⟨t, w, hw, hxw⟩ := hT
    have hxe : x = CutParentBall.ballTube s (t, w) :=
      Subtype.ext (hxw.trans (ActualCutGeneratorBallTube.ballTube_explicit s t w).symm)
    subst hxe
    rw [lowerPoint_ballTube_mem_iff s (rho_pos s) (rho_le_periodic s) t w hw]
    by_contra hne
    have hlt : ‖(w : ℂ)‖ < rho s := lt_of_le_of_ne hw hne
    apply hp _ w hlt
    apply Subtype.ext
    rw [← hx, CutParentBall.ballFold_ballTube]
  · by_cases hF : x ∈ feet s
    · have hcases : ∀ (b : Bool) (q : ActualParentKirbyBridge.Cocore), x = CutParentBall.ballCocore s b q →
          lowerPoint s (rho_le_periodic s) x ∈ filledBoundary s (rho_pos s) (rho_le_periodic s) := by
        intro b q hxq
        subst hxq
        rw [lowerPoint_ballCocore_mem_iff s (rho_pos s) (rho_le_periodic s) b q hT]
        have h1 : ActualParentKirbyBridge.cocore s q ∈ GlobalPlumbingBoundaryDefs.boundarySet s := by
          rw [← CutParentBall.ballFold_ballCocore s b q, hx]; exact hpB
        exact (ActualParentKirbyBridge.cocore_mem_boundary_iff s q).1 h1
      rcases hF with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact hcases false q hq.symm
      · exact hcases true q hq.symm
    · have hoff : x ∈ offSet s (rho s) := ⟨hF, hT⟩
      rw [lowerPoint_mem_iff_of_off s (rho_pos s) (rho_le_periodic s) x hoff]
      have hcut : ActualParentKirbyBridge.fold s ((CutParentBall.homeomorph s).symm x) ∉ ActualParentKirbyBridge.cutSet s := by
        rintro ⟨q, hq⟩
        have h1 : CutParentBall.ballFold s (CutParentBall.ballCocore s false q) = CutParentBall.ballFold s x := by
          rw [CutParentBall.ballFold_ballCocore]; exact hq
        rcases (CutParentBall.ballFold_eq_iff s _ x).1 h1 with he | ⟨q', ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · exact hF (Or.inl ⟨q, he⟩)
        · exact hF (Or.inr ⟨q', h3.symm⟩)
        · exact hF (Or.inl ⟨q', h3.symm⟩)
      have hb := (CutFoldBoundaryHomeomorph.cutBall_boundary_iff s ((CutParentBall.homeomorph s).symm x) hcut).2
        (by change CutParentBall.ballFold s x ∈ _; rw [hx]; exact hpB)
      rw [Homeomorph.apply_symm_apply] at hb
      exact mem_sphere_zero_iff_norm.1 hb

/-- **E1.4: the big slab lies on the small filled boundary.** -/
theorem slabPoint_mem_radiusBoundary {rN : Bool} (Λ : PantsMap s rN) {θ : ℝ} (hθ : θ ∈ levelRange) {q : ℂ}
    (hq : q ∈ levelPants s θ) : slabPoint s Λ θ q ∈ radiusBoundary s (rho_pos s) (rho_protected s) := by
  unfold slabPoint
  apply lower_mem_radiusBoundary s
  intro z w hw
  have hkept := Λ.mem_kept _ (levelNormal_mem_refPants s θ hq)
  have h := slabMap_not_tube s hθ hkept z (w : ℂ) hw
  intro he
  apply h
  rw [he]
  rfl

end SlabBoundary

end Poincare4D.ActualBoundaryPsi
