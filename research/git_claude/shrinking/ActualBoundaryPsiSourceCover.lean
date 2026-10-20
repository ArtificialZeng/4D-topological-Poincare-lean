import ActualBoundaryPsiSlabTiling
import ActualBoundaryPsiSlabBoundary

/-!
# CP2.3: the source cover of the small boundary

Same task (CL-ACTUAL-BOUNDARY-PSI), CP2 design `CP2-GLUING-DESIGN.md`, step SC.

* `radiusBoundary_cases`: every small-boundary point is a child cell point on the normal sphere, or the lower point of
  a plumbing boundary point. The proof refines the receipt-45 cover `filledBoundary_eq_union`:
  * sub-tube points are cells with `‖w‖ = ρ`;
  * foot points have a boundary co-core parameter;
  * the remaining sphere points fold into the plumbing boundary by `cutBall_boundary_iff`.
* `cell_eq_coface`: a child cell point `(d, w)` with `‖w‖ = ρ` is `smallSourceCoface (arg w, 2d)`.
* `outer_eq_parent`: a lower point of the parent region is `smallSourceOuter` of the inverse marking.
* `lowerS_tubeAt`: the lower point of a tube point is the cell over it (`adjunction_coherence`).
* **`sourceCover`**: every small-boundary point is one of:
  * a parent point;
  * a coface point;
  * a slab point `lower (slabMap θ k)` over a kept page point;
  * a window column point `lower (windowCol q)`.

  The proof runs the open book (receipt 94), the orbit tiling (receipt 94) and the slab tiling (receipt 95). Open-tube
  points are excluded by `cell_mem_filledBoundary_iff`.

Not claimed: the slab points as `slabPoint Λ_n θ q` (surjectivity of `Λ_n`), the target side, `χ`, CP2.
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
open Poincare4D.ActualSignedRamifiedDesignBridge

variable (s : Bool)

/-- The lower inclusion of the plumbing into the small filling. -/
abbrev lowerS (P : GlobalSelfPlumbing.Space s) : GeneratorRadiusChange.Filled s (rho_protected s) :=
  adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s)) (GeneratorRadiusChange.restrictedTube s (rho_protected s)) P

/-- **Every small-boundary point is a child cell point on the normal sphere, or the lower point of a plumbing
boundary point.** -/
theorem radiusBoundary_cases (y : GeneratorRadiusChange.Filled s (rho_protected s))
    (hy : y ∈ radiusBoundary s (rho_pos s) (rho_protected s)) :
    (∃ c : ReferenceCancellation.Disk × ReferenceCancellation.NormalDisk (rho s), ‖(c.2 : ℂ)‖ = rho s ∧
      y = adjunctionCell (ReferenceCancellation.attachingInclusion (rho s))
        (SingleKinkCancellation.restrictedTube s (rho_le_periodic s)) c) ∨
    (∃ P : GlobalPlumbingBoundaryDefs.BoundarySpace s, y = lowerS s (P : GlobalSelfPlumbing.Space s)) := by
  have hy' : y ∈ filledBoundary s (rho_pos s) (rho_le_periodic s) := hy
  rw [filledBoundary_eq_union] at hy'
  rcases hy' with ⟨x, ⟨hx1, hx2, hx3⟩, rfl⟩ | ⟨c, hc, rfl⟩
  · by_cases hT : (x : StandardKirbyReference.E4) ∈ subTube s (rho s)
    · -- a sub-tube point: a cell point, on the normal sphere
      obtain ⟨t, w, hw, hxw⟩ := hT
      have hxe : x = CutParentBall.ballTube s (t, w) :=
        Subtype.ext (hxw.trans (ActualCutGeneratorBallTube.ballTube_explicit s t w).symm)
      subst hxe
      have hwr : ‖(w : ℂ)‖ = rho s := by
        by_contra hne
        exact hx3 t w (lt_of_le_of_ne hw hne) (ActualCutGeneratorBallTube.ballTube_explicit s t w)
      left
      refine ⟨ReferenceCancellation.attachingInclusion (rho s)
        ((((3 / 4 + (t : ℝ)) : ℝ) : loopCircle), ⟨(w : ℂ), mem_closedBall_zero_iff.2 hw⟩), hwr, ?_⟩
      exact lowerPoint_ballTube s (rho_le_periodic s) t w hw
    · by_cases hF : x ∈ feet s
      · -- a foot point: its co-core parameter is on the co-core boundary
        right
        have hcases : ∀ (b : Bool) (q : ActualParentKirbyBridge.Cocore), x = CutParentBall.ballCocore s b q →
            ∃ P : GlobalPlumbingBoundaryDefs.BoundarySpace s,
              lowerPoint s (rho_le_periodic s) x = lowerS s (P : GlobalSelfPlumbing.Space s) := by
          intro b q hxq
          have hq : q ∈ CocoreBall.boundarySet := hx2 b q (congrArg Subtype.val hxq)
          refine ⟨⟨ActualParentKirbyBridge.cocore s q, (ActualParentKirbyBridge.cocore_mem_boundary_iff s q).2 hq⟩, ?_⟩
          subst hxq
          show adjunctionLower _ (CutParentBall.ballFold s (CutParentBall.ballCocore s b q)) = _
          rw [CutParentBall.ballFold_ballCocore]
          rfl
        rcases hF with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact hcases false q hq.symm
        · exact hcases true q hq.symm
      · -- off the feet and the sub-tube: the cut-ball sphere folds into the plumbing boundary
        right
        have hcut : ActualParentKirbyBridge.fold s ((CutParentBall.homeomorph s).symm x) ∉
            ActualParentKirbyBridge.cutSet s := by
          rintro ⟨q, hq⟩
          have h1 : CutParentBall.ballFold s (CutParentBall.ballCocore s false q) = CutParentBall.ballFold s x := by
            rw [CutParentBall.ballFold_ballCocore]; exact hq
          rcases (CutParentBall.ballFold_eq_iff s _ x).1 h1 with he | ⟨q', ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
          · exact hF (Or.inl ⟨q, he⟩)
          · exact hF (Or.inr ⟨q', h3.symm⟩)
          · exact hF (Or.inl ⟨q', h3.symm⟩)
        have hsph : (CutParentBall.homeomorph s ((CutParentBall.homeomorph s).symm x) : CutParentBall.E4) ∈
            sphere 0 1 := by
          rw [Homeomorph.apply_symm_apply]; exact mem_sphere_zero_iff_norm.2 hx1
        have hb := (CutFoldBoundaryHomeomorph.cutBall_boundary_iff s ((CutParentBall.homeomorph s).symm x) hcut).1 hsph
        exact ⟨⟨_, hb⟩, rfl⟩
  · left; exact ⟨c, hc, rfl⟩


/-! ### The parent and coface parametrizations -/

/-- **Every child cell point on the normal sphere is a small coface point.** -/
theorem cell_eq_coface (c : ReferenceCancellation.Disk × ReferenceCancellation.NormalDisk (rho s))
    (hc : ‖(c.2 : ℂ)‖ = rho s) :
    ∃ a : Parameters, (adjunctionCell (ReferenceCancellation.attachingInclusion (rho s))
        (SingleKinkCancellation.restrictedTube s (rho_le_periodic s)) c :
          GeneratorRadiusChange.Filled s (rho_protected s)) = (smallSourceCoface s a).1 := by
  have h2 : (2 : ℝ) • (c.1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    have := mem_closedBall_zero_iff.1 c.1.2
    linarith
  refine ⟨((Complex.arg (c.2 : ℂ) : ℝ), ⟨(2 : ℝ) • (c.1 : ℂ), h2⟩), ?_⟩
  show _ = adjunctionCell _ _ _
  congr 1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (c.1 : ℂ) = (1 / 2 : ℝ) • ((2 : ℝ) • (c.1 : ℂ))
    rw [smul_smul]; norm_num
  · show (c.2 : ℂ) = rho s • ((((Complex.arg (c.2 : ℂ) : ℝ) : Real.Angle).toCircle : ℂ))
    rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.real_smul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (c.2 : ℂ)]
    rw [hc]

/-- **Every lower point of the parent region is a small parent point.** -/
theorem outer_eq_parent {P : GlobalPlumbingBoundaryDefs.BoundarySpace s} (hP : P ∈ outerRegion s) :
    ∃ a : FiniteKinkPorts.OuterTorus 1, lowerS s (P : GlobalSelfPlumbing.Space s) = (smallSourceOuter s a).1 := by
  obtain ⟨u, hu3, hPu⟩ := hP
  let m : GlobalSelfPlumbing.OuterTorus := (⟨(u.1 : ℂ), mem_sphere_zero_iff_norm.2 hu3⟩, u.2)
  refine ⟨(FiniteCorrectedOuterMark.markingTwist (sgn s)).symm (FiniteSingleCancellation.outerCoordinates.symm m), ?_⟩
  show _ = adjunctionLower _ (GlobalSelfPlumbing.outerMark s (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist (sgn s) ((FiniteCorrectedOuterMark.markingTwist (sgn s)).symm
      (FiniteSingleCancellation.outerCoordinates.symm m)))))
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hPu]
  congr 1

/-- The lower point of a tube point is the cell point over it. -/
theorem lowerS_tubeAt (z : loopCircle) (w : ℂ) (hw : ‖w‖ ≤ rhoTwo s) (hwρ : ‖w‖ ≤ rho s) :
    lowerS s (tubeAt s z w hw : GlobalSelfPlumbing.Space s) =
      adjunctionCell (ReferenceCancellation.attachingInclusion (rho s))
        (SingleKinkCancellation.restrictedTube s (rho_le_periodic s))
        (ReferenceCancellation.attachingInclusion (rho s) (z, ⟨w, mem_closedBall_zero_iff.2 hwρ⟩)) := by
  rw [adjunction_coherence]
  rfl

/-- **The source cover**: every small-boundary point is a parent point, a coface point, a slab point over a kept page
point, or a window column point. -/
theorem sourceCover (y : GeneratorRadiusChange.Filled s (rho_protected s))
    (hy : y ∈ radiusBoundary s (rho_pos s) (rho_protected s)) :
    (∃ a : FiniteKinkPorts.OuterTorus 1, y = (smallSourceOuter s a).1) ∨
    (∃ a : Parameters, y = (smallSourceCoface s a).1) ∨
    (∃ θ ∈ levelRange, ∃ k ∈ keptPage s, y = lowerS s (slabMap s θ k : GlobalSelfPlumbing.Space s)) ∨
    (∃ q : Page s × unitInterval, y = lowerS s (windowCol s q : GlobalSelfPlumbing.Space s)) := by
  rcases radiusBoundary_cases s y hy with ⟨c, hc, rfl⟩ | ⟨P, rfl⟩
  · exact Or.inr (Or.inl (cell_eq_coface s c hc))
  · rcases openBook s P with hP | ⟨φ, p, rfl⟩
    · exact Or.inl ((outer_eq_parent s hP).imp fun a h => h)
    · rcases orbitTiling s p φ with ⟨p', φ', h1, h2, he⟩ | ⟨q, he⟩
      · rw [he] at hy ⊢
        rcases slabPhase_cover s p' h1 h2 with ⟨θ, hθ, k, hk, hs⟩ | ⟨z, w, hw, hwρ, ht⟩
        · exact Or.inr (Or.inr (Or.inl ⟨θ, hθ, k, hk, by rw [hs]⟩))
        · rw [ht] at hy ⊢
          rw [lowerS_tubeAt s z w hw hwρ] at hy ⊢
          have hy' : adjunctionCell (ReferenceCancellation.attachingInclusion (rho s))
              (SingleKinkCancellation.restrictedTube s (rho_le_periodic s))
              (ReferenceCancellation.attachingInclusion (rho s) (z, ⟨w, mem_closedBall_zero_iff.2 hwρ⟩)) ∈
                filledBoundary s (rho_pos s) (rho_le_periodic s) := hy
          rw [cell_mem_filledBoundary_iff] at hy'
          exact Or.inr (Or.inl (cell_eq_coface s _ hy'))
      · exact Or.inr (Or.inr (Or.inr ⟨q, by rw [he]⟩))

end Poincare4D.ActualBoundaryPsi
