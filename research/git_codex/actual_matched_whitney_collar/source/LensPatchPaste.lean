import LensPatchGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMatchedWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}

/-- Literal FULL nonlinear map agreement on all four corner/edge overlaps. -/
theorem two_edges_corner_overlaps (E : TwoMatchedEdges O T Q S a b A γL γR) :
    EqOn (E.F.C₀.map ∘ sourceCornerHomeoZero.symm) (E.lower.map ∘ lowerRibbonSource.symm)
      (zeroPatch E.F.width∩lowerPatch E.width E.F.width) ∧
    EqOn (E.F.C₀.map ∘ sourceCornerHomeoZero.symm) (E.upper.map ∘ upperRibbonSource.symm)
      (zeroPatch E.F.width∩upperPatch E.width E.F.width) ∧
    EqOn (E.F.C₁.map ∘ sourceCornerHomeoOne.symm) (E.lower.map ∘ lowerRibbonSource.symm)
      (onePatch E.F.width∩lowerPatch E.width E.F.width) ∧
    EqOn (E.F.C₁.map ∘ sourceCornerHomeoOne.symm) (E.upper.map ∘ upperRibbonSource.symm)
      (onePatch E.F.width∩upperPatch E.width E.F.width) := by
  have h0 := corner_zero_pullback O T Q S a b E.F.C₀
  have h1 := corner_one_pullback O T Q S a b E.F.C₁
  refine ⟨?_,?_,?_,?_⟩
  · rintro w ⟨hw,⟨z,hz,rfl⟩⟩
    have ht : z.2≤E.F.width/4 := (le_abs_self _).trans (zero_patch_bound hw).le
    have hsq := (join_parameters_in_square E.F.width_pos E.width_small E.F.width_zero hz.1
      (by linarith [hz.2.1,E.F.width_pos]) ht).1
    have he := (ribbon_sources_zero z.1 z.2 (by linarith [E.F.width_small])).1
    change (E.F.C₀.map ∘ sourceCornerHomeoZero.symm) (lowerRibbonSource z)=_
    simp only [Function.comp_apply,lowerRibbonSource.symm_apply_apply]
    rw [he]
    exact (h0.2.2 _ hsq).trans (E.lower.zero z hz ht).symm
  · rintro w ⟨hw,⟨z,hz,rfl⟩⟩
    have ht : z.2≤E.F.width/4 := (le_abs_self _).trans (zero_patch_bound hw).le
    have hsq := (join_parameters_in_square E.F.width_pos E.width_small E.F.width_zero hz.1
      (by linarith [hz.2.1,E.F.width_pos]) ht).2
    have he := (ribbon_sources_zero z.1 z.2 (by linarith [E.F.width_small])).2
    change (E.F.C₀.map ∘ sourceCornerHomeoZero.symm) (upperRibbonSource z)=_
    simp only [Function.comp_apply,upperRibbonSource.symm_apply_apply]
    rw [he]
    exact (h0.2.2 _ hsq).trans (E.upper.zero z hz ht).symm
  · rintro w ⟨hw,⟨z,hz,rfl⟩⟩
    have ht : 1-z.2≤E.F.width/4 := (le_abs_self _).trans (one_patch_bound hw).le
    have hsq := (join_parameters_in_square E.F.width_pos E.width_small E.F.width_one hz.1
      (by linarith [hz.2.2,E.F.width_pos]) ht).1
    have he := (ribbon_sources_one z.1 z.2 (by linarith [E.F.width_small])).1
    change (E.F.C₁.map ∘ sourceCornerHomeoOne.symm) (lowerRibbonSource z)=_
    simp only [Function.comp_apply,lowerRibbonSource.symm_apply_apply]
    rw [he]
    exact (h1.2.2 _ hsq).trans (E.lower.one z hz ht).symm
  · rintro w ⟨hw,⟨z,hz,rfl⟩⟩
    have ht : 1-z.2≤E.F.width/4 := (le_abs_self _).trans (one_patch_bound hw).le
    have hsq := (join_parameters_in_square E.F.width_pos E.width_small E.F.width_one hz.1
      (by linarith [hz.2.2,E.F.width_pos]) ht).2
    have he := (ribbon_sources_one z.1 z.2 (by linarith [E.F.width_small])).2
    change (E.F.C₁.map ∘ sourceCornerHomeoOne.symm) (upperRibbonSource z)=_
    simp only [Function.comp_apply,upperRibbonSource.symm_apply_apply]
    rw [he]
    exact (h1.2.2 _ hsq).trans (E.upper.one z hz ht).symm

def wholePatch (δ η : ℝ) : Set Plane := (zeroPatch η∪onePatch η)∪(lowerPatch δ η∪upperPatch δ η)

/-- The actual four maps pasted on ONE open union; smoothness and rank are
transported by true smooth source homeomorphisms and literal local equality. -/
theorem two_edges_paste (E : TwoMatchedEdges O T Q S a b A γL γR) :
    ∃ H : Plane→X,
      EqOn H (E.F.C₀.map ∘ sourceCornerHomeoZero.symm) (zeroPatch E.F.width) ∧
      EqOn H (E.F.C₁.map ∘ sourceCornerHomeoOne.symm) (onePatch E.F.width) ∧
      EqOn H (E.lower.map ∘ lowerRibbonSource.symm) (lowerPatch E.width E.F.width) ∧
      EqOn H (E.upper.map ∘ upperRibbonSource.symm) (upperPatch E.width E.F.width) ∧
      ContMDiffOn planeModel (𝓡∂ 4) ∞ H (wholePatch E.width E.F.width) ∧
      ∀ z∈wholePatch E.width E.F.width,Injective (mfderiv planeModel (𝓡∂ 4) H z) := by
  let U0 := zeroPatch E.F.width
  let U1 := onePatch E.F.width
  let UL := lowerPatch E.width E.F.width
  let UU := upperPatch E.width E.F.width
  have ho := corner_patches_open E.F.width_small
  have heo := edge_patches_open E.width E.F.width
  have hd0 := corner_patches_disjoint E.F.width_small
  have hde := edge_patches_disjoint E.F.width_pos E.F.width_small E.width_small
  have H0 := corner_zero_pullback O T Q S a b E.F.C₀
  have H1 := corner_one_pullback O T Q S a b E.F.C₁
  have hsub0 : U0⊆cornerSourceZero '' openSquare E.F.C₀.width :=
    image_mono (openSquare_mono (by linarith [E.F.width_zero,E.F.width_pos]))
  have hsub1 : U1⊆cornerSourceOne '' openSquare E.F.C₁.width :=
    image_mono (openSquare_mono (by linarith [E.F.width_one,E.F.width_pos]))
  have HL := immersion_pullback_homeo lowerRibbonSource _ (edgeRibbonDomain E.width E.F.width).isOpen
    ribbon_sources_smooth.1.contDiffOn ribbon_sources_smooth.2.1.contDiffOn E.lower.map E.lower.smooth E.lower.rank
  have HU := immersion_pullback_homeo upperRibbonSource _ (edgeRibbonDomain E.width E.F.width).isOpen
    ribbon_sources_smooth.2.2.1.contDiffOn ribbon_sources_smooth.2.2.2.contDiffOn E.upper.map E.upper.smooth E.upper.rank
  obtain ⟨HE,hEL,hEU,hEs,hEr⟩ := glue_open_immersions UL UU heo.1 heo.2 _ _ HL.1 HU.1 HL.2 HU.2
    (fun z hz=>False.elim (Set.disjoint_left.mp hde hz.1 hz.2))
  have hov := two_edges_corner_overlaps E
  obtain ⟨HC,hC0,hC1,hCs,hCr⟩ := glue_open_immersions U0 U1 ho.1 ho.2 _ _
    (H0.1.mono hsub0) (H1.1.mono hsub1) (fun z hz=>H0.2.1 z (hsub0 hz))
    (fun z hz=>H1.2.1 z (hsub1 hz)) (fun z hz=>False.elim (Set.disjoint_left.mp hd0 hz.1 hz.2))
  have hCE : EqOn HC HE ((U0∪U1)∩(UL∪UU)) := by
    rintro z ⟨hzc,hze⟩
    rcases hzc with hz0|hz1 <;> rcases hze with hzL|hzU
    · exact (hC0 hz0).trans ((hov.1 ⟨hz0,hzL⟩).trans (hEL hzL).symm)
    · exact (hC0 hz0).trans ((hov.2.1 ⟨hz0,hzU⟩).trans (hEU hzU).symm)
    · exact (hC1 hz1).trans ((hov.2.2.1 ⟨hz1,hzL⟩).trans (hEL hzL).symm)
    · exact (hC1 hz1).trans ((hov.2.2.2 ⟨hz1,hzU⟩).trans (hEU hzU).symm)
  obtain ⟨H,hHC,hHE,hHs,hHr⟩ := glue_open_immersions (U0∪U1) (UL∪UU)
    (ho.1.union ho.2) (heo.1.union heo.2) HC HE hCs hEs hCr hEr hCE
  exact ⟨H,(fun z hz=>(hHC (Or.inl hz)).trans (hC0 hz)),
    (fun z hz=>(hHC (Or.inr hz)).trans (hC1 hz)),
    (fun z hz=>(hHE (Or.inl hz)).trans (hEL hz)),
    (fun z hz=>(hHE (Or.inr hz)).trans (hEU hz)),hHs,hHr⟩

end Poincare4D.ActualMatchedWhitneyCollar
