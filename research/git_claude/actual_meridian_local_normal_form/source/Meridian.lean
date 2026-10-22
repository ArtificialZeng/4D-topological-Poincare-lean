import MeridianTarget
import CutTube

/-!
# N4b: the local meridian graph (proofs)

From the explicit LOCAL N5 premise `MeetTransverseAt (normalSlice O T a) σ y₀ m₀ h₀`:
1. **Complementarity in tube coordinates.** The premise's complement in the physical tangent fibre is carried by the
   chart Jacobian onto the complement of the coordinate tube Jacobian applied to `inr` and to the represented normal
   derivative. This uses `representedSliceDerivative` and `represented_meeting_chain_rule`. It is reflected through
   that Jacobian (`isCompl_reflect_equiv`) to `IsCompl (range inr) (range rND)`. This reverses Codex
   `parallel_slice_transverse_of_regular_value`.
2. **Surjective normal projection** (DS-091 `surjective_fst_comp_iff_isCompl_inr_range`).
3. **Surjective, hence invertible, `dν`**, by `normalReading_derivative` and equal dimension two.
4. **C∞ local inverse** (DG `isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv`) on the literal normal
   domain. The graph laws follow from the tube inverse.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMeridianLocalNormalForm
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth
open NormalTubeParallelTransversality TransverseSphereIntersections ActualMorseSphereNormalFraming
open ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

section Generic
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
  (σ : CellBoundary 3 → X) (hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ σ)

set_option backward.isDefEq.respectTransparency false in
/-- Step 1: native transversality at a real meeting gives complementarity in tube coordinates. -/
theorem isCompl_of_meetTransverse (a : NormalBall r) (y₀ m₀ : CellBoundary 3)
    (h₀ : normalSlice O T a y₀ = σ m₀) (ht : MeetTransverseAt (normalSlice O T a) σ y₀ m₀ h₀)
    (hv : σ m₀ ∈ O) (hw : normalCoordinates O T σ hσ (⟨m₀, hv⟩ : normalDomain O σ hσ) = (a, y₀)) :
    IsCompl (ContinuousLinearMap.inr ℝ E2 E2 : E2 →ₗ[ℝ] E2 × E2).range
      (representedNormalDerivative O T σ hσ (⟨m₀, hv⟩ : normalDomain O σ hσ) : E2 →ₗ[ℝ] E2 × E2).range := by
  let v₀ : normalDomain O σ hσ := ⟨m₀, hv⟩
  let C := coordinateTubeDerivativeAt O T (a, y₀)
  let Cβ := chartTangentEquiv (𝓡∂ 4) (normalSlice O T a y₀)
  have h1 := Submodule.isCompl_map Cβ.toLinearEquiv ht
  have hA := representDerivative_range (chartTangentEquiv 𝓘(ℝ,E2) y₀).symm Cβ
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) y₀)
  rw [representedSliceDerivative O T a y₀] at hA
  have hB := representDerivative_range (restrictedSourceEquiv O σ hσ v₀) Cβ
    ((equalTangentFiber (𝓡∂ 4) h₀.symm).toContinuousLinearMap.comp (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) σ m₀))
  rw [← represented_meeting_chain_rule O T σ hσ a y₀ v₀ h₀ hw] at hB
  have h2 : IsCompl (C.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2) : E2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).range
      (C.toContinuousLinearMap.comp (representedNormalDerivative O T σ hσ v₀) : E2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).range := by
    rw [hA, hB]
    exact h1
  have hleft : (C.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E2 E2) : E2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).range =
      (ContinuousLinearMap.inr ℝ E2 E2 : E2 →ₗ[ℝ] E2 × E2).range.map C.toLinearEquiv.toLinearMap := by
    convert representDerivative_range (ContinuousLinearEquiv.refl ℝ E2) C
      (ContinuousLinearMap.inr ℝ E2 E2) using 1
    rfl
  have hright : (C.toContinuousLinearMap.comp (representedNormalDerivative O T σ hσ v₀) : E2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).range =
      (representedNormalDerivative O T σ hσ v₀ : E2 →ₗ[ℝ] E2 × E2).range.map C.toLinearEquiv.toLinearMap := by
    convert representDerivative_range (ContinuousLinearEquiv.refl ℝ E2) C
      (representedNormalDerivative O T σ hσ v₀) using 1
    rfl
  rw [hleft, hright] at h2
  exact isCompl_reflect_equiv C.toLinearEquiv _ _ h2

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- Steps 2–3: the actual normal reading has surjective derivative at the meeting. -/
theorem normalReading_surjective_of_compl (v₀ : normalDomain O σ hσ)
    (hc : IsCompl (ContinuousLinearMap.inr ℝ E2 E2 : E2 →ₗ[ℝ] E2 × E2).range
      (representedNormalDerivative O T σ hσ v₀ : E2 →ₗ[ℝ] E2 × E2).range) :
    Surjective (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T σ hσ) v₀) := by
  have hs := (surjective_fst_comp_iff_isCompl_inr_range (representedNormalDerivative O T σ hσ v₀)).mpr hc
  have hd := normalReading_derivative O T σ hσ v₀
  let Fy := NormedSpace.fromTangentSpace (𝕜 := ℝ) (normalReading O T σ hσ v₀)
  let A := normalBallValueDerivative (normalCoordinates O T σ hσ v₀).1
  intro y
  obtain ⟨z, hz⟩ := hs (A.symm (Fy y))
  refine ⟨(chartTangentEquiv 𝓘(ℝ,E2) v₀).symm z, ?_⟩
  apply Fy.injective
  have hpt := DFunLike.congr_fun hd ((chartTangentEquiv 𝓘(ℝ,E2) v₀).symm z)
  change Fy (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T σ hσ) v₀ ((chartTangentEquiv 𝓘(ℝ,E2) v₀).symm z)) = _
    at hpt
  rw [hpt]
  have hz' : (ContinuousLinearMap.fst ℝ E2 E2)
      ((chartTangentEquiv NormalProductModel (normalCoordinates O T σ hσ v₀))
        (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T σ hσ) v₀
          ((chartTangentEquiv 𝓘(ℝ,E2) v₀).symm z))) = A.symm (Fy y) := hz
  change A ((ContinuousLinearMap.fst ℝ E2 E2)
      ((chartTangentEquiv NormalProductModel (normalCoordinates O T σ hσ v₀))
        (mfderiv 𝓘(ℝ,E2) NormalProductModel (normalCoordinates O T σ hσ) v₀
          ((chartTangentEquiv 𝓘(ℝ,E2) v₀).symm z)))) = Fy y
  rw [hz', ContinuousLinearEquiv.apply_symm_apply]

/-- Step 3: a surjective derivative between two-dimensional fibres is invertible. -/
theorem isInvertible_of_surjective_E2 (f : E2 →L[ℝ] E2) (hf : Surjective f) : f.IsInvertible := by
  have hinj : Injective f := (LinearMap.injective_iff_surjective (f := (f : E2 →ₗ[ℝ] E2))).mpr hf
  let e : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofBijective (f : E2 →ₗ[ℝ] E2) ⟨hinj, hf⟩
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext x
  rfl

/-- **N4b PROVED (generic local meridian graph).** -/
theorem localMeridianGraphTarget_holds : localMeridianGraphTarget := by
  intro X _ _ _ r O T σ hσ a y₀ m₀ h₀ ht
  obtain ⟨hv, hw⟩ := normalCoordinates_at_meeting O T σ hσ a y₀ m₀ h₀
  let v₀ : normalDomain O σ hσ := ⟨m₀, hv⟩
  have hc := isCompl_of_meetTransverse O T σ hσ a y₀ m₀ h₀ ht hv hw
  have hsurj := normalReading_surjective_of_compl O T σ hσ v₀ hc
  have hinv : (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) (normalReading O T σ hσ) v₀).IsInvertible :=
    isInvertible_of_surjective_E2 _ hsurj
  obtain ⟨Φ, hv0, heq⟩ := isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv isOpen_univ
    (mem_univ v₀) (normalReading_smooth O T σ hσ).contMDiffOn hinv
  have hn : normalReading O T σ hσ v₀ = a.val := by
    change (normalCoordinates O T σ hσ v₀).1.val = a.val
    rw [hw]
  have hΦv : Φ v₀ = a.val := (heq hv0).symm.trans hn
  have haT : a.val ∈ Φ.target := hΦv ▸ Φ.map_source hv0
  have hsymm_a : Φ.symm a.val = v₀ := by
    rw [← hΦv]; exact Φ.left_inv hv0
  have hrt : ∀ n ∈ Φ.target, normalReading O T σ hσ (Φ.symm n) = n := fun n hn' =>
    (heq (Φ.map_target hn')).trans (Φ.right_inv hn')
  refine ⟨hv, Φ, hv0, fun v hv' => (heq hv').symm, hΦv, hinv, ?_, hrt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.mp Φ.open_target a.val haT
    refine ⟨min (ρ₀/2) (ε/2), lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith),
      (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hball⟩
  · intro v hv'
    rw [heq hv']
    exact Φ.left_inv hv'
  · intro n hn' hnr
    have hnc : normalCoordinates O T σ hσ (Φ.symm n) = (⟨n, hnr⟩, (normalCoordinates O T σ hσ (Φ.symm n)).2) := by
      exact Prod.ext (Subtype.ext (hrt n hn')) rfl
    have h2 := wholeTube_normalCoordinates O T σ hσ (Φ.symm n)
    rw [hnc] at h2
    exact h2
  · rw [hsymm_a]
  · have key : ∀ w : normalDomain O σ hσ, w = v₀ → (T.symm ⟨σ w.val, w.property⟩).2 = y₀ := by
      rintro w rfl
      exact congrArg Prod.snd hw
    exact key _ hsymm_a
  · exact (contMDiff_subtype_val (I := 𝓘(ℝ,E2)) (U := normalDomain O σ hσ)).comp_contMDiffOn
      Φ.contMDiffOn_invFun
  · exact (contMDiff_snd.comp (normalCoordinates_smooth O T σ hσ)).comp_contMDiffOn Φ.contMDiffOn_invFun

end Generic

section Raw
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ProperMorseHandleAttachment ActualTubeCorrection ActualCommonLevelPair FiniteCommonCriticalAttachments
open ActualIndexThreeIncomingMarking ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts (beltTubeOpen actualIndexTwoBeltTubeDiffeomorph
  actualIndexTwoBeltTubeDiffeomorph_apply_val)
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- **N4b PROVED (raw consumer on the actual N3/N4a data, under the explicit LOCAL N5 premise).** -/
theorem meridianRawTarget_holds :
    meridianRawTarget (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) (N := N) := by
  intro A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₃, hτ, hs, -, -, hRad, hκ, Oτ, Tτ, Os, Ts, -, -, -, hread⟩ :=
    cutTubeRawTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  let _ := bandLevelChartedSpace R₃ A₀.smooth (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) hs
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)) :=
    actualFullLevel_isManifold U g A₀.smooth _ (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs)
      (bandTopRegular R₃ _ hs)
  have h0 : ‖(0 : E2)‖ < 9/8 * handleRadius (indexThreeChart F p₃ hk3) := by
    rw [norm_zero, hRad]; have := beltNormalRadius_pos (F.interior.D p₃.val); positivity
  have h02 : ‖(0 : E2)‖ < handleRadius (indexTwoChart F p₂ hk2) := by
    rw [norm_zero]; exact beltNormalRadius_pos _
  have hσ : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) :=
    (contMDiff_subtype_val (I := 𝓡∂ 4) (U := Os)).comp (Ts.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₃, hs, Os, Ts, h0, h02, hσ, ?_, ?_, ?_⟩
  · intro m hz h
    exact (hread (m, ⟨0, hz⟩) h0 h).1
  · intro y
    exact congrArg Subtype.val (actualIndexTwoBeltTubeDiffeomorph_apply_val U g A₀.smooth (indexTwoChart F p₂ hk2)
      (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs) (⟨0, h02⟩, y))
  · intro y₀ m₀ h₀ ht
    obtain ⟨hv₀, R, hsrc, hR, hRa, -, hball, -, -, hgraph, hm, hy, hsm, -⟩ :=
      localMeridianGraphTarget_holds (beltTubeOpen U g (indexTwoChart F p₂ hk2))
        (actualIndexTwoBeltTubeDiffeomorph U g A₀.smooth (indexTwoChart F p₂ hk2)
          (bandInteriorRegular R₃ _ hs) (bandBottomRegular R₃ _ hs) (bandTopRegular R₃ _ hs))
        (fun m : CellBoundary 3 => (Ts (⟨0, h0⟩, m)).val) hσ ⟨0, h02⟩ y₀ m₀ h₀ ht
    obtain ⟨ρ, hρ, hρε, hρball⟩ := hball (Real.sqrt (3*C₂.scales.b/4))
      (Real.sqrt_pos.2 (by have := C₂.scales.positive; positivity))
    exact ⟨hv₀, R, ρ, hsrc, hR, hRa, hρ, hρε, hρball, hgraph, hm, hy, hsm⟩
end Raw

end Poincare4D.ActualMeridianLocalNormalForm

#print axioms Poincare4D.ActualMeridianLocalNormalForm.isCompl_of_meetTransverse
#print axioms Poincare4D.ActualMeridianLocalNormalForm.localMeridianGraphTarget_holds
#print axioms Poincare4D.ActualMeridianLocalNormalForm.meridianRawTarget_holds
