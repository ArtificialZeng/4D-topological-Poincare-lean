import SameChartSmoothConjugation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ProperCobordism NativeComparisonTransport
open RegularLevelSmoothTransport CountableMorseSupplier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Only a singleton regular band: no regularity across q's critical value
is asserted. Original end formulas identify the real boundary restrictions. -/
theorem singleLevelBand (D₀ : OriginalMorseData U g f₀ f₁) {t : ℝ}
    (hr : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t) : RegularBand U g t t :=
  originalRegularBand D₀
    (fun x hx => hr.1 x (le_antisymm hx.2 hx.1))
    (fun x hx => hr.2.1 x (le_antisymm hx.2 hx.1))
    (fun x hx => hr.2.2 x (le_antisymm hx.2 hx.1))

variable (D₀ : OriginalMorseData U g f₀ f₁)
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)
  (hrL : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c-handleHeight Dq))
  (hrU : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c+(handleRadius Dq)^2/2))

/-- The actual SAME-q local critical complement map is a C∞ diffeomorphism
between independently specified OPEN regions of the two literal original
regular full levels. Only original data and true endpoint regularity are
inputs. No boundaryless W, replacement chart, desired map or flow is assumed.
Global continuation outside q's chart remains a separate obligation. -/
def actualMorseComplementDiffeomorph (ρ : ℝ) :
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrL) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrU) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    incomingActualOpen Dq ρ ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ outgoingActualOpen Dq ρ := by
  let RL := singleLevelBand D₀ hrL
  let RU := singleLevelBand D₀ hrU
  let hL : c-handleHeight Dq ∈ Icc (c-handleHeight Dq) (c-handleHeight Dq) := ⟨le_rfl,le_rfl⟩
  let hU : c+(handleRadius Dq)^2/2 ∈ Icc (c+(handleRadius Dq)^2/2)
      (c+(handleRadius Dq)^2/2) := ⟨le_rfl,le_rfl⟩
  let _ := bandLevelChartedSpace RL D₀.smooth _ hL
  let _ := bandLevelChartedSpace RU D₀.smooth _ hU
  let e : incomingActualOpen Dq ρ ≃ₜ outgoingActualOpen Dq ρ :=
    actualMorseComplementHomeomorph Dq ρ
  have hsrc : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : incomingActualOpen Dq ρ => x.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth _
      (bandInteriorRegular RL _ hL) (bandBottomRegular RL _ hL) (bandTopRegular RL _ hL)).comp
      (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=incomingActualOpen Dq ρ))
  have htgt : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : outgoingActualOpen Dq ρ => x.val.val) :=
    (actualFullLevel_native_inclusion_smooth U g D₀.smooth _
      (bandInteriorRegular RU _ hU) (bandBottomRegular RU _ hU) (bandTopRegular RU _ hU)).comp
      (contMDiff_subtype_val (I:=𝓡∂ 4) (U:=outgoingActualOpen Dq ρ))
  have hsrc5 : ContMDiff (𝓡∂ 4) fiveModel ∞
      (fun x : incomingActualOpen Dq ρ => x.val.val) :=
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mpr hsrc
  have htgt5 : ContMDiff (𝓡∂ 4) fiveModel ∞
      (fun x : outgoingActualOpen Dq ρ => x.val.val) :=
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mpr htgt
  have hforward5 := sameChart_conjugate_smooth Dq (forward (handleHeight Dq))
    (fun _ hp => forward_mem (attachingHeight_pos Dq) hp)
    (fun _ hp => contDiffAt_forward (attachingHeight_pos Dq) hp)
    (fun _ hp => hp.2.2) (fun _ hp => hp.2.2)
    (fun x : incomingActualOpen Dq ρ => x.val.val) hsrc5 (fun x => x.property)
  have hbackward5 := sameChart_conjugate_smooth Dq (backward (handleHeight Dq))
    (fun _ hp => backward_mem (attachingHeight_pos Dq) hp)
    (fun _ hp => contDiffAt_backward (attachingHeight_pos Dq) hp)
    (fun _ hp => hp.2.2) (fun _ hp => hp.2.2)
    (fun x : outgoingActualOpen Dq ρ => x.val.val) htgt5 (fun x => x.property)
  have hfwd : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : incomingActualOpen Dq ρ => (e x).val.val) :=
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp hforward5
  have hbwd : ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : outgoingActualOpen Dq ρ => (e.symm x).val.val) :=
    (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right (I:=nativeModel)).mp hbackward5
  refine { toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff (outgoingActualOpen Dq ρ) e).mp
    exact (actualFullLevel_contMDiff_iff U g D₀.smooth _
      (bandInteriorRegular RU _ hU) (bandBottomRegular RU _ hU) (bandTopRegular RU _ hU) le_rfl).mpr hfwd
  · apply (ContMDiff.subtypeVal_comp_iff (incomingActualOpen Dq ρ) e.symm).mp
    exact (actualFullLevel_contMDiff_iff U g D₀.smooth _
      (bandInteriorRegular RL _ hL) (bandBottomRegular RL _ hL) (bandTopRegular RL _ hL) le_rfl).mpr hbwd

@[simp] theorem actualMorseComplementDiffeomorph_toEquiv (ρ : ℝ) :
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrL) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrU) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    (actualMorseComplementDiffeomorph D₀ Dq hrL hrU ρ).toEquiv =
      (actualMorseComplementHomeomorph Dq ρ).toEquiv := rfl

theorem actualMorseComplementDiffeomorph_apply_val (ρ : ℝ)
    (x : incomingActualOpen Dq ρ) :
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrL) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrU) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    (actualMorseComplementDiffeomorph D₀ Dq hrL hrU ρ x).val.val =
      Dq.χ (splitRecombine two_le_five (forward (handleHeight Dq)
        (splitCoordinates two_le_five (Dq.χ.symm x.val.val)))) := rfl

theorem actualMorseComplementDiffeomorph_symm_apply_val (ρ : ℝ)
    (x : outgoingActualOpen Dq ρ) :
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrL) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    let _ := bandLevelChartedSpace (singleLevelBand D₀ hrU) D₀.smooth _ ⟨le_rfl,le_rfl⟩
    ((actualMorseComplementDiffeomorph D₀ Dq hrL hrU ρ).symm x).val.val =
      Dq.χ (splitRecombine two_le_five (backward (handleHeight Dq)
        (splitCoordinates two_le_five (Dq.χ.symm x.val.val)))) := rfl

end Poincare4D.ActualCriticalSurgeryComplement
