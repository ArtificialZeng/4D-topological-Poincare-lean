import H3CollarTangentCoordinates
import H3PastedSelectedSheetReads

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeEdgePatch nativeEdgeStrip)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn edgeBand)
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyEdgeNormalColumns (nativeWhitneyEdgeNormalColumnsTarget_holds)
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalSheetPair (NativeChart)
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalNativeLens

/-- Actual tangent planes and signed normal derivative of the caller's pasted
collar along one of the selected sheets, on the literal central jet interval. -/
def PhysicalEdgeQuotientRead {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (f : C(Sphere2, X)) (χ : NativeChart) (γ ν : ℝ → ℂ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (H S : Plane → X) (side : Bool) (η : ℝ) : Prop :=
  ∀ t ∈ Ioo (originalJetLower η) (originalJetUpper η),
    let p : Plane := (t,0)
    let z := seamEdgeChart side p
    let a := γ t
    let v := fderiv ℝ γ t (1 : ℝ)
    let D : Plane →L[ℝ] VFour := mfderiv planeModel JFour H z
    let L : Submodule ℝ VFour := (mfderiv SphereModel JFour f (χ.e.symm a)).range
    let A : VFour →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (mfderiv JFour TubeModel Φ.symm (H z))
    let push : (ℂ × ℂ) →L[ℝ] VFour := mfderiv TubeModel JFour Φ (a,0)
    let dSource := mfderiv IPlane SphereModel χ.e.symm a
    let dSheet := mfderiv SphereModel JFour f (χ.e.symm a)
    let w := push (Complex.I * v,0)
    let n := push (0,Complex.I * ν t)
    (H ∘ seamEdgeChart side) =ᶠ[𝓝 p] S ∧
    H z = sheetRead f χ a ∧ H z ∈ Φ.target ∧ H z ∈ range f ∧ Φ.symm (H z) = (a,0) ∧
    mfderiv planeModel JFour S p = D.comp (edgeChangeD side t) ∧
    (mfderiv planeModel JFour S p).range = D.range ∧
    A.ker = L ∧
    D (lensTangent side t) = push (v,0) ∧
    D (lensTangent side t) = dSheet (dSource v) ∧ w = dSheet (dSource (Complex.I * v)) ∧
    A (D (lensTangent side t)) = 0 ∧
    A (D (lensInward side)) = ν t ∧ A (D (-lensInward side)) = -ν t ∧
    D.range ⊓ L = ℝ ∙ (D (lensTangent side t)) ∧ Module.finrank ℝ (L.map D.range.mkQ) = 1 ∧
    w ∈ L ∧ D.range.mkQ w ≠ 0 ∧
    A n = Complex.I * ν t ∧ D.range.mkQ n ∉ L.map D.range.mkQ ∧
    0 < v.re * (Complex.I * v).im - v.im * (Complex.I * v).re ∧
    0 < (ν t).re * (Complex.I * ν t).im - (ν t).im * (Complex.I * ν t).re

private theorem native_patch_regular {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (H S : Plane → X) (side : Bool) {η δ : ℝ} {U : Set Plane} (d : ℝ → X)
    (hU : IsOpen U) (hSub : nativeEdgePatch side η δ ⊆ U)
    (hSmooth : ContMDiffOn planeModel JFour ∞ H U)
    (hRank : ∀ z ∈ U, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z))
    (hPaste : EqOn H (S ∘ seamEdgeChart side) (nativeEdgePatch side η δ))
    (hAxis : ∀ t ∈ Ioo (η/2) (1-η/2), H (seamEdgeChart side (t,0)) = d t)
    (hδ : 0 < δ) : EdgeRegularOn S d (η/2) (1-η/2) δ := by
  have ho := (nativeWhitneyLensSeamCoordinatesTarget_holds.1 side).1
  refine ⟨(hSmooth.comp ho.contMDiff.contMDiffOn (fun p hp => hSub ⟨p,hp,rfl⟩)).congr ?_,
    ?_,?_⟩
  · intro p hp
    exact (pasted_edge_germ H S side hU hSub hSmooth hPaste hp).1.eq_of_nhds.symm
  · intro p hp
    obtain ⟨hGerm,hD,_⟩ := pasted_edge_germ H S side hU hSub hSmooth hPaste hp
    have h := hRank _ (hSub ⟨p,hp,rfl⟩)
    rw [hD]
    exact ⟨h.1.comp (edge_change_bijective side p).1, hGerm.eq_of_nhds ▸ h.2⟩
  · intro t ht
    have hp : (t,0) ∈ nativeEdgeStrip η δ := ⟨ht,neg_lt_zero.mpr hδ,hδ⟩
    exact ((pasted_edge_germ H S side hU hSub hSmooth hPaste hp).1.eq_of_nhds).symm.trans
      (hAxis t ht)

private theorem strip_first_column {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    {S : Plane → X} {Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞}
    {γ : ℝ → ℂ} {t : ℝ}
    (hS : MDifferentiableAt planeModel JFour S (t,0))
    (hSource : (γ t,0) ∈ Φ.source) (hγ : DifferentiableAt ℝ γ t)
    (hValues : (fun u : ℝ => S (u,0)) =ᶠ[𝓝 t] fun u => Φ (γ u,0)) :
    mfderiv planeModel JFour S (t,0) (1,0) =
      mfderiv TubeModel JFour Φ (γ t,0) (fderiv ℝ γ t 1,0) := by
  let hor : ℝ →L[ℝ] Plane :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)
  let horiz : ℝ → ℂ × ℂ := fun u => (γ u,0)
  have hHor : HasMFDerivAt 𝓘(ℝ,ℝ) planeModel hor t hor :=
    hor.hasFDerivAt.hasMFDerivAt
  have hH : HasMFDerivAt 𝓘(ℝ,ℝ) TubeModel horiz t
      ((fderiv ℝ γ t).prod (0 : ℝ →L[ℝ] ℂ)) :=
    (hγ.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℂ) t)).hasMFDerivAt
  have e₁ := mfderiv_comp t hS hHor.mdifferentiableAt
  have e₂ := mfderiv_comp t (Φ.mdifferentiableAt (by simp) hSource) hH.mdifferentiableAt
  have e : mfderiv 𝓘(ℝ,ℝ) JFour (S ∘ hor) t =
      mfderiv 𝓘(ℝ,ℝ) JFour (Φ ∘ horiz) t := hValues.mfderiv_eq
  rw [e₁,e₂,hHor.mfderiv,hH.mfderiv] at e
  exact DFunLike.congr_fun e (1 : ℝ)

/-- One exact central edge of the four-patch collar, constructed using its
owned strip and the original whole-sheet tube rather than a new puncture. -/
theorem physical_edge_quotient_read {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {f : C(Sphere2,X)} {χ : NativeChart} {γ ν : ℝ → ℂ} {τ r : ℝ} {V : Set X}
    (M : SheetTube f χ γ τ r V) (H H₀ H₁ S : Plane → X) (side : Bool)
    {η δ l u : ℝ} {U : Set Plane} {sheet : Set X}
    (hη : 0 < η) (hδ : 0 < δ) (hl : l < η/4) (hu : 1-η/4 < u)
    (hU : IsOpen U) (hSub : nativeEdgePatch side η δ ⊆ U)
    (hSmooth : ContMDiffOn planeModel JFour ∞ H U)
    (hRank : ∀ z ∈ U, Injective (mfderiv planeModel JFour H z) ∧ JFour.IsInteriorPoint (H z))
    (hPaste : EqOn H (S ∘ seamEdgeChart side) (nativeEdgePatch side η δ))
    (hAxis : ∀ t ∈ Ioo (η/2) (1-η/2), H (seamEdgeChart side (t,0)) = sheetRead f χ (γ t))
    (hChart : nativeMiddleArcChartProperty M.chart M.base V sheet M.radius l u M.extension.map γ
      (sheetRead f χ ∘ γ))
    (hJet : OriginalPairEdgeJetRead M.chart sheet side H₀ H₁ S γ ν η δ) :
    PhysicalEdgeQuotientRead f χ γ ν M.chart H S side η := by
  let J := Ioo (originalJetLower η) (originalJetUpper η)
  have hMiddle : J ⊆ Ioo l u := by
    apply Ioo_subset_Ioo
    · unfold originalJetLower; linarith
    · unfold originalJetUpper; linarith
  have hOuter : J ⊆ Ioo (η/2) (1-η/2) := by
    apply Ioo_subset_Ioo
    · unfold originalJetLower; linarith
    · unfold originalJetUpper; linarith
  have hReg := native_patch_regular H S side (sheetRead f χ ∘ γ)
    hU hSub hSmooth hRank hPaste hAxis hδ
  have hRead := hChart.2.2.2.2.2.2.2.2
  have hSheet (t : ℝ) (ht : t ∈ J) := sheet_tube_actual_derivative M ((hRead t (hMiddle ht)).1)
  have hColumns := nativeWhitneyEdgeNormalColumnsTarget_holds X M.chart M.base V sheet
    M.radius l u M.extension.map γ (sheetRead f χ ∘ γ) S ν
    (η/2) (1-η/2) (originalJetLower η) (originalJetUpper η) δ hδ hOuter hMiddle hChart hReg
    (fun q hq => (hJet.target_and_sheet q hq).1) (fun t ht => (hSheet t ht).1)
    (fun t _ => hJet.normal_ne_zero t) hJet.axis_and_jet
  intro t ht p z a v D L A push dSource dSheet w n
  have hp : p ∈ nativeEdgeStrip η δ := ⟨hOuter ht,neg_lt_zero.mpr hδ,hδ⟩
  have hpM : p ∈ edgeBand (originalJetLower η) (originalJetUpper η) δ :=
    ⟨ht,neg_lt_zero.mpr hδ,hδ⟩
  obtain ⟨hGerm,hDS,hDR⟩ := pasted_edge_germ H S side hU hSub hSmooth hPaste hp
  have hValue : H z = S p := hGerm.eq_of_nhds
  have hBase : H z = sheetRead f χ a := hAxis t (hOuter ht)
  have hTank : H z ∈ M.chart.target := hValue.symm ▸ (hJet.target_and_sheet p hpM).1
  have hInv : M.chart.symm (H z) = (a,0) := (congrArg M.chart.symm hValue).trans (hJet.axis_and_jet t ht).1
  obtain ⟨_, hSheetRange, hPush, hKernel, hChain⟩ := hSheet t ht
  have hAK : A.ker = L := by dsimp [A,L]; rw [hBase]; exact hKernel
  obtain ⟨hT,hI,hLine,hDim,hTurn,_⟩ := hColumns t ht
  let D' : Plane →L[ℝ] VFour := mfderiv planeModel JFour S p
  let L' : Submodule ℝ VFour := (mfderiv IPlane JFour M.extension.map a).range
  let A' : VFour →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (mfderiv JFour TubeModel M.chart.symm (S p))
  change D'.range = D.range at hDR
  change D' = D.comp (edgeChangeD side t) at hDS
  change L' = L at hSheetRange
  have hAN : A' = A := by
    dsimp [A',A]
    rw [hValue]
  change A' (D' (1,0)) = 0 at hT
  change A' (D' (0,1)) = ν t at hI
  change D'.range ⊓ L' = ℝ ∙ (D' (1,0)) at hLine
  change Module.finrank ℝ (L'.map D'.range.mkQ) = 1 at hDim
  change A' n = Complex.I * ν t at hTurn
  obtain ⟨eT,eI⟩ := edge_change_read side t
  have dT : D' (1,0) = D (lensTangent side t) := by
    rw [hDS]
    exact congrArg D eT
  have dI : D' (0,1) = D (lensInward side) := by
    rw [hDS]
    exact congrArg D eI
  rw [hAN,dT] at hT
  rw [hAN,dI] at hI
  rw [hDR,hSheetRange,dT] at hLine
  rw [hDR,hSheetRange] at hDim
  rw [hAN] at hTurn
  have hγ : DifferentiableAt ℝ γ t :=
    ((hChart.2.2.2.2.2.1).contDiffAt (isOpen_Ioo.mem_nhds (hMiddle ht))).differentiableAt (by simp)
  have hγNe : v ≠ 0 := hChart.2.2.2.2.2.2.2.1 t (hMiddle ht)
  have hS' := (hReg.smooth.contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).mdifferentiableAt (by simp)
  have hSrc : (a,0) ∈ M.chart.source := by
    rw [M.source_eq]
    exact ⟨(hRead t (hMiddle ht)).1, mem_ball_self M.radius_pos⟩
  have hVals : (fun s : ℝ => S (s,0)) =ᶠ[𝓝 t] fun s => M.chart (γ s,0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hReg.axis s (hOuter hs)).trans (hRead s (hMiddle hs)).2.1.symm
  have hVel : D (lensTangent side t) = push (v,0) :=
    dT.symm.trans (strip_first_column hS' hSrc hγ hVals)
  have hSourceVec (b : ℂ) : push (b,0) = dSheet (dSource b) :=
    (hPush b).symm.trans (DFunLike.congr_fun hChain b)
  have hWheel : w ∈ L := by
    rw [← hSheetRange]
    exact ⟨Complex.I * v, hPush _⟩
  have hPI : Injective push :=
    ((M.chart.isLocalDiffeomorphAt TubeModel JFour ∞ hSrc).isInvertible_mfderiv (by simp)).injective
  have hWheelClass : D.range.mkQ w ≠ 0 := by
    intro he
    have hW : w ∈ D.range ⊓ L :=
      ⟨(Submodule.Quotient.mk_eq_zero D.range).mp he,hWheel⟩
    rw [hLine] at hW
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hW
    rw [hVel, ←map_smul] at hb
    have hx := congrArg Prod.fst (hPI hb)
    have hy : (b : ℂ) * v = Complex.I * v := by
      simpa only [Prod.smul_fst,Complex.real_smul] using hx
    have hImag := congrArg Complex.im (mul_right_cancel₀ hγNe hy)
    simp at hImag
  have hNormalLine : D.range.mkQ n ∉ L.map D.range.mkQ := by
    intro hn
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hn
    have hu' : A u = 0 := by change u ∈ A.ker; rwa [hAK]
    have hSub : n-u ∈ D.range := (Submodule.Quotient.mk_eq_zero D.range).mp (by
      change D.range.mkQ (n-u) = 0
      rw [map_sub,he,sub_self])
    rw [←hDR] at hSub
    obtain ⟨q,hq⟩ := hSub
    have hqA : A (D' q) = q.2 • ν t := by
      have heq : q = q.1 • ((1,0) : Plane) + q.2 • ((0,1) : Plane) := by
        apply Prod.ext <;> simp
      have hx : A (D' (1,0)) = 0 := dT.symm ▸ hT
      have hy : A (D' (0,1)) = ν t := dI.symm ▸ hI
      conv_lhs => rw [heq]
      simp only [map_add,map_smul,hx,hy,smul_zero,zero_add]
    have hb : A (D' q) = A (n-u) := congrArg A hq
    rw [map_sub,hu',sub_zero,hTurn,hqA] at hb
    have hh : (q.2 : ℂ) * ν t = Complex.I * ν t := by simpa only [Complex.real_smul] using hb
    have hImag := congrArg Complex.im (mul_right_cancel₀ (hJet.normal_ne_zero t) hh)
    simp at hImag
  exact ⟨hGerm,hBase,hTank,⟨χ.e.symm a,hBase.symm⟩,hInv,hDS,hDR,hAK,hVel,hVel.trans (hSourceVec v), hSourceVec (Complex.I*v),hT,hI,
    by rw [map_neg,map_neg,hI],hLine,hDim,hWheel,hWheelClass,hTurn,hNormalLine,
    actual_quarter_turn_det v hγNe,actual_quarter_turn_det (ν t) (hJet.normal_ne_zero t)⟩

end Poincare4D.H3.OriginalNativeLens
