import NativeWhitneyPipingLowerAdaptedChartLiteral
import NativeWhitneyPipingUpperAdaptedChartCore
import IsolatedMixedPlumbingCore
import NativeComplementaryDifferenceCore
import ClosedMixedPairCore
import PlumbingGeometry
import ExteriorIsolation

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyPipingLowerAdaptedChart
open ManifoldRelativeImmersion (IPlane ICoord JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalDiskIsolation (compact_complexLens)
open ActualOriginalIsolatedMixedPlumbing
  (isolatedMixedPlumbingTarget_holds nativeComplementaryDifferenceTarget_holds)
open ActualDoublePointPlumbing
  (openPolydisk openPolydisk_subset_closed swappedChart mem_swappedChart_target swap_mem_openPolydisk)
open ActualOriginalFiniteMixedPlumbing (mixedCell mixedCell_subset_neighborhood)
open ActualOriginalClosedMixedPairs
  (closedMixedPairRecognitionTarget_holds mixedCell_inverse_mapsTo mixedCell_chart_source leftCore rightCore)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyPipingUpperAdaptedChart
  (PipingModel PipingParameters pipingEndpointBox pipingAdaptedRead nativePipingAdaptedReadTarget_holds)

theorem nativeWhitneyPipingLowerAdaptedChartTarget_holds :
    nativeWhitneyPipingLowerAdaptedChartTarget := by
  intro X _ _ _ _ β g R γ p y h hβ hg hγ₀ hγ hReg hp hy hInterior hCompl hP hY cap disk
  have hComp := nativeComplementaryDifferenceTarget_holds X β g p y h hCompl
  obtain ⟨P⟩ := isolatedMixedPlumbingTarget_holds X β g hβ hg
    complexLens (closedBall (0 : ℂ) R) compact_complexLens (isCompact_closedBall _ _)
    p y (β p) rfl h hp (ball_subset_interior_closedBall hy) hInterior hComp hP
    (fun z hz he => hY z hz (he.trans h.symm))
  obtain ⟨Rec⟩ := closedMixedPairRecognitionTarget_holds X β g complexLens
    (closedBall (0 : ℂ) R) p y (β p) P
  let c := P.plumbing.normalForm.chart
  let ρ := P.plumbing.radius
  let V := openPolydisk ρ
  have hV : IsOpen V := isOpen_ball.prod isOpen_ball
  have hVc : V ⊆ c.target :=
    fun _ hz => P.plumbing.closed_target (openPolydisk_subset_closed ρ hz)
  have hInCell (z : ℂ × ℂ) (hz : z ∈ V) : c.symm z ∈ mixedCell P :=
    mixedCell_inverse_mapsTo P (openPolydisk_subset_closed ρ hz)
  have hSheet (sheet : Set X) (model : Set (ℂ × ℂ))
      (hModel : c '' (sheet ∩ mixedCell P) = model)
      (z : ℂ × ℂ) (hz : z ∈ V) : c.symm z ∈ sheet ↔ z ∈ model := by
    constructor
    · intro hs
      have hEq : c (c.symm z) = z := c.right_inv (hVc hz)
      have hm : z ∈ c '' (sheet ∩ mixedCell P) := ⟨c.symm z,⟨hs,hInCell z hz⟩,hEq⟩
      exact hModel ▸ hm
    · intro hm
      obtain ⟨x,hx,he⟩ := hModel.symm ▸ hm
      have hBack : c.symm (c x) = x := c.left_inv (mixedCell_chart_source P hx.2)
      have hEq : x = c.symm z := hBack.symm.trans (congrArg c.symm he)
      exact hEq ▸ hx.1
  have hCap (z : ℂ × ℂ) (hz : z ∈ V) : c.symm z ∈ cap ↔ z.1 = 0 :=
    (hSheet cap (rightCore ρ) Rec.right_model_image z hz).trans
      ⟨And.right,fun h0 => ⟨openPolydisk_subset_closed ρ hz,h0⟩⟩
  have hDisk (z : ℂ × ℂ) (hz : z ∈ V) : c.symm z ∈ disk ↔ z.2 = 0 :=
    (hSheet disk (leftCore ρ) Rec.left_model_image z hz).trans
      ⟨And.right,fun h0 => ⟨openPolydisk_subset_closed ρ hz,h0⟩⟩
  let A : ℝ → ℂ := fun _ => 0
  let N : ℝ → ℂ := fun s => γ s-p
  let W := γ ⁻¹' interior complexLens ∩ (N ⁻¹' ball (0 : ℂ) ρ ∩ (β ∘ γ) ⁻¹' P.neighborhood)
  have hN : ContDiff ℝ ∞ N := hγ.sub contDiff_const
  have hW : IsOpen W := (isOpen_interior.preimage hγ.continuous).inter
    ((isOpen_ball.preimage hN.continuous).inter
      (P.neighborhood_open.preimage (hβ.continuous.comp hγ.continuous)))
  have hN0 : N 0 = 0 := by
    change γ 0-p = 0
    rw [hγ₀,sub_self]
  have hD : deriv N 0 = deriv γ 0 := deriv_sub_const p
  have hW0 : (0 : ℝ) ∈ W := by
    refine ⟨?_,?_,?_⟩
    · change γ 0 ∈ interior complexLens
      rw [hγ₀]
      exact hp
    · change N 0 ∈ ball (0 : ℂ) ρ
      rw [hN0]
      exact mem_ball_self P.plumbing.radius_pos
    · change β (γ 0) ∈ P.neighborhood
      rw [hγ₀]
      exact P.center_mem
  have hV0 : (A 0,0) ∈ V :=
    ⟨mem_ball_self P.plumbing.radius_pos,mem_ball_self P.plumbing.radius_pos⟩
  obtain ⟨r,hr,hTime,e,hES,hET,hERead,hZero⟩ := nativePipingAdaptedReadTarget_holds
    A N 0 W V hW hW0 contDiff_const.contDiffOn hN.contDiffOn hN0
      (hD.symm ▸ hReg) hV hV0
  have hEPoint (q : PipingParameters) :
      e q = (q.1,γ q.2.1-p + q.2.2 • (Complex.I * deriv γ 0)) := by
    rw [hERead]
    change (0+q.1,γ q.2.1-p + q.2.2 • (Complex.I * deriv N 0)) = _
    rw [zero_add,hD]
  let F : PipingParameters → ℂ × ℂ := e.toPartialEquiv
  let Fi : ℂ × ℂ → PipingParameters := e.toPartialEquiv.symm
  let Es : Set PipingParameters := e.toPartialEquiv.source
  let Et : Set (ℂ × ℂ) := e.toPartialEquiv.target
  have hModel : 𝓘(ℝ,ℂ × ℂ) = TubeModel := modelWithCornersSelf_prod
  have hCharted : prodChartedSpace ℂ ℂ ℂ ℂ = chartedSpaceSelf (ℂ × ℂ) :=
    chartedSpaceSelf_prod
  let e' : PartialDiffeomorph PipingModel ICoord PipingParameters (ℂ × ℂ) ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      change ContMDiffOn PipingModel 𝓘(ℝ,ℂ × ℂ) ∞ F Es
      rw [hModel,← hCharted]
      exact e.contMDiffOn
    contMDiffOn_invFun := by
      change ContMDiffOn 𝓘(ℝ,ℂ × ℂ) PipingModel ∞ Fi Et
      rw [hModel,← hCharted]
      exact e.symm.contMDiffOn }
  let Ψ := e'.trans (swappedChart c).symm
  have hSwap (q : PipingParameters) (hq : q ∈ e.source) : (e q).swap ∈ V :=
    swap_mem_openPolydisk (hET (e.map_source hq))
  have hΨS : Ψ.source = pipingEndpointBox 0 r := by
    ext q
    change (q ∈ e.source ∧ e q ∈ (swappedChart c).target) ↔ _
    rw [← hES]
    exact ⟨And.left,fun hq => ⟨hq,mem_swappedChart_target c (hVc (hSwap q hq))⟩⟩
  have hΨRead (q : PipingParameters) : Ψ q = c.symm (e q).swap := rfl
  have hSrc (q : PipingParameters) (hq : q ∈ Ψ.source) : q ∈ e.source :=
    hES.symm ▸ (hΨS ▸ hq)
  have hΨT : Ψ.target ⊆ P.neighborhood := by
    intro x hx
    let q := Ψ.symm x
    have hq : q ∈ Ψ.source := Ψ.map_target hx
    have hN : c.symm (e q).swap ∈ P.neighborhood :=
      mixedCell_subset_neighborhood P (hInCell _ (hSwap q (hSrc q hq)))
    have heq : c.symm (e q).swap = x := (hΨRead q).symm.trans (Ψ.right_inv hx)
    exact heq ▸ hN
  have hChart (q : PipingParameters) (hq : q ∈ Ψ.source) :
      c (Ψ q) = (γ q.2.1-p + q.2.2 • (Complex.I * deriv γ 0),q.1) := by
    have hInv : c (c.symm (e q).swap) = (e q).swap := c.right_inv (hVc (hSwap q (hSrc q hq)))
    exact (congrArg c (hΨRead q)).trans (hInv.trans (congrArg Prod.swap (hEPoint q)))
  have hAxis (s : ℝ) (hs : s ∈ ball (0 : ℝ) r) :
      γ s ∈ interior complexLens ∧ γ s-p ∈ ball (0 : ℂ) ρ ∧
        β (γ s) ∈ P.neighborhood ∧ Ψ (0,(s,0)) = β (γ s) ∧
        Ψ.symm (β (γ s)) = (0,(s,0)) := by
    obtain ⟨hLens,hFoot,hPhys⟩ := hTime hs
    have hq : ((0 : ℂ),(s,(0 : ℝ))) ∈ Ψ.source := by
      rw [hΨS]
      exact ⟨mem_ball_self hr,hs,mem_ball_self hr⟩
    have he : e (0,(s,0)) = (0,γ s-p) := by
      simpa only [zero_smul,add_zero] using hEPoint (0,(s,0))
    have hβaxis := P.plumbing.left_eq (γ s-p) (ball_subset_closedBall hFoot)
    change c.symm (γ s-p,0) = β (p+(γ s-p)) at hβaxis
    rw [show p+(γ s-p) = γ s by abel] at hβaxis
    have hAxisPoint : Ψ (0,(s,0)) = β (γ s) :=
      (hΨRead (0,(s,0))).trans ((congrArg (fun z : ℂ × ℂ => c.symm z.swap) he).trans hβaxis)
    exact ⟨hLens,hFoot,hPhys,hAxisPoint,hAxisPoint ▸ Ψ.left_inv hq⟩
  have hCenter : Ψ (0,(0,0)) = g y := by
    have hZero := (hAxis 0 (mem_ball_self hr)).2.2.2.1
    rw [hγ₀] at hZero
    exact hZero.trans h.symm
  have hCapSource (q : PipingParameters) (hq : q ∈ Ψ.source) :
      Ψ q ∈ cap ↔ q.2.1 = 0 ∧ q.2.2 = 0 := by
    have hqE := hSrc q hq
    rw [hΨRead]
    exact (hCap _ (hSwap q hqE)).trans (hZero q hqE)
  have hDiskSource (q : PipingParameters) (hq : q ∈ Ψ.source) : Ψ q ∈ disk ↔ q.1 = 0 := by
    rw [hΨRead]
    have hFirst : (e q).1 = q.1 := congrArg Prod.fst (hEPoint q)
    exact (hDisk _ (hSwap q (hSrc q hq))).trans
      ⟨fun h0 => hFirst.symm.trans h0,fun h0 => hFirst.trans h0⟩
  refine ⟨P,r,hr,Ψ,hΨS,hΨT,hChart,hAxis,hCenter,hCapSource,hDiskSource,?_,?_⟩
  · intro x hx
    have hc := hCapSource (Ψ.symm x) (Ψ.map_target hx)
    have he : Ψ (Ψ.symm x) = x := Ψ.right_inv hx
    exact ⟨fun hxCap => hc.mp (he.symm ▸ hxCap),fun hCoord => he ▸ hc.mpr hCoord⟩
  · intro x hx
    have hd := hDiskSource (Ψ.symm x) (Ψ.map_target hx)
    have he : Ψ (Ψ.symm x) = x := Ψ.right_inv hx
    exact ⟨fun hxDisk => hd.mp (he.symm ▸ hxDisk),fun hCoord => he ▸ hd.mpr hCoord⟩

end Poincare4D.ActualNativeWhitneyPipingLowerAdaptedChart
#print axioms Poincare4D.ActualNativeWhitneyPipingLowerAdaptedChart.nativeWhitneyPipingLowerAdaptedChartTarget_holds
