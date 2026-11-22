import B2CProductSidedInputR3b
import B2CStripFormulaR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2
private local instance : IsManifold fiveModel ∞ PW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ PW
  infer_instance

private def workingSlice := productHeightR2 ⁻¹' Icc (1/4 : ℝ) (3/4)
private def endpointBands := productHeightR2 ⁻¹' (Iic (1/8 : ℝ) ∪ Ici (7/8))

theorem exists_product_window_fieldR3b :
    ∃ G : GradientLikeStrip fiveModel productHeightR2 (1/4) (3/4) ∅,
      (∀ x ∈ workingSlice, G.V x = productBoundaryR2.Vref x) ∧
      (∀ x ∈ endpointBands, G.V x = 0) := by
  letI : CompactSpace PW := ⟨productTriadR2.compact⟩
  have hH : Continuous productHeightR2 := productBoundaryR2.smooth.continuous
  have hK : IsClosed workingSlice := isClosed_Icc.preimage hH
  have hE : IsClosed endpointBands := (isClosed_Iic.union isClosed_Ici).preimage hH
  have hDis : Disjoint endpointBands workingSlice := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    change productHeightR2 x ≤ 1/8 ∨ 7/8 ≤ productHeightR2 x at hx
    change 1/4 ≤ productHeightR2 x ∧ productHeightR2 x ≤ 3/4 at hy
    rcases hx with hl | hh <;> linarith [hy.1,hy.2]
  obtain ⟨ν,hν0,hν1,hν01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed nativeModel
    (n := ⊤) hE hK hDis
  have hv0 (x : PW) (hx : x ∈ endpointBands) : ν x = 0 :=
    (show (fun y => ν y) =ᶠ[𝓝 x] (fun _ => 0) from hν0.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  have hv1 (x : PW) (hx : x ∈ workingSlice) : ν x = 1 :=
    (show (fun y => ν y) =ᶠ[𝓝 x] (fun _ => 1) from hν1.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds
  let V (x : PW) : TangentSpace fiveModel x := ν x • productBoundaryR2.Vref x
  have hνS : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ ν :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr ν.contMDiff
  have hV := ContMDiff.smul_section (I := fiveModel) (F := Fin 5 → ℝ)
    (V := fun x : PW => TangentSpace fiveModel x) (f := ν) (s := productBoundaryR2.Vref)
    hνS productBoundaryR2.Vref_smooth
  have hRate (x : PW) : dfV fiveModel productHeightR2 V x = -ν x := by
    change (mfderiv fiveModel 𝓘(ℝ,ℝ) productHeightR2 x) (ν x • productBoundaryR2.Vref x) = _
    rw [map_smul]
    change ν x • dfV fiveModel productHeightR2 productBoundaryR2.Vref x = _
    rw [show dfV fiveModel productHeightR2 productBoundaryR2.Vref x = -1 from productUnitSlopeR3b x]
    simp
  have hUnit (x : PW) (hx : x ∈ workingSlice) : dfV fiveModel productHeightR2 V x = -1 := by
    rw [hRate,hv1 _ hx]
  have hEmpty (x : PW) (hx : x ∈ (∅ : Finset PW)) : False := by simpa using hx
  let G : GradientLikeStrip fiveModel productHeightR2 (1/4) (3/4) ∅ :=
    { V := V
      smooth := hV
      compact := isClosed_tsupport V |>.isCompact
      rate := fun x => by
        change -1 ≤ dfV fiveModel productHeightR2 V x ∧ dfV fiveModel productHeightR2 V x ≤ 0
        rw [hRate]
        exact ⟨neg_le_neg (hν01 x).2,neg_nonpos.mpr (hν01 x).1⟩
      chart := fun x hx => (hEmpty x hx).elim
      disjoint := fun x hx => (hEmpty x hx).elim
      inStrip := fun x hx => (hEmpty x hx).elim
      unit := fun x hx _ => hUnit x hx
      neg := fun x hx _ => by
        change dfV fiveModel productHeightR2 V x < 0
        rw [hUnit x hx]
        norm_num
      rm := fun x hx => (hEmpty x hx).elim
      hrm := fun x hx => (hEmpty x hx).elim
      model := fun x hx => (hEmpty x hx).elim }
  exact ⟨G,fun x hx => by change ν x • productBoundaryR2.Vref x = _; rw [hv1 _ hx,one_smul],
    fun x hx => by change ν x • productBoundaryR2.Vref x = _; rw [hv0 _ hx,zero_smul]⟩

namespace StandaloneR3b

/-- A compact model with a genuinely activated equality on a longitudinal
protected side. The witness lies at height 1/2, strictly inside the window. -/
theorem exists_product_nonempty_active_sideR3b :
    ∃ (c : Sphere4) (A : AdmissibleInputR3 (productSidedBoundaryR3b c (1/2)))
      (S : AdmissibleState A) (G : GradientLikeStrip fiveModel S.val.f (1/4) (3/4) ∅) (x : PW),
      B2CActiveStripBand A S.val G ∧ x ∈ A.side ∧
      x ∈ closure (productSidedBoundaryR3b c (1/2)).N ∩ productTriadR2.carrier ∧
      S.val.f x = 1/2 ∧ G.V x = S.val.V x := by
  let c : Sphere4 := Classical.choice inferInstance
  let A := productSidedInputR3b c (1/2)
  let S := productSidedSeedR3b c (1/2)
  obtain ⟨G,hG,_⟩ := exists_product_window_fieldR3b
  have hEq (x : PW) (hx : S.val.f x ∈ Icc (1/4 : ℝ) (3/4)) : G.V x = S.val.V x :=
    hG x hx
  have hBand : B2CActiveStripBand A S.val G := by
    refine ⟨by change (1/8 : ℝ) < 1/4; norm_num,
      by change (3/4 : ℝ) < 1 - 1/8; norm_num,fun x _ hx => hEq x hx,?_⟩
    have hDef : {x | S.val.f x ∈ Icc (1/4 : ℝ) (3/4) ∧
        dfV fiveModel S.val.f G.V x ≠ -1} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hx.2
      change (mfderiv fiveModel 𝓘(ℝ,ℝ) S.val.f x) (G.V x) = (-1 : ℝ)
      rw [hEq x hx.1]
      exact productUnitSlopeR3b x
    rw [hDef,closure_empty]
    exact empty_subset _
  let x := productLiftR2 (c,⟨1/2,by constructor <;> norm_num⟩)
  have hS : x ∈ A.side := productSidedInput_side_pointR3b c (by norm_num) _
  have hColl : x ∈ closure (productSidedBoundaryR3b c (1/2)).N ∩ productTriadR2.carrier := by
    rw [A.partition]
    exact Or.inr hS
  have hx : S.val.f x ∈ Icc (1/4 : ℝ) (3/4) := by
    change (1/2 : ℝ) ∈ Icc (1/4) (3/4)
    constructor <;> norm_num
  exact ⟨c,A,S,G,x,hBand,hS,hColl,rfl,hBand.fixed x hColl hx⟩

end StandaloneR3b
end Poincare4D.B2S
