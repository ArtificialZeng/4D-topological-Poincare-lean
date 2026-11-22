import H2R5Sanity
import H2FB3OpeningR3
import TriadR5CylinderCharts

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F.SidedCarrier
open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport
open DifferentialGeometry.Topology
open CompactTriadInterface (triadModel)
open TriadContractR5 (changeModelCharts changeModel_isManifold changeModel_id_smooth)
open TriadContractR5.Cylinder (E1 E3 E4 Sphere3 P X I0 coordinates modelDiffeomorph)
open TriadContractR51.Cylinder (noHandles51)

abbrev Ambient := E1 × Sphere3
abbrev ambientModel := (𝓘(ℝ,E1)).prod 𝓘(ℝ,E3)

private def ambientCoordinates : ModelProd E1 E3 ≃ₜ Euclidean4 :=
  coordinates.toHomeomorph

instance ambientCharts : ChartedSpace Euclidean4 Ambient :=
  changeModelCharts (M := Ambient) ambientCoordinates

instance ambientSmooth : IsManifold 𝓘(ℝ,Euclidean4) ∞ Ambient := by
  exact changeModel_isManifold (M := Ambient) (ambientModel.transContinuousLinearEquiv coordinates)
    𝓘(ℝ,Euclidean4) ambientCoordinates (fun _ => rfl)
    coordinates.apply_symm_apply

private def ambientDiffeo : Ambient ≃ₘ^∞⟮ambientModel, 𝓘(ℝ,Euclidean4)⟯ Ambient :=
  (ContinuousLinearEquiv.toTransContinuousLinearEquiv ambientModel Ambient coordinates).trans
    { toEquiv := Equiv.refl _
      contMDiff_toFun := (changeModel_id_smooth (M := Ambient) (ambientModel.transContinuousLinearEquiv coordinates)
        𝓘(ℝ,Euclidean4) ambientCoordinates (fun _ => rfl)
        coordinates.apply_symm_apply).1
      contMDiff_invFun := (changeModel_id_smooth (M := Ambient) (ambientModel.transContinuousLinearEquiv coordinates)
        𝓘(ℝ,Euclidean4) ambientCoordinates (fun _ => rfl)
        coordinates.apply_symm_apply).2 }

abbrev fullCap : Opens Ambient := ⊤

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def lineCoord : ℝ ≃L[ℝ] E1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))).symm

private def baseInclusion (p : P) : Ambient := (lineCoord p.1.val,p.2)

private theorem baseInclusion_smooth :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ,Euclidean4) ∞ baseInclusion := by
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (fun t : unitInterval => (t : ℝ)) :=
    contMDiff_subtypeVal_Icc
  have h := (lineCoord.toContinuousLinearMap.contDiff.contMDiff.comp ht).prodMap
    (contMDiff_id (I := 𝓘(ℝ,E3)) (M := Sphere3) (n := ∞))
  exact (ambientDiffeo.contMDiff.comp h).comp modelDiffeomorph.symm.contMDiff

def fullLift (x : Ambient × unitInterval) : W fullCap := ⟨x,Or.inr (by simp [fullCap])⟩

theorem fullLift_smooth : ContMDiff nativeModel nativeModel ∞ fullLift := by
  change ContMDiff nativeModel nativeModel ∞
    (fun x : Ambient × unitInterval => (⟨x,_⟩ : CappedBoundary.cappedOpen fullCap))
  exact (ContMDiff.subtypeVal_comp_iff (CappedBoundary.cappedOpen fullCap) _).mp contMDiff_id

/-- Realize the accepted annular sided cylinder inside a boundaryless
four-dimensional ambient base with the standard capped height. -/
def sidedFinal (x : X) : W fullCap := fullLift (baseInclusion x.1,x.2)

theorem sidedFinal_smooth : ContMDiff triadModel nativeModel ∞ sidedFinal :=
  fullLift_smooth.comp (baseInclusion_smooth.prodMap contMDiff_id)

theorem sidedFinal_injective : Injective sidedFinal := by
  intro x y h
  have h0 : baseInclusion x.1 = baseInclusion y.1 := congrArg (fun q : W fullCap => q.val.1) h
  have h1 : x.2 = y.2 := congrArg (fun q : W fullCap => q.val.2) h
  exact Prod.ext (Prod.ext
    (Subtype.ext (lineCoord.injective (congrArg Prod.fst h0))) (congrArg (fun p : Ambient => p.2) h0)) h1

def sidedCore : CanonicalPresentationR5 fullCap where
  spaces := H2R5.Sanity.spaces
  triad := noHandles51
  final := ⟨sidedFinal,sidedFinal_smooth.continuous⟩
  final_embedding := sidedFinal_smooth.continuous.isClosedEmbedding sidedFinal_injective

theorem sidedCarrier_nonempty : sidedCore.imageTriad.side.Nonempty :=
  TriadContractR51.Cylinder.noHandles51_side_nonempty.image _

/-- Base and cap coordinates of the actual marked carrier. -/
theorem sidedCarrier_eq :
    sidedCore.carrier = {w : W fullCap | lineCoord.symm w.val.1.1 ∈ Icc (0 : ℝ) 1} := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    change lineCoord.symm (lineCoord x.1.1.val) ∈ Icc _ _
    rw [lineCoord.symm_apply_apply]
    exact x.1.1.property
  · intro hw
    let x : X := ((⟨lineCoord.symm w.val.1.1,hw⟩,w.val.1.2),w.val.2)
    refine ⟨x,Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl)⟩
    exact lineCoord.apply_symm_apply _

private def undoSidedFinal (x : W fullCap) : X :=
  ((Set.projIcc (0 : ℝ) 1 zero_le_one (lineCoord.symm x.val.1.1), x.val.1.2),x.val.2)

private theorem undoSidedFinal_comp : undoSidedFinal ∘ sidedFinal = id := by
  funext x
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      change (Set.projIcc (0 : ℝ) 1 zero_le_one (lineCoord.symm (lineCoord x.1.1.val))).val = _
      rw [lineCoord.symm_apply_apply,Set.projIcc_of_mem zero_le_one x.1.1.property]
      rfl
    · rfl
  · rfl

private theorem undoSidedFinal_smooth :
    ContMDiffOn nativeModel triadModel ∞ undoSidedFinal sidedCore.carrier := by
  have hpull : ContMDiff nativeModel nativeModel ∞ (Subtype.val : W fullCap → Ambient × unitInterval) :=
    contMDiff_subtype_val (U := CappedBoundary.cappedOpen fullCap)
  have hbase : ContMDiff nativeModel ambientModel ∞ (fun w : W fullCap => w.val.1) :=
    ambientDiffeo.symm.contMDiff.comp (contMDiff_fst.comp hpull)
  have hline : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (fun w : W fullCap => lineCoord.symm w.val.1.1) :=
    lineCoord.symm.toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_fst.comp hbase)
  have hSphere : ContMDiff nativeModel 𝓘(ℝ,E3) ∞ (fun w : W fullCap => w.val.1.2) :=
    contMDiff_snd.comp hbase
  have htime : ContMDiff nativeModel (𝓡∂ 1) ∞ (fun w : W fullCap => w.val.2) :=
    contMDiff_snd.comp hpull
  have hInt : ContMDiffOn nativeModel (𝓡∂ 1) ∞
      (fun w : W fullCap => Set.projIcc (0 : ℝ) 1 zero_le_one (lineCoord.symm w.val.1.1))
      sidedCore.carrier :=
    contMDiffOn_projIcc.comp hline.contMDiffOn (by
      intro w hw
      change lineCoord.symm w.val.1.1 ∈ Icc (0 : ℝ) 1
      rw [sidedCarrier_eq] at hw
      exact hw)
  have hP : ContMDiffOn nativeModel (𝓡∂ 4) ∞
      (fun w : W fullCap =>
        (Set.projIcc (0 : ℝ) 1 zero_le_one (lineCoord.symm w.val.1.1), w.val.1.2))
      sidedCore.carrier :=
    modelDiffeomorph.contMDiff.comp_contMDiffOn (hInt.prodMk hSphere.contMDiffOn)
  exact hP.prodMk htime.contMDiffOn

theorem sidedFinal_tangent (x : X) :
    Injective (mfderiv triadModel nativeModel sidedFinal x) := by
  have hf := (sidedFinal_smooth.mdifferentiableAt (x := x) (by simp)).mdifferentiableWithinAt
    (s := (univ : Set X))
  have hg := (undoSidedFinal_smooth.mdifferentiableOn (by simp))
    (sidedFinal x) (mem_range_self x)
  have hing : MapsTo sidedFinal univ sidedCore.carrier := fun y _ => mem_range_self y
  have hchain := mfderivWithin_comp x hg hf hing (uniqueMDiffWithinAt_univ triadModel)
  rw [mfderivWithin_univ, mfderivWithin_univ,undoSidedFinal_comp,mfderiv_id] at hchain
  intro a b hab
  have h (z : TangentSpace triadModel x) :
      z = (mfderivWithin nativeModel triadModel undoSidedFinal sidedCore.carrier (sidedFinal x))
        (mfderiv triadModel nativeModel sidedFinal x z) :=
    DFunLike.congr_fun hchain z
  rw [h a,h b,hab]

end Poincare4D.H2F.SidedCarrier
