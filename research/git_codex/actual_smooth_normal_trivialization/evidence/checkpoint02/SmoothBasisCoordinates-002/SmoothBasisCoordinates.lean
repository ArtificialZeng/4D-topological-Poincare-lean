import SmoothBasisAlgebra

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} (Ω : Opens ℂ)
local instance : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
section Generic
variable [FiberBundle ℂ (NormalFiber d (Ω : Set ℂ))]
  [VectorBundle ℝ ℂ (NormalFiber d (Ω : Set ℂ))]
  [ContMDiffVectorBundle ∞ ℂ (NormalFiber d (Ω : Set ℂ)) IPlane]

/-- Smoothness of the ACTUAL basis matrix in a fixed canonical local chart. -/
theorem frameMatrix_contMDiffAt
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (hb : ∀ i,ContMDiff IPlane (IPlane.prod IPlane) ∞
      (fun z=>(⟨z,b z i⟩ : NormalTotal d (Ω : Set ℂ))))
    (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ)))) [MemTrivializationAtlas e]
    {z : Ω} (hz : z∈e.baseSet) :
    ContMDiffAt IPlane 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞ (frameMatrix e b) z := by
  have h0 := (e.contMDiffAt_section_iff hz).mp (hb 0 z)
  have h1 := (e.contMDiffAt_section_iff hz).mp (hb 1 z)
  exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).contMDiff.contMDiffAt.comp_of_eq h0 rfl).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM).contMDiff.contMDiffAt.comp_of_eq h1 rfl)

/-- Smooth matrix inversion is applied only to the genuine invertible basis matrix. -/
theorem frameMatrix_inverse_contMDiffAt
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (hb : ∀ i,ContMDiff IPlane (IPlane.prod IPlane) ∞
      (fun z=>(⟨z,b z i⟩ : NormalTotal d (Ω : Set ℂ))))
    (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ)))) [MemTrivializationAtlas e]
    {z : Ω} (hz : z∈e.baseSet) :
    ContMDiffAt IPlane 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞
      (fun y=>ContinuousLinearMap.inverse (frameMatrix e b y)) z := by
  exact (contDiffAt_map_inverse (localBasisEquiv e b z hz)).contMDiffAt.comp_of_eq
    (frameMatrix_contMDiffAt (Ω:=Ω) b hb e hz) (frameMatrix_eq e b z hz)

/-- Inverse matrix coordinates agree with the literal quotient-basis coordinates. -/
theorem frameMatrix_inverse_coordinate
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ)))) [e.IsLinear ℝ]
    {z : Ω} (hz : z∈e.baseSet) (q : DiskNormalQuotient d z) :
    ContinuousLinearMap.inverse (frameMatrix e b z) (e ⟨z,q⟩).2=basisCoordinate (b z) q := by
  rw [frameMatrix_eq e b z hz,ContinuousLinearMap.inverse_equiv]
  change (localBasisEquiv e b z hz).symm (e ⟨z,q⟩).2=basisCoordinate (b z) q
  apply (localBasisEquiv e b z hz).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (e ⟨z,q⟩).2=(e.linearEquivAt ℝ z hz) ((basisCoordinate (b z)).symm (basisCoordinate (b z) q))
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The forward map is smooth in the canonical total-space manifold. -/
theorem basisForward_contMDiff
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (hb : ∀ i,ContMDiff IPlane (IPlane.prod IPlane) ∞
      (fun z=>(⟨z,b z i⟩ : NormalTotal d (Ω : Set ℂ)))) :
    ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (basisForward b) := by
  intro p
  let e := trivializationAt ℂ (NormalFiber d (Ω : Set ℂ)) p.proj
  have hp : p.proj∈e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hproj : ContMDiff (IPlane.prod IPlane) IPlane ∞ (π ℂ (NormalFiber d (Ω : Set ℂ))) :=
    Bundle.contMDiff_proj _
  have hlocal := (Bundle.contMDiffAt_totalSpace.mp
    (contMDiffAt_id : ContMDiffAt (IPlane.prod IPlane) (IPlane.prod IPlane) ∞
      (id : NormalTotal d (Ω : Set ℂ)→NormalTotal d (Ω : Set ℂ)) p)).2
  have hMinv := (frameMatrix_inverse_contMDiffAt (Ω:=Ω) b hb e hp).comp_of_eq hproj.contMDiffAt rfl
  have hsecond := hMinv.clm_apply hlocal
  apply hproj.contMDiffAt.prodMk
  apply hsecond.congr_of_eventuallyEq
  filter_upwards [hproj.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hp)] with q hq
  exact (frameMatrix_inverse_coordinate (Ω:=Ω) b e hq q.2).symm

/-- Jointly smooth inverse coordinates: a true linear combination of the same basis. -/
theorem basisInverse_contMDiff
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (hb : ∀ i,ContMDiff IPlane (IPlane.prod IPlane) ∞
      (fun z=>(⟨z,b z i⟩ : NormalTotal d (Ω : Set ℂ)))) :
    ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (basisInverse b) := by
  intro p
  let e := trivializationAt ℂ (NormalFiber d (Ω : Set ℂ)) p.1
  have hp : p.1∈e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hM := (frameMatrix_contMDiffAt (Ω:=Ω) b hb e hp).comp_of_eq
    (contMDiffAt_fst : ContMDiffAt (IPlane.prod IPlane) IPlane ∞
      (Prod.fst : ↥(Ω : Set ℂ) × ℂ → (Ω : Set ℂ)) p) rfl
  have hsecond := hM.clm_apply (contMDiffAt_snd : ContMDiffAt (IPlane.prod IPlane) IPlane ∞
    (Prod.snd : ↥(Ω : Set ℂ) × ℂ → ℂ) p)
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_fst,?_⟩
  apply hsecond.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hp)] with q hq
  exact (frameMatrix_apply e b q.1 hq q.2).symm

end Generic

theorem smoothBasisCoordinates_of_sections (hd : ContMDiff IPlane JFour ∞ d)
    (C : ∀ z : Ω,ImmersionChart d z)
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (hb : letI := normalFiberBundle hd (Ω : Set ℂ) C
      letI := normalVectorBundle hd (Ω : Set ℂ) C
      letI := quotient_contMDiffVectorBundle hd Ω C
      ∀ i,ContMDiff IPlane (IPlane.prod IPlane) ∞
        (fun z=>(⟨z,b z i⟩ : NormalTotal d (Ω : Set ℂ)))) :
    smoothBasisCoordinates hd Ω C b := by
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  letI := quotient_contMDiffVectorBundle hd Ω C
  exact ⟨basisForward_contMDiff (Ω:=Ω) b hb,basisInverse_contMDiff (Ω:=Ω) b hb⟩

end Poincare4D.ActualSmoothNormalTrivialization
