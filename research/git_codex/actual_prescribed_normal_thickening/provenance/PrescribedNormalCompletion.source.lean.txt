import SmoothCoordinatesConsumers
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation

/-- Determinant of the prescribed vector and its positive quarter-turn. -/
theorem rotated_determinant_pos {c : ℂ} (hc : c≠0) : 0<c.re^2+c.im^2 := by
  by_cases hr : c.re=0
  · have hi : c.im≠0 := by
      intro hi
      apply hc
      apply Complex.ext <;> simp [hr,hi]
    nlinarith [sq_pos_of_ne_zero hi]
  · nlinarith [sq_pos_of_ne_zero hr,sq_nonneg c.im]

/-- The determinant, rather than a desired completion, supplies this real basis. -/
def rotatedComplexBasis (c : ℂ) (hdet : 0<c.re^2+c.im^2) : Module.Basis (Fin 2) ℝ ℂ :=
  Complex.basisOneI.map
    ((LinearEquiv.smulOfNeZero ℂ (M:=ℂ) c (by intro h; simp [h] at hdet)).restrictScalars ℝ)

@[simp] theorem rotatedComplexBasis_zero (c : ℂ) (hdet : 0<c.re^2+c.im^2) :
    rotatedComplexBasis c hdet 0=c := by simp [rotatedComplexBasis]
@[simp] theorem rotatedComplexBasis_one (c : ℂ) (hdet : 0<c.re^2+c.im^2) :
    rotatedComplexBasis c hdet 1=Complex.I*c := by simp [rotatedComplexBasis,mul_comm]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S : Set ℂ}

/-- Coefficients use the genuine global quotient coordinates; junk outside the room is zero. -/
def originalCoefficient (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (z : ℂ) : ℂ :=
  if hz : z∈B.room.omega then
    basisCoordinate (B.basis ⟨z,hz⟩) (Submodule.Quotient.mk (u z)) else 0

@[simp] theorem originalCoefficient_on_room (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (z : B.room.omega) :
    originalCoefficient B u z=basisCoordinate (B.basis z) (Submodule.Quotient.mk (u z)) := by
  simp only [originalCoefficient,dite_eq_left z.property]

/-- Smooth coefficients are DERIVED through nativeQuotient and the smooth forward map. -/
theorem originalCoefficient_contMDiffAt (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) {z : B.room.omega}
    (hu : ContMDiffAt IPlane JFour.tangent ∞ (fun y=>(⟨d y,u y⟩ : TangentBundle JFour X)) z) :
    ContMDiffAt IPlane IPlane ∞ (originalCoefficient B u) z := by
  let Ω := B.room.omega
  letI : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
  letI := normalFiberBundle hd (Ω : Set ℂ) B.charts
  letI := normalVectorBundle hd (Ω : Set ℂ) B.charts
  letI := quotient_contMDiffVectorBundle hd Ω B.charts
  have hq := quotientSection_contMDiffAt hd Ω B.charts u hu
  have hf : ContMDiffAt IPlane IPlane ∞
      (fun y : (Ω : Set ℂ)=>basisCoordinate (B.basis y) (Submodule.Quotient.mk (u y))) z :=
    (B.smooth.1.contMDiffAt.comp_of_eq hq rfl).snd
  apply (contMDiffAt_subtype_iff (U:=Ω)).mp
  convert! hf using 1
  funext y
  exact originalCoefficient_on_room B u y

/-- The original prescribed u is unchanged; only the second vector is constructed. -/
def rotatedNative (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (z : ℂ) : TangentSpace JFour (d z) :=
  -(originalCoefficient B u z).im • B.frame 0 z+(originalCoefficient B u z).re • B.frame 1 z

/-- Primitive native smoothness is proved in the genuine pullback tangent bundle. -/
theorem rotatedNative_contMDiffAt (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) {z : B.room.omega}
    (hu : ContMDiffAt IPlane JFour.tangent ∞ (fun y=>(⟨d y,u y⟩ : TangentBundle JFour X)) z) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y=>(⟨d y,rotatedNative B u y⟩ : TangentBundle JFour X)) z := by
  let Ω := B.room.omega
  letI : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  letI : ∀ y : (Ω : Set ℂ),AddCommGroup
      (Bundle.Pullback (fun z : (Ω : Set ℂ)=>d z) (TangentSpace JFour) y) :=
    fun y=>inferInstanceAs (AddCommGroup (TangentSpace JFour (d y)))
  have hc : ContMDiffAt IPlane IPlane ∞ (fun y : (Ω : Set ℂ)=>originalCoefficient B u y) z :=
    (contMDiffAt_subtype_iff (U:=Ω)).mpr (originalCoefficient_contMDiffAt B u hu)
  have ha := ((Complex.imCLM.contMDiff.contMDiffAt).comp_of_eq hc rfl).neg
  have hb := (Complex.reCLM.contMDiff.contMDiffAt).comp_of_eq hc rfl
  have h0 := nativeRestricted_contMDiffAt hd Ω (B.frame 0)
    ((B.frame_smooth 0).contMDiffAt (Ω.isOpen.mem_nhds z.property))
  have h1 := nativeRestricted_contMDiffAt hd Ω (B.frame 1)
    ((B.frame_smooth 1).contMDiffAt (Ω.isOpen.mem_nhds z.property))
  have hw := (ha.smul_section h0).add_section (hb.smul_section h1)
  have hn : ContMDiffAt IPlane JFour.tangent ∞
      (fun y : (Ω : Set ℂ)=>(⟨d y,rotatedNative B u y⟩ : TangentBundle JFour X)) z :=
    (nativeLift_contMDiff Ω d hd).contMDiffAt.comp_of_eq hw rfl
  exact (contMDiffAt_subtype_iff (U:=Ω)).mp hn

/-- Literal quotient coordinates of the produced native second vector. -/
theorem rotatedNative_coordinate (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (z : B.room.omega) :
    basisCoordinate (B.basis z) (Submodule.Quotient.mk (rotatedNative B u z))=
      Complex.I*originalCoefficient B u z := by
  change basisCoordinate (B.basis z) ((mfderiv IPlane JFour d z).range.mkQ
    (-(originalCoefficient B u z).im • B.frame 0 z+(originalCoefficient B u z).re • B.frame 1 z))=_
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  change -(originalCoefficient B u z).im • basisCoordinate (B.basis z) (Submodule.Quotient.mk (B.frame 0 z))+
    (originalCoefficient B u z).re • basisCoordinate (B.basis z) (Submodule.Quotient.mk (B.frame 1 z))=_
  rw [←B.basis_eq z 0,←B.basis_eq z 1,basisCoordinate_zero,basisCoordinate_one]
  apply Complex.ext <;> simp

/-- Genuine real basis with the ORIGINAL u, supplied by its nonzero coordinate determinant. -/
theorem original_rotated_quotient_basis (B : SmoothNormalCoordinateData d hd S)
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (z : B.room.omega)
    (hn : originalCoefficient B u z≠0) :
    ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
      b 0=(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z) ∧
      b 1=(Submodule.Quotient.mk (rotatedNative B u z) : DiskNormalQuotient d z) := by
  let c := originalCoefficient B u z
  let b := (rotatedComplexBasis c (rotated_determinant_pos hn)).map (basisCoordinate (B.basis z)).symm
  refine ⟨b,?_,?_⟩
  · change (basisCoordinate (B.basis z)).symm (rotatedComplexBasis c (rotated_determinant_pos hn) 0)=_
    rw [rotatedComplexBasis_zero]
    change (basisCoordinate (B.basis z)).symm (originalCoefficient B u z)=_
    rw [originalCoefficient_on_room,LinearEquiv.symm_apply_apply]
  · apply (basisCoordinate (B.basis z)).injective
    change basisCoordinate (B.basis z) ((basisCoordinate (B.basis z)).symm
      (rotatedComplexBasis c (rotated_determinant_pos hn) 1))=_
    rw [LinearEquiv.apply_symm_apply,rotatedComplexBasis_one,rotatedNative_coordinate]

/-- Exact CP2 original-input theorem: shrink the ACTUAL room and retain prescribed u. -/
theorem actualPrescribedNormalCompletionTarget_holds : actualPrescribedNormalCompletionTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint u O hO hSO hu hnonzero
  obtain ⟨B⟩ := actualSmoothNormalCoordinatesTarget_holds X d hd S hS himm hint
  let V : Set ℂ := ((B.room.omega : Set ℂ)∩O)∩{z | originalCoefficient B u z≠0}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨⟨hz,hzO⟩,hn⟩
    have hc := originalCoefficient_contMDiffAt B u (z:=⟨z,hz⟩) (hu.contMDiffAt (hO.mem_nhds hzO))
    filter_upwards [B.room.omega.isOpen.mem_nhds hz,hO.mem_nhds hzO,hc.continuousAt.eventually_ne hn]
      with y hy hyO hyn
    exact ⟨⟨hy,hyO⟩,hyn⟩
  have hSV : S⊆V := by
    intro z hz
    have hB := B.room.contains hz
    refine ⟨⟨hB,hSO hz⟩,?_⟩
    intro hc
    apply hnonzero z hz
    apply (basisCoordinate (B.basis ⟨z,hB⟩)).injective
    rw [map_zero]
    exact (originalCoefficient_on_room B u ⟨z,hB⟩).symm.trans hc
  let R : RegularRoom d S := {
    omega:=⟨V,hV⟩
    contains:=hSV
    injective_derivative:=fun z hz=>B.room.injective_derivative z hz.1.1
    native_interior:=fun z hz=>B.room.native_interior z hz.1.1 }
  refine ⟨R,(fun _ hz=>hz.1.2),?_,rotatedNative B u,?_,?_⟩
  · intro z hz hq
    apply hz.2
    rw [show originalCoefficient B u z=basisCoordinate (B.basis ⟨z,hz.1.1⟩) (Submodule.Quotient.mk (u z))
      from originalCoefficient_on_room B u ⟨z,hz.1.1⟩]
    rw [hq,map_zero]
  · intro z hz
    exact (rotatedNative_contMDiffAt B u (z:=⟨z,hz.1.1⟩)
      (hu.contMDiffAt (hO.mem_nhds hz.1.2))).contMDiffWithinAt
  · intro z hz
    exact original_rotated_quotient_basis B u ⟨z,hz.1.1⟩ hz.2

/-- Expanded raw SAME-u consumer, including literal original first vector. -/
theorem exact_raw_prescribed_normal_completion_consumer
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (hS : IsCompact S) [ContractibleSpace S]
    (himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (u : ∀ z : ℂ,TangentSpace JFour (d z)) (O : Set ℂ) (hO : IsOpen O) (hSO : S⊆O)
    (hu : ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (hn : ∀ z∈S,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0) :
    ∃ R : RegularRoom d S,(R.omega : Set ℂ)⊆O ∧
      (∀ z∈R.omega,(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z)≠0) ∧
      ∃ w : ∀ z : ℂ,TangentSpace JFour (d z),
        ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,w z⟩ : TangentBundle JFour X)) R.omega ∧
        ∀ z∈R.omega,∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z),
          b 0=(Submodule.Quotient.mk (u z) : DiskNormalQuotient d z) ∧
          b 1=(Submodule.Quotient.mk (w z) : DiskNormalQuotient d z) :=
  actualPrescribedNormalCompletionTarget_holds X d hd S hS himm hint u O hO hSO hu hn

end Poincare4D.ActualSmoothNormalTrivialization
