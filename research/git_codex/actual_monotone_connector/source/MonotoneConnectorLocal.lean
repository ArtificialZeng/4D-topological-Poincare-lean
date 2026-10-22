import MonotoneConnectorArc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorLocal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets MonotoneConnectorArc
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {O : Set (CappedCylinder (U:Set P))} {a b delta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}

/-- Smooth actual tangent velocity along the given curve, without asserting
that it is already an ambient field. -/
theorem velocity_smoothOn {J : Set ℝ} (hJ : IsOpen J)
    (hc : ContMDiffOn 𝓘(ℝ,ℝ) nativeModel ∞ gamma J) :
    ContMDiffOn 𝓘(ℝ,ℝ) nativeModel.tangent ∞
      (fun t=>(⟨gamma t,mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)⟩ :
        TangentBundle nativeModel _)) J := by
  have hconst : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ)).tangent ∞
      (fun t=>(⟨t,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  intro t ht
  exact (((hc t ht).contMDiffAt (hJ.mem_nhds ht)).contMDiffAt_tangentMap
    (by simp)).comp t hconst.contMDiffAt |>.contMDiffWithinAt

/-- Actual tangent-bundle chart extension. Coefficients are evaluated at
original time g(x); at every arc point in the room this time equals its parameter. -/
theorem actualLocalVelocityExtensionTarget_holds :
    actualLocalVelocityExtensionTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ O hO hInt hReg a b delta gamma hArc t ht
  obtain ⟨J,hJ,hIJ,hgamma⟩ := hArc.smoothNear
  let E := Euclidean4×EuclideanSpace ℝ (Fin 1)
  let e := trivializationAt E (TangentSpace nativeModel) (gamma t)
  let velocity : ℝ→TangentBundle nativeModel (CappedCylinder (U:Set P)) :=
    fun s=>⟨gamma s,mfderiv 𝓘(ℝ,ℝ) nativeModel gamma s (1:ℝ)⟩
  have hv : ContMDiffOn 𝓘(ℝ,ℝ) nativeModel.tangent ∞ velocity J :=
    velocity_smoothOn hJ hgamma
  let L := J∩gamma ⁻¹' e.baseSet
  have hL : IsOpen L := hgamma.continuousOn.isOpen_inter_preimage hJ e.open_baseSet
  let Q := (O∩e.baseSet)∩g ⁻¹' L
  have hQ : IsOpen Q := (hO.inter e.open_baseSet).inter (hL.preimage D₀.smooth.continuous)
  have hQt : gamma t∈Q := by
    have hht := hArc.height t (central_subset_enlarged hArc ht)
    refine ⟨⟨hArc.inside t (central_subset_enlarged hArc ht),
      mem_baseSet_trivializationAt E (TangentSpace nativeModel) (gamma t)⟩,?_⟩
    change g (gamma t)∈J ∧ gamma (g (gamma t))∈e.baseSet
    rw [hht]
    exact ⟨hIJ (central_subset_enlarged hArc ht),mem_baseSet_trivializationAt E _ _⟩
  let coeff : CappedCylinder (U:Set P)→E := fun x=>(e (velocity (g x))).2
  let Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>e.symm x (coeff x)
  have hcoeff : ContMDiffOn nativeModel 𝓘(ℝ,E) ∞ coeff Q := by
    have he : ContMDiffOn nativeModel.tangent (nativeModel.prod 𝓘(ℝ,E)) ∞ e e.source :=
      e.contMDiffOn
    have hh : ContMDiffOn nativeModel (nativeModel.prod 𝓘(ℝ,E)) ∞
        (fun x=>e (velocity (g x))) Q :=
      he.comp (hv.comp D₀.smooth.contMDiffOn (fun x hx=>hx.2.1)) (fun x hx=>hx.2.2)
    exact contMDiff_snd.comp_contMDiffOn hh
  have hY : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) Q := by
    apply (e.contMDiffOn_section_iff hQ (fun x hx=>hx.1.2)).mpr
    apply hcoeff.congr
    intro x hx
    rw [show (⟨x,Y x⟩ : TangentBundle nativeModel _)=⟨x,e.symm x (coeff x)⟩ from rfl,
      e.apply_mk_symm hx.1.2]
  have hagree : ∀ s∈Icc a b,gamma s∈Q→
      Y (gamma s)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma s (1:ℝ) := by
    intro s hs hsq
    dsimp [Y,coeff]
    rw [hArc.height s (central_subset_enlarged hArc hs)]
    exact e.symm_apply_apply_mk hsq.1.2 _
  let rate : CappedCylinder (U:Set P)→ℝ :=
    fun x=>(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x) : ℝ)
  have hrate : ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ rate Q :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp_contMDiffOn
      ((D₀.smooth.contMDiff_tangentMap (by simp)).comp_contMDiffOn hY)
  have hratet : rate (gamma t)=1 := by
    dsimp [rate]
    rw [hagree t ht hQt]
    exact velocity_unit_rate D₀ hArc ht
  let N := Q∩rate ⁻¹' Ioi (0:ℝ)
  refine ⟨{
    N := N
    openN := hrate.continuousOn.isOpen_inter_preimage hQ isOpen_Ioi
    contains := ⟨hQt,by change 0<rate (gamma t);rw [hratet];norm_num⟩
    subset := fun x hx=>hx.1.1.1
    V := Y
    smooth := hY.mono inter_subset_left
    agrees := fun s hs hx=>hagree s hs hx.1
    positive := fun x hx=>hx.2 }⟩

#print axioms actualLocalVelocityExtensionTarget_holds
end Poincare4D.MonotoneConnectorLocal
