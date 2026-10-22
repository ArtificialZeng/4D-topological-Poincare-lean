import VariableRateArc

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateLocal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets VariableRateTargets VariableRateArc MonotoneConnectorLocal
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

variable {O : Set (CappedCylinder (U:Set P))} {a b delta : ℝ}
  {gamma : ℝ→CappedCylinder (U:Set P)}

/-- The old tangent-trivialization extension with ACTUAL inverse height
parameter sigma(g(x)); no unit-height or unit-speed hypothesis. -/
theorem exists_local_velocity (D₀ : OriginalMorseData U g f₀ f₁)
    (hO : IsOpen O) (hArc : PositiveArc g O a b delta gamma)
    (t : ℝ) (ht : t∈Icc a b) :
    Nonempty (LocalVelocityExtension (g:=g) O a b gamma t) := by
  let J := Ioo (a-delta) (b+delta)
  have htJ := central_in_open hArc ht
  obtain ⟨T,sigma,hT,hTt,hsigma,hsin,hsleft⟩ := local_parameter D₀ hArc htJ
  let E := Euclidean4×EuclideanSpace ℝ (Fin 1)
  let e := trivializationAt E (TangentSpace nativeModel) (gamma t)
  let velocity : ℝ→TangentBundle nativeModel (CappedCylinder (U:Set P)) :=
    fun s=>⟨gamma s,mfderiv 𝓘(ℝ,ℝ) nativeModel gamma s (1:ℝ)⟩
  have hv : ContMDiffOn 𝓘(ℝ,ℝ) nativeModel.tangent ∞ velocity J :=
    velocity_smoothOn isOpen_Ioo hArc.smooth
  let L := T∩sigma ⁻¹' (J∩gamma ⁻¹' e.baseSet)
  have hJG : IsOpen (J∩gamma ⁻¹' e.baseSet) :=
    hArc.smooth.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_baseSet
  have hL : IsOpen L := hsigma.continuousOn.isOpen_inter_preimage hT hJG
  let Q := (O∩e.baseSet)∩g ⁻¹' L
  have hQ : IsOpen Q := (hO.inter e.open_baseSet).inter (hL.preimage D₀.smooth.continuous)
  have hQt : gamma t∈Q := by
    refine ⟨⟨hArc.inside t htJ,mem_baseSet_trivializationAt E _ _⟩,hTt,?_⟩
    change sigma (g (gamma t))∈J ∧ gamma (sigma (g (gamma t)))∈e.baseSet
    rw [hsleft t htJ hTt]
    exact ⟨htJ,mem_baseSet_trivializationAt E _ _⟩
  let coeff : CappedCylinder (U:Set P)→E := fun x=>(e (velocity (sigma (g x)))).2
  let Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>e.symm x (coeff x)
  have hcoeff : ContMDiffOn nativeModel 𝓘(ℝ,E) ∞ coeff Q := by
    have he : ContMDiffOn nativeModel.tangent (nativeModel.prod 𝓘(ℝ,E)) ∞ e e.source := e.contMDiffOn
    have hsig : ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ (fun x=>sigma (g x)) Q :=
      hsigma.contMDiffOn.comp D₀.smooth.contMDiffOn (fun x hx=>hx.2.1)
    have hh : ContMDiffOn nativeModel (nativeModel.prod 𝓘(ℝ,E)) ∞
        (fun x=>e (velocity (sigma (g x)))) Q :=
      he.comp (hv.comp hsig (fun x hx=>hx.2.2.1)) (fun x hx=>hx.2.2.2)
    exact contMDiff_snd.comp_contMDiffOn hh
  have hY : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) Q := by
    apply (e.contMDiffOn_section_iff hQ (fun x hx=>hx.1.2)).mpr
    apply hcoeff.congr
    intro x hx
    rw [show (⟨x,Y x⟩ : TangentBundle nativeModel _)=⟨x,e.symm x (coeff x)⟩ from rfl,
      e.apply_mk_symm hx.1.2]
  have hagree : ∀s∈Icc a b,gamma s∈Q→
      Y (gamma s)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma s (1:ℝ) := by
    intro s hs hsq
    dsimp [Y,coeff]
    rw [hsleft s (central_in_open hArc hs) hsq.2.1]
    exact e.symm_apply_apply_mk hsq.1.2 _
  let rate : CappedCylinder (U:Set P)→ℝ := fun x=>mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Y x)
  have hrate : ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ rate Q :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp_contMDiffOn
      ((D₀.smooth.contMDiff_tangentMap (by simp)).comp_contMDiffOn hY)
  have hratet : 0<rate (gamma t) := by
    dsimp [rate]
    rw [hagree t ht hQt]
    exact hArc.positive t htJ
  let N := Q∩rate ⁻¹' Ioi (0:ℝ)
  exact ⟨{
    N := N
    openN := hrate.continuousOn.isOpen_inter_preimage hQ isOpen_Ioi
    contains := ⟨hQt,hratet⟩
    subset := fun x hx=>hx.1.1.1
    V := Y
    smooth := hY.mono inter_subset_left
    agrees := fun s hs hx=>hagree s hs hx.1
    positive := fun x hx=>hx.2 }⟩

#print axioms exists_local_velocity
end Poincare4D.VariableRateLocal
