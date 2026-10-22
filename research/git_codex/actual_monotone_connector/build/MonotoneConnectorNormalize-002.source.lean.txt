import MonotoneConnectorField

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorNormalize
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets MonotoneConnectorArc MonotoneConnectorLocal InteriorCorridorField MonotoneConnectorField
open ActualGlobalSpatialFamilyField NativeRelativeCriticalSwap.NativeLocalRateCutoff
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

/-- Actual compact supported positive unit field, preserving the prescribed
velocity on the entire central arc and vanishing near both physical ends. -/
theorem exists_prescribed_interior_field (D₀ : OriginalMorseData U g f₀ f₁)
    (hO : IsOpen O) (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (hArc : MonotoneArc g O a b delta gamma) :
    ∃ A : InteriorField g (gamma '' Icc a b) O,
      ∀ t∈Icc a b,A.V (gamma t)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ) := by
  obtain ⟨Z,hZ,hZr,hZvel⟩ := exists_prescribed_negative_seed D₀ hO hInt hReg hArc
  let K := gamma '' Icc a b
  let R : CappedCylinder (U:Set P)→ℝ :=
    fun x=>(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Z x) : ℝ)
  have hR : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ R :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp
      ((D₀.smooth.contMDiff_tangentMap (by simp)).comp hZ)
  let Q := O∩{x | R x≠0}
  have hQ : IsOpen Q := hO.inter (isOpen_ne.preimage hR.continuous)
  have hKQ : K⊆Q := by
    rintro x ⟨t,ht,rfl⟩
    exact ⟨hArc.inside t (central_subset_enlarged hArc ht),by
      change R (gamma t)≠0
      rw [show R (gamma t)= -1 from hZr _ ⟨t,ht,rfl⟩]
      norm_num⟩
  obtain ⟨B,hB,hKB,hBQ⟩ := exists_compact_buffer K Q (compact_trace hArc) hQ hKQ
  obtain ⟨phi,hphi,hphiBounds,hphiOne,hphiC,hphiQ⟩ :=
    exists_compact_cutoff nativeModel B Q hB hQ hBQ
  let Y : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x :=
    fun x=>(R x)⁻¹ • Z x
  have hY : ContMDiffOn nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,Y x⟩ : TangentBundle nativeModel _)) Q :=
    (hR.contMDiffOn.inv₀ (fun x hx=>hx.2)).smul_section (I:=nativeModel)
      (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) (s:=Z) hZ.contMDiffOn
  let V : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x := fun x=>phi x • Y x
  have hs : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x=>(⟨x,V x⟩ : TangentBundle nativeModel _)) :=
    hphi.contMDiffOn.smul_section_of_tsupport (I:=nativeModel)
      (F:=Euclidean4×EuclideanSpace ℝ (Fin 1))
      (V:=fun x : CappedCylinder (U:Set P)=>TangentSpace nativeModel x) hQ hphiQ hY
  have hsup : tsupport V⊆tsupport phi := by
    apply closure_minimal ?_ (isClosed_tsupport phi)
    intro x hx
    apply subset_tsupport phi
    intro hz
    exact hx (by change phi x • Y x=0;rw [hz,zero_smul])
  have hunit : ∀ x∈interior B,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x) : ℝ)=1 := by
    intro x hx
    change (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (phi x • ((R x)⁻¹ • Z x)) : ℝ)=1
    rw [map_smul,map_smul,hphiOne x (interior_subset hx)]
    change 1 * ((R x)⁻¹ * R x)=1
    rw [one_mul,inv_mul_cancel₀ (hBQ (interior_subset hx)).2]
  have hend : range (bottom (U:Set P))∪range (top (U:Set P))⊆(tsupport phi)ᶜ := by
    intro x hx ht
    have hi := hInt x (hphiQ ht).1
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi
    change x∈nativeModel.boundary (CappedCylinder (U:Set P))
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hx
  let A : InteriorField g K O := {
    V := V
    smooth := hs
    compact := hphiC.of_isClosed_subset (isClosed_tsupport V) hsup
    support := fun x hx=>(hphiQ (hsup hx)).1
    N := interior B
    openN := isOpen_interior
    contains := hKB
    subset := fun x hx=>(hBQ (interior_subset hx)).1
    unitNative := hunit
    unitFive := by
      intro x hx
      rw [toFiveField_rate g D₀.smooth]
      exact hunit x hx
    endOpen := (tsupport phi)ᶜ
    openEnd := (isClosed_tsupport phi).isOpen_compl
    containsEnds := hend
    zeroEnds := by
      intro x hx
      change phi x • Y x=0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_smul] }
  refine ⟨A,?_⟩
  intro t ht
  change phi (gamma t) • ((R (gamma t))⁻¹ • Z (gamma t))=_
  rw [hphiOne _ (interior_subset (hKB ⟨t,ht,rfl⟩)),
    show R (gamma t)= -1 from hZr _ ⟨t,ht,rfl⟩,hZvel t ht]
  simp

#print axioms exists_prescribed_interior_field
end Poincare4D.MonotoneConnectorNormalize
