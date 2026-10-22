import MonotoneConnectorLocal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorField
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets MonotoneConnectorArc MonotoneConnectorLocal InteriorCorridorField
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

/-- Constrained native partition preserves the FULL prescribed arc velocity.
All continuous linear functionals enforce equality, not just the height rate. -/
theorem exists_prescribed_negative_seed (D₀ : OriginalMorseData U g f₀ f₁)
    (hO : IsOpen O) (hInt : ∀ x∈O,nativeModel.IsInteriorPoint x)
    (hReg : ∀ x∈O,¬IsCriticalPointAt nativeModel g x)
    (hArc : MonotoneArc g O a b delta gamma) :
    ∃ Z : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x,
      ContMDiff nativeModel nativeModel.tangent ∞
        (fun x=>(⟨x,Z x⟩ : TangentBundle nativeModel _)) ∧
      (∀ x∈gamma '' Icc a b,(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (Z x) : ℝ)= -1) ∧
      (∀ t∈Icc a b,Z (gamma t)= -(mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ))) := by
  let W := CappedCylinder (U:Set P)
  let E := Euclidean4×EuclideanSpace ℝ (Fin 1)
  let K := gamma '' Icc a b
  let rate : (x : W)→TangentSpace nativeModel x→L[ℝ]ℝ :=
    fun x=>mfderiv nativeModel 𝓘(ℝ,ℝ) g x
  let vel : (x : W)→TangentSpace nativeModel x :=
    fun x=>mfderiv 𝓘(ℝ,ℝ) nativeModel gamma (g x) (1:ℝ)
  let Forms := (x : W) × (TangentSpace nativeModel x→L[ℝ]ℝ)
  let H : Forms→(x : W)→TangentSpace nativeModel x→L[ℝ]ℝ :=
    fun i x=>if hx : x=i.1 then hx.symm ▸ ((i.2 (vel i.1)) • rate i.1-i.2) else 0
  letI : SigmaCompactSpace W := sigmaCompactSpace_of_compact_sublevels D₀.sublevels
  have hlocal : ∀ x : K,∃ Q : Set W,x.val∈Q ∧ IsOpen Q ∧
      ∃ Z : (y : W)→TangentSpace nativeModel y,
        (∀ y∈Q,rate y (Z y)= -1) ∧
        ContMDiffOn nativeModel nativeModel.tangent ∞
          (fun y=>(⟨y,Z y⟩ : TangentBundle nativeModel _)) Q ∧
        ∀ l y,y∈Q→y∈K→H l y (Z y)=0 := by
    intro x
    obtain ⟨t,ht,hx⟩ := x.property
    obtain ⟨L⟩ := actualLocalVelocityExtensionTarget_holds D₀ O hO hInt hReg a b delta gamma hArc t ht
    let R : W→ℝ := fun y=>rate y (L.V y)
    have hR : ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ R L.N :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp_contMDiffOn
        ((D₀.smooth.contMDiff_tangentMap (by simp)).comp_contMDiffOn L.smooth)
    have hRi : ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞ (fun y=>-(R y)⁻¹) L.N :=
      (hR.inv₀ (fun y hy=>ne_of_gt (L.positive y hy))).neg
    let Z : (y : W)→TangentSpace nativeModel y := fun y=> (-(R y)⁻¹) • L.V y
    have hZr : ∀ y∈L.N,rate y (Z y)= -1 := by
      intro y hy
      change rate y ((-(R y)⁻¹) • L.V y)= -1
      rw [map_smul]
      change -(R y)⁻¹ * R y= -1
      rw [neg_mul,inv_mul_cancel₀ (show R y≠0 from ne_of_gt (L.positive y hy))]
    have hZ : ∀ s∈Icc a b,gamma s∈L.N→
        Z (gamma s)= -(mfderiv 𝓘(ℝ,ℝ) nativeModel gamma s (1:ℝ)) := by
      intro s hs hsn
      have hr : R (gamma s)=1 := by
        change (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma s) (L.V (gamma s)) : ℝ)=1
        rw [L.agrees s hs hsn]
        exact velocity_unit_rate D₀ hArc hs
      dsimp [Z]
      rw [hr,L.agrees s hs hsn]
      simp
    refine ⟨L.N,hx ▸ L.contains,L.openN,Z,hZr,?_,?_⟩
    · exact hRi.smul_section (I:=nativeModel) (F:=E)
        (V:=fun y : W=>TangentSpace nativeModel y) (s:=L.V) L.smooth
    · intro i y hy hyK
      obtain ⟨z,l⟩ := i
      dsimp [H]
      split_ifs with he
      · subst z
        obtain ⟨s,hs,rfl⟩ := hyK
        change l (vel (gamma s)) * rate (gamma s) (Z (gamma s))-l (Z (gamma s))=0
        rw [hZr _ hy,hZ s hs hy]
        dsimp [vel]
        rw [hArc.height s (central_subset_enlarged hArc hs),map_neg]
        ring
      · rfl
  obtain ⟨Z,hZ,hZc,hZr,hZbounds,hZH⟩ :=
    glue_compact_fields_with_constraints nativeModel rate Forms H (fun _=>K)
      K (compact_trace hArc) hlocal
  refine ⟨Z,hZ,hZr,?_⟩
  intro t ht
  apply (SeparatingDual.eq_iff_forall_dual_eq (R:=ℝ)).mpr
  intro l
  have hh := hZH ⟨gamma t,l⟩ (gamma t) ⟨t,ht,rfl⟩
  simp only [H,dif_pos rfl] at hh
  change l (vel (gamma t)) * rate (gamma t) (Z (gamma t))-l (Z (gamma t))=0 at hh
  rw [hZr (gamma t) ⟨t,ht,rfl⟩] at hh
  dsimp [vel] at hh
  rw [hArc.height t (central_subset_enlarged hArc ht)] at hh
  rw [map_neg]
  linarith

#print axioms exists_prescribed_negative_seed
end Poincare4D.MonotoneConnectorField
