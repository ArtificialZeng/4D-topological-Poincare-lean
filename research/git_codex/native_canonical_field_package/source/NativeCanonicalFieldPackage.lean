import NativeCancelOutsideTarget
import NativeCompactGradientSlab

/-! Actual canonical cancellation-field infrastructure from the original
quantitative good pair. No compact-slab certificate is supplied: the original
gradient-like field's compact support and its strict negative derivative on
the strip imply compactness of each closed inner height slab. This theorem
does not assert that the new field has no zeros. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CanonicalFieldPackage
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Every datum and successful field property here is an OUTPUT from the
same actual D/F and the original quantitative good-pair assumptions.
Compact support, relative endpoint agreement and interior modification are
proved; nonzero and cancellation are deliberately not claimed. -/
theorem exists_native_canonical_field
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) :
    ∃ C : CanonicalFullCancelConsts D F hp hq ε,
      let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
      ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
        (fun x => (⟨x,k.field x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
      IsCompact k.carrier ∧ IsCompact (tsupport k.field) ∧
      tsupport (fun x => k.field x-D.V x)⊆k.carrier ∧
      (∀ x∈k.carrier, nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), k.field x=D.V x) ∧
      (∀ x∉k.carrier, k.field x=D.V x) := by
  obtain ⟨C⟩ := exists_canonical_full_cancel_consts D F hp hq hg hε hgood hchart hlt
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hac : a≤k.middle.c₁-k.middle.η/2 := by
    change a≤g p+C.cone.data.γ-bufferEta D hp hq ε/2
    rw [C.cone.gamma_eq]
    have H : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
    linarith
  have hdb : k.middle.c₂+k.middle.η/2≤b := by
    change g q-C.cone.data.ν+bufferEta D hp hq ε/2≤b
    rw [C.cone.nu_eq]
    have H : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
    linarith
  have hslab : IsCompact (g ⁻¹' Icc
      (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2)) :=
    NativeCompactGradientSlab.isCompact_heightSlab D hg hac hdb
  refine ⟨C,k.contMDiff_field,k.isCompact_carrier hslab,k.isCompact_tsupport_field hslab,
    k.tsupport_modification_subset,?_,?_,?_⟩
  · intro x hx
    exact k.carrier_interior hx
  · intro x hx
    exact k.field_eq_old_on_ends hx
  · intro x hx
    exact k.field_eq_old_of_notMem hx

end Poincare4D.NativeRelativeCriticalSwap.CanonicalFieldPackage
