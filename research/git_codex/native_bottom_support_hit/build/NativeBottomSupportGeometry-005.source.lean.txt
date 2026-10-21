import NativeBottomSupportHitTarget
import NativeCancelDynamicsTools
import NativeCancelTopTools
import NativeCancelSupport
import NativeGradientFlowLaws
import FlowCompactLyapunov

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
  (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
local notation "k" => GoodCancelConsts.parameters C K hg hε hchart hlt


/-- The exact old trajectory, now viewed as a topological flow. -/
def oldFlow : Flow ℝ (CappedCylinder (U:Set P)) where
  toFun := F.flow
  cont' := F.smooth.continuous
  map_add' := fun s t x => by simpa only [add_comm] using (F.add x t s).symm
  map_zero' := F.initial

/-- The original p critical point is inside the actual support carrier. -/
theorem p_mem_interior_carrier : p∈interior (k).carrier := by
  let O : Set (Fin 5→ℝ) := {y | morseNorm 5 y<(k).ρB ∧
    CancelModel.perpSq (k).e₁ y<(k).τ^2*CancelModel.axial (k).e₁ y^2+2*(k).middle.δ^2 ∧
    -(k).middle.δ<CancelModel.axial (k).e₁ y}
  have hO : IsOpen O := (isOpen_lt continuous_morseNorm continuous_const).inter
    ((isOpen_lt (CancelModel.continuous_perpSq _) ((continuous_const.mul
      ((CancelModel.continuous_axial _).pow 2)).add continuous_const)).inter
      (isOpen_lt continuous_const (CancelModel.continuous_axial _)))
  have hρ : 0<(k).ρB := by
    have H := NativeCancelSupportTargets.nativeCancelSupportTarget_proof D F hg hp hq
      C.data.hkp C.data.hkq hε hchart hlt
    rcases H with ⟨_,_,_,_,_,_,_,_,HP,_⟩
    exact HP.1.trans HP.2.2.1
  have hzero : (0:Fin 5→ℝ)∈O := by
    change morseNorm 5 (0:Fin 5→ℝ)<(k).ρB ∧ _
    rw [morseNorm_zero,CancelModel.perpSq,CancelModel.axial_zero,morseNorm_zero]
    refine ⟨hρ,?_,?_⟩ <;> nlinarith [(k).middle.hδ,sq_pos_of_pos (k).middle.hδ]
  let B := O∩(D.chart p hp).χ.source
  have hB : IsOpen B := hO.inter (D.chart p hp).χ.open_source
  have hI : IsOpen ((D.chart p hp).χ '' B) :=
    ((D.chart p hp).χ.isOpen_image_iff_of_subset_source inter_subset_right).2 hB
  have hsub : (D.chart p hp).χ '' B⊆(k).carrier := by
    rintro _ ⟨y,hy,rfl⟩
    exact Or.inl (Or.inl ⟨y,⟨hy.1.1.le,hy.1.2.1.le,hy.1.2.2.le⟩,rfl⟩)
  exact hI.subset_interior_iff.2 hsub ⟨0,⟨hzero,(D.chart p hp).hball
    (mem_ball_of_morseNorm_lt (by rw [morseNorm_zero]; exact (D.chart p hp).R'_pos))⟩,
    (D.chart p hp).hχ0⟩

/-- The original q critical point is inside the actual support carrier. -/
theorem q_mem_interior_carrier : q∈interior (k).carrier := by
  let O : Set (Fin 5→ℝ) := {y | CancelModel.uq (D.chart q hq).hk C.data.hkq y^2<(k).uB^2 ∧
    ‖posPart (D.chart q hq).hk y‖^2<(k).τ^2*CancelModel.uq (D.chart q hq).hk C.data.hkq y^2+2*(k).middle.δ^2 ∧
    -(k).middle.δ<(k).middle.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y}
  have hO : IsOpen O := (isOpen_lt ((CancelModel.continuous_uq _ _).pow 2) continuous_const).inter
    ((isOpen_lt (CancelModel.continuous_normSq_posPart _) ((continuous_const.mul
      ((CancelModel.continuous_uq _ _).pow 2)).add continuous_const)).inter
      (isOpen_lt continuous_const (continuous_const.mul (CancelModel.continuous_uq _ _))))
  have hu : 0<(k).uB := by
    have H := NativeCancelSupportTargets.nativeCancelSupportTarget_proof D F hg hp hq
      C.data.hkp C.data.hkq hε hchart hlt
    rcases H with ⟨_,_,_,_,_,_,_,_,_,HQ,_⟩
    exact HQ.1.trans HQ.2.2.1
  have hzero : (0:Fin 5→ℝ)∈O := by
    change CancelModel.uq _ _ (0:Fin 5→ℝ)^2<(k).uB^2 ∧ _
    rw [CancelModel.uq_zero,CancelModel.posPart_zero,norm_zero]
    refine ⟨?_,?_,?_⟩ <;> nlinarith [(k).middle.hδ,sq_pos_of_pos (k).middle.hδ,sq_pos_of_pos hu]
  let B := O∩(D.chart q hq).χ.source
  have hB : IsOpen B := hO.inter (D.chart q hq).χ.open_source
  have hI : IsOpen ((D.chart q hq).χ '' B) :=
    ((D.chart q hq).χ.isOpen_image_iff_of_subset_source inter_subset_right).2 hB
  have hsub : (D.chart q hq).χ '' B⊆(k).carrier := by
    rintro _ ⟨y,hy,rfl⟩
    exact Or.inl (Or.inr ⟨y,⟨hy.1.1.le,hy.1.2.1.le,hy.1.2.2.le⟩,rfl⟩)
  exact hI.subset_interior_iff.2 hsub ⟨0,⟨hzero,(D.chart q hq).hball
    (mem_ball_of_morseNorm_lt (by rw [morseNorm_zero]; exact (D.chart q hq).R'_pos))⟩,
    (D.chart q hq).hχ0⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeBottomSupportHit
