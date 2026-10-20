import EmptyPhysicalJointFamilies

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualReverseLocalJointFamily
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts NativeComparisonTransport
open CountableMorseSupplier NativeRelativeCriticalSwap ProperMorseHandleAttachment
open OriginalHighNativeStagePi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ}

/-- A REAL reverse local joint family on the unchanged W and original
closed window. There is no assumed or fabricated global MorseData(-g).
The complete physical critical types are actually empty; all finite native
negative charts, full handles and intrinsic complementary indices are output. -/
theorem exists_actual_reverse_indexed_joint_family (D₀:OriginalMorseData U g f₀ f₁)
    (a b:ℝ) (hab:a<b)
    (ha:∀x,g x=a→¬IsCriticalPointAt nativeModel g x)
    (hb:∀x,g x=b→¬IsCriticalPointAt nativeModel g x)
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    ∃F:JointFamily U (fun x=>-g x) (fun x=>-f₀ x) (fun x=>-f₁ x)
      (-b) (-a) D₀.neighborhood,
      -b< -a ∧ endRegion U F.bottom F.top=∅ ∧
      (∀p,F.interior.k p+morseIndex nativeModel g p.val=5) ∧
      (∀p,F.interior.k p=5-morseIndex nativeModel g p.val) ∧
      ∀q,g q∈Icc a b→IsCriticalPointAt nativeModel g q→
        ∃p:{x:CappedCylinder (U:Set P)| -g x∈Icc (-b) (-a) ∧
          IsCriticalPointAt nativeModel (fun y=>-g y) x},
          p.val=q ∧ (F.interior.D p).p=q := by
  classical
  let I:=nativeModel
  let X:=CappedCylinder (U:Set P)
  let :IsManifold fiveModel ∞ X:=by
    change IsManifold (I.transContinuousLinearEquiv fiveCoordinates) ∞ X
    infer_instance
  let d:X≃ₘ^∞⟮I,fiveModel⟯X:=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I X fiveCoordinates
  have hInt (p:X):I.IsInteriorPoint p↔fiveModel.IsInteriorPoint p:=
    (d.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)
  have hci (p:X) (hp:IsCriticalPointAt I g p):I.IsInteriorPoint p:=by
    by_contra hn
    exact D₀.noncritical p (D₀.boundary_in
      ((I.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn)) hp
  let A:Set X:={p| -g p∈Icc (-b) (-a) ∧
    IsCriticalPointAt I (fun y=>-g y) p}
  have hOrig (p:X) (hp:p∈A):g p∈Icc a b ∧ IsCriticalPointAt I g p:=
    ⟨NegDual.neg_mem_Icc_iff.mp hp.1,(NegDual.isCriticalPointAt_neg_iff I g p).mp hp.2⟩
  have hfin:A.Finite:=(D₀.finite {p|g p≤b} (D₀.sublevels b)).subset
    (fun p hp=>⟨(hOrig p hp).1.2,(hOrig p hp).2⟩)
  have hsm:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (fun x:X=>-g x):=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=I) fiveCoordinates).mpr D₀.smooth.neg
  have hnd5 (p:X) (hp:IsCriticalPointAt I g p):
      IsNondegenerateCriticalPointAt fiveModel g p:=
    (isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I fiveCoordinates D₀.smooth (hci p hp)).mpr (D₀.morse p hp)
  have hband (p:X) (hp:p∈A): -g p∈Ioo (-b) (-a):=by
    have hold:=hOrig p hp
    exact NegDual.neg_mem_Ioo_iff.mpr
      ⟨lt_of_le_of_ne hold.1.1 (fun he=>ha p he.symm hold.2),
        lt_of_le_of_ne hold.1.2 (fun he=>hb p he hold.2)⟩
  obtain ⟨k,hk,D,hindex,hD,hd⟩:=exists_indexed_finite_disjoint_handle_charts
    fiveModel hsm A hfin (fun p hp=>(hInt p).mp (hci p (hOrig p hp).2))
    (fun p hp=>(NegDual.isNondegenerateCriticalPointAt_neg_iff
      fiveModel g p).mpr (hnd5 p (hOrig p hp).2))
    ((fun p:X=>-g p) ⁻¹' Ioo (-b) (-a))
    (isOpen_Ioo.preimage D₀.smooth.neg.continuous) hband
  let B:BottomFamily U (fun x=>-g x) (fun x=>-f₀ x) (-b) (-a) D₀.neighborhood:=
    negativeBottomFamily hB
  let T:TopFamily U (fun x=>-g x) (fun x=>-f₁ x) (-b) (-a) D₀.neighborhood:=
    negativeTopFamily hT
  have hE:endRegion U B T=∅:=negative_endRegion_eq_empty hB hT
  let interior:InteriorFamily U (fun x=>-g x) (-b) (-a) (endRegion U B T):={
    finite:=hfin,k:=k,hk:=hk,D:=D,center:=fun p=>(hD p).1
    embedding:=fun p=>isClosedEmbedding_closedHandle (D p)
    band:=fun p q=>(hD p).2.2.2.1 (closedHandle_mem_target (D p) q)
    interior:=fun p x hx=>(hInt x).mpr ((hD p).2.2.2.2.1 x hx)
    lower:=fun p q=>closedHandle_lower_iff (D p) q
    separated:=fun p q hpq=>(hd hpq).mono
      (range_subset_iff.mpr (closedHandle_mem_target (D p)))
      (range_subset_iff.mpr (closedHandle_mem_target (D q)))
    avoids:=fun _=>by rw [hE];exact disjoint_empty _ }
  let F:JointFamily U (fun x=>-g x) (fun x=>-f₀ x) (fun x=>-f₁ x)
      (-b) (-a) D₀.neighborhood:={
    bottom:=B,top:=T,interior:=interior
    opposite:=by
      let :=negative_bottom_index_isEmpty hB
      exact fun p=>isEmptyElim p }
  have hsum (p:A):F.interior.k p+morseIndex nativeModel g p.val=5:=by
    have h:=NegDual.morseIndex_neg_add (hnd5 p.val (hOrig p.val p.property).2)
    rw [←hindex p,original_native_five_index_eq D₀ p.val (hOrig p.val p.property).2] at h
    exact h
  refine ⟨F,neg_lt_neg hab,hE,hsum,?_,?_⟩
  · intro p
    have h:=hsum p
    omega
  · intro q hq hc
    let p:A:=⟨q,NegDual.neg_mem_Icc_iff.mpr hq,
      (NegDual.isCriticalPointAt_neg_iff I g q).mpr hc⟩
    exact ⟨p,rfl,F.interior.center p⟩

end Poincare4D.ActualReverseLocalJointFamily
