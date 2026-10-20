import IndexedFiniteHandleCharts

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.OriginalHighNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts NativeComparisonTransport
open CountableMorseSupplier NativeRelativeCriticalSwap ProperMorseHandleAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Retain the index actually chosen in the true original joint-family
construction. Existing real end families are reused, and the interior is
GENUINELY rebuilt with intrinsic-index-aware separated charts. Whole original
end-region avoidance and every original family field are proved again.
Adapted construction: JointHandleSeparation.lean249-355. -/
theorem exists_indexed_original_joint_family (D₀ : OriginalMorseData U g f₀ f₁)
    (a b : ℝ)
    (ha : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) a)
    (hb : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) b) :
    ∃F:JointFamily U g f₀ f₁ a b D₀.neighborhood,
      ∀p,F.interior.k p=morseIndex nativeModel g p.val := by
  classical
  obtain ⟨F₀⟩:=exists_joint_family U g D₀.smooth D₀.morse D₀.sublevels D₀.finite
    f₀ D₀.bottom_smooth D₀.bottom_proper D₀.bottom_morse
    f₁ D₀.top_smooth D₀.top_proper D₀.top_morse
    D₀.neighborhood D₀.neighborhood_open D₀.boundary_in D₀.noncritical
    D₀.bottom_neighborhood D₀.top_neighborhood D₀.bottom_open D₀.top_open
    D₀.bottom_in D₀.top_in D₀.bottom_form D₀.top_form
    a b ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2
  let I:=nativeModel
  let X:=CappedCylinder (U:Set P)
  let : IsManifold fiveModel ∞ X:=by
    change IsManifold (I.transContinuousLinearEquiv fiveCoordinates) ∞ X
    infer_instance
  let d:X≃ₘ^∞⟮I,fiveModel⟯X:=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I X fiveCoordinates
  have hInt (p:X) : I.IsInteriorPoint p ↔ fiveModel.IsInteriorPoint p:=
    (d.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)
  have hci (p:X) (hp:IsCriticalPointAt I g p) : I.IsInteriorPoint p := by
    by_contra hn
    exact D₀.noncritical p (D₀.boundary_in
      ((I.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn)) hp
  have hg5:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g:=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) fiveCoordinates).mpr D₀.smooth
  let A:Set X:={p|g p∈Icc a b ∧ IsCriticalPointAt I g p}
  have hfin:A.Finite:=(D₀.finite {p|g p≤b} (D₀.sublevels b)).subset
    (fun p hp=>⟨hp.1.2,hp.2⟩)
  let E:=endRegion U F₀.bottom F₀.top
  have hEclosed:IsClosed E:=by
    let :=F₀.bottom.finite.fintype
    let :=F₀.top.finite.fintype
    exact (isClosed_iUnion_of_finite (fun p=>(F₀.bottom.embedding p).isClosed_range)).union
      (isClosed_iUnion_of_finite (fun p=>(F₀.top.embedding p).isClosed_range))
  have hEsub:E⊆D₀.neighborhood:=by
    rintro x (hx|hx)
    · obtain ⟨p,q,rfl⟩:=mem_iUnion.mp hx
      exact F₀.bottom.in_neighborhood p q
    · obtain ⟨p,q,rfl⟩:=mem_iUnion.mp hx
      exact F₀.top.in_neighborhood p q
  have hAE:∀p∈A,p∉E:=fun p hp he=>D₀.noncritical p (hEsub he) hp.2
  have hband:∀p∈A,g p∈Ioo a b:=fun p hp=>
    ⟨lt_of_le_of_ne hp.1.1 (fun he=>ha.1 p he.symm hp.2),
      lt_of_le_of_ne hp.1.2 (fun he=>hb.1 p he hp.2)⟩
  obtain ⟨k,hk,D,hindex,hD,hd⟩:=exists_indexed_finite_disjoint_handle_charts
    fiveModel hg5 A hfin (fun p hp=>(hInt p).mp (hci p hp.2))
    (fun p hp=>(isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I fiveCoordinates D₀.smooth (hci p hp.2)).mpr (D₀.morse p hp.2))
    (g ⁻¹' Ioo a b ∩ Eᶜ) ((isOpen_Ioo.preimage D₀.smooth.continuous).inter hEclosed.isOpen_compl)
    (fun p hp=>⟨hband p hp,hAE p hp⟩)
  let interior:InteriorFamily U g a b E:={
    finite:=hfin,k:=k,hk:=hk,D:=D,center:=fun p=>(hD p).1
    embedding:=fun p=>isClosedEmbedding_closedHandle (D p)
    band:=fun p q=>((hD p).2.2.2.1 (closedHandle_mem_target (D p) q)).1
    interior:=fun p x hx=>(hInt x).mpr ((hD p).2.2.2.2.1 x hx)
    lower:=fun p q=>closedHandle_lower_iff (D p) q
    separated:=fun p q hpq=>(hd hpq).mono
      (range_subset_iff.mpr (closedHandle_mem_target (D p)))
      (range_subset_iff.mpr (closedHandle_mem_target (D q)))
    avoids:=fun p=>disjoint_left.mpr (fun x hx he=>((hD p).2.2.2.1 hx).2 he) }
  let F:JointFamily U g f₀ f₁ a b D₀.neighborhood:=
    {F₀ with interior:=interior}
  refine ⟨F,?_⟩
  intro p
  exact (hindex p).trans (original_native_five_index_eq D₀ p.val p.property.2)

end Poincare4D.OriginalHighNativeStagePi1
