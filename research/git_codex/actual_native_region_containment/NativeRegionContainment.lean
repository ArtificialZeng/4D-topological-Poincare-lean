import NativeGlobalRelative

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeRegionContainment
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualEndRoundingPatch EndLocalRounding
open ActualThreeStratumJointPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- Every original bottom correction-kernel point is represented in the
larger original physical R₂ region with STRICT energy inequality. -/
theorem bottomKernel_in_strict_nativeRegion
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P))
    (hx : x ∈ bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁) :
    ∃ z : endRegion 4 (A.qB p).R₂, nativeBottomPoint A p z = x ∧
      morseNorm 4 z.val.1 ^ 2 + 2*z.val.2 < (A.qB p).R₂^2 := by
  rcases hx with ⟨q,hq,rfl⟩
  let D := F.bottom.D p.val
  let e := F.bottom.e p.val
  let y := modelHandleMap (F.bottom.hk p.val) (handleHeight D) (handleRadius D) q.1
  have htime : 0 ≤ (e : ℝ)*(q.2 : ℝ)/2 := div_nonneg (mul_nonneg e.property.1 q.2.property.1) (by norm_num)
  have henergy : morseNorm 4 y^2 + 2*((e:ℝ)*(q.2:ℝ)/2) < (A.qB p).R₂^2 := by
    have hrad := (A.qB p).R₁_R₂
    have hnonneg := (A.qB p).R₀_nonneg.trans (A.qB p).R₀_R₁.le
    change morseNorm 4 y^2 + (e:ℝ)*(q.2:ℝ) ≤ (A.qB p).R₁^2 at hq
    nlinarith
  let z : endRegion 4 (A.qB p).R₂ := ⟨(y,(e:ℝ)*(q.2:ℝ)/2),htime,henergy.le⟩
  refine ⟨z,?_,henergy⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

theorem topKernel_in_strict_nativeRegion
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P))
    (hx : x ∈ topKernel U (F.top.D p.val) (F.top.e p.val) (A.qT p).R₁) :
    ∃ z : endRegion 4 (A.qT p).R₂, nativeTopPoint A p z = x ∧
      morseNorm 4 z.val.1 ^ 2 + 2*z.val.2 < (A.qT p).R₂^2 := by
  rcases hx with ⟨q,hq,rfl⟩
  let D := F.top.D p.val
  let e := F.top.e p.val
  let y := modelHandleMap (F.top.hk p.val) (handleHeight D) (handleRadius D) q.1
  have htime : 0 ≤ (e : ℝ)*(q.2 : ℝ)/2 := div_nonneg (mul_nonneg e.property.1 q.2.property.1) (by norm_num)
  have henergy : morseNorm 4 y^2 + 2*((e:ℝ)*(q.2:ℝ)/2) < (A.qT p).R₂^2 := by
    have hrad := (A.qT p).R₁_R₂
    have hnonneg := (A.qT p).R₀_nonneg.trans (A.qT p).R₀_R₁.le
    change morseNorm 4 y^2 + (e:ℝ)*(q.2:ℝ) ≤ (A.qT p).R₁^2 at hq
    nlinarith
  let z : endRegion 4 (A.qT p).R₂ := ⟨(y,(e:ℝ)*(q.2:ℝ)/2),htime,henergy.le⟩
  refine ⟨z,?_,henergy⟩
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    rfl

/-- The exact two original end-index families; interior indices remain
separate and are not silently included in this result. -/
abbrev EndIndex := BottomAt (f₀:=f₀) (u:=u) (v:=v) c ⊕ TopAt (f₁:=f₁) (u:=u) (v:=v) c

def nativeEndRegion (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    Set (CappedCylinder (U:Set P)) :=
  match i with
  | .inl p => range (nativeBottomPoint A p)
  | .inr p => range (nativeTopPoint A p)

theorem nativeEndRegion_subset_originalMap
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    nativeEndRegion A i ⊆ range (oldMap F c (.inr i)) := by
  rcases i with p | p
  · rintro x ⟨z,rfl⟩
    exact nativeBottom_mem_oldMap A p z
  · rintro x ⟨z,rfl⟩
    exact nativeTop_mem_oldMap A p z

theorem nativeEndRegions_pairwise_disjoint :
    Pairwise (fun i j : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c) =>
      Disjoint (nativeEndRegion A i) (nativeEndRegion A j)) := by
  intro i j hij
  exact (oldMaps_separated F c (show (Sum.inr i : Index F c) ≠ .inr j from
      fun h => hij (Sum.inr.inj h))).mono
    (nativeEndRegion_subset_originalMap A i) (nativeEndRegion_subset_originalMap A j)

theorem nativeEndRegion_isCompact
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    IsCompact (nativeEndRegion A i) := by
  rcases i with p | p
  · let : CompactSpace (endRegion 4 (A.qB p).R₂) := isCompact_iff_compactSpace.mp
      (endRegion_isCompact 4 _ ((A.qB p).R₀_nonneg.trans
        ((A.qB p).R₀_R₁.trans (A.qB p).R₁_R₂).le))
    exact isCompact_range (continuous_nativeBottomPoint A p)
  · let : CompactSpace (endRegion 4 (A.qT p).R₂) := isCompact_iff_compactSpace.mp
      (endRegion_isCompact 4 _ ((A.qT p).R₀_nonneg.trans
        ((A.qT p).R₀_R₁.trans (A.qT p).R₁_R₂).le))
    exact isCompact_range (continuous_nativeTopPoint A p)

theorem nativeEndRegion_isClosed [T2Space P]
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    IsClosed (nativeEndRegion A i) := (nativeEndRegion_isCompact A i).isClosed

/-- Genuine containment of the original compact correction kernels; this
is produced from original parameters, rather than a gluing assumption. -/
theorem end_kernel_subset_nativeEndRegion
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    kernel A (.inr i) ⊆ nativeEndRegion A i := by
  rcases i with p | p
  · intro x hx
    obtain ⟨z,hz,-⟩ := bottomKernel_in_strict_nativeRegion A p x hx
    exact ⟨z,hz⟩
  · intro x hx
    obtain ⟨z,hz,-⟩ := topKernel_in_strict_nativeRegion A p x hx
    exact ⟨z,hz⟩

theorem whole_original_bottom_cell_subset_nativeRegion
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    range (fun x : Cell (F.bottom.k p.val) (4-F.bottom.k p.val) =>
      bottomHalf U (closedHandle (F.bottom.D p.val)) (F.bottom.e p.val)
        (parameters (bottomCut A p) x)) ⊆ range (nativeBottomPoint A p) := by
  intro x hx
  obtain ⟨z,hz⟩ := whole_original_bottom_cell_in_native_source A p hx
  exact ⟨_,hz⟩

theorem whole_original_top_cell_subset_nativeRegion
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    range (fun x : Cell (F.top.k p.val) (4-F.top.k p.val) =>
      topHalf U (closedHandle (F.top.D p.val)) (F.top.e p.val)
        (parameters (topCut A p) x)) ⊆ range (nativeTopPoint A p) := by
  intro x hx
  obtain ⟨z,hz⟩ := whole_original_top_cell_in_native_source A p hx
  exact ⟨_,hz⟩

end Poincare4D.ActualNativeRegionContainment
#print axioms Poincare4D.ActualNativeRegionContainment.bottomKernel_in_strict_nativeRegion
#print axioms Poincare4D.ActualNativeRegionContainment.topKernel_in_strict_nativeRegion
