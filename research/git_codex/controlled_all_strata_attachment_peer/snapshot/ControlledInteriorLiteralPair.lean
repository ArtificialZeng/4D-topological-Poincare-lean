import ControlledInteriorFace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledAllStrataAttachment
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut
open ActualBoundedEndPair EndLocalRounding ActualEndRoundingPatch ActualInteriorMorseCorrection

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

open ActualNativeInteriorPair ControlledDeepPairScale AllStrataPairBoundaryPreservation

variable [T2Space P]

/-- Actual interior Morse attachment on the unchanged native W, with the
entire original common-cut closed cell.  The chart is five-dimensional and
interior, but W itself is allowed its true boundary. -/
def controlledInteriorLiteralPairHomeomorph
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    (((nativeInteriorRegion A p ∩ {x | g x≤c-A.b/4}) ∪
       range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P))) ≃ₜ
    (nativeInteriorRegion A p ∩ {x | interiorInitialValue A p x≤c-A.b/4} :
      Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (nativeInteriorSource_range_eq A p).symm).trans
    ((controlledInteriorRangePair A p).trans
      (Homeomorph.setCongr (nativeInteriorTarget_range_eq A p)))

theorem controlledInteriorLiteralPair_apply
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (z : interiorSourceFace A p) :
    (controlledInteriorLiteralPairHomeomorph A p
      ⟨nativeInteriorSourceMap A p z,(Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z,rfl⟩⟩).1 =
        nativeInteriorTargetMap A p (controlledInteriorFaceHomeomorph A p z) := by
  exact congrArg Subtype.val (controlledInteriorRangePair_apply A p z)

/-- Pointwise outer-seam identity, in the original native space. -/
theorem controlledInteriorLiteralPair_outer_fixed
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : (((nativeInteriorRegion A p ∩ {x | g x≤c-A.b/4}) ∪
      range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P))))
    (hx : x.1∉interior (nativeInteriorRegion A p)) :
    (controlledInteriorLiteralPairHomeomorph A p x).1=x.1 := by
  obtain ⟨z,hz⟩ := (Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mpr x.2
  have he : x=⟨nativeInteriorSourceMap A p z,(Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z,rfl⟩⟩ :=
    Subtype.ext hz.symm
  have hR : (A.qI p).R₂≤morseNorm 5 z.1.1.1.1 := by
    by_contra hn
    apply hx
    rw [←hz]
    exact nativeInteriorPoint_mem_interiorRegion A p _ (not_le.mp hn)
  have hR0 : 0≤(A.qI p).R₂ :=
    (A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le
  have hb : (A.qI p).R₂^2≤morseNorm 5 z.1.1.1.1^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (add_nonneg hR0
      (show 0≤morseNorm 5 z.1.1.1.1 from norm_nonneg _))]
  rw [he,controlledInteriorLiteralPair_apply]
  exact congrArg (fun a : MorseModel 5×ℝ => (A.DI p).χ a.1)
    (controlledInteriorFace_outer_fixed A p z hb)

theorem controlledInteriorLiteralPair_deep_fixed
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : (((nativeInteriorRegion A p∩{x | g x≤c-A.b/4})∪range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P))))
    (hx : g x.1≤c-A.b) : (controlledInteriorLiteralPairHomeomorph A p x).1=x.1 := by
  obtain ⟨z,hz⟩ := (Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mpr x.2
  have he : x=⟨nativeInteriorSourceMap A p z,(Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z,rfl⟩⟩ :=
    Subtype.ext hz.symm
  subst x
  rw [controlledInteriorLiteralPair_apply]
  apply congrArg (fun a : MorseModel 5×ℝ => (A.DI p).χ a.1)
  apply controlledInteriorFace_deep_fixed A p z
  change g (nativeInteriorPoint A p (interiorSourceCoordinate A p z))≤c-A.b at hx
  rwa [nativeInterior_original_value A p (interiorSourceCoordinate A p z)] at hx

theorem controlledInteriorLiteralPair_symm_deep_fixed
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : (nativeInteriorRegion A p∩{x | interiorInitialValue A p x≤c-A.b/4} : Set (CappedCylinder (U:Set P))))
    (hy : g y.1≤c-A.b) : ((controlledInteriorLiteralPairHomeomorph A p).symm y).1=y.1 := by
  let x : (((nativeInteriorRegion A p∩{x | g x≤c-A.b/4})∪range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P))) :=
    ⟨y.1,Or.inl ⟨y.2.1,by dsimp; linarith [A.positive]⟩⟩
  have he : controlledInteriorLiteralPairHomeomorph A p x=y :=
    Subtype.ext (controlledInteriorLiteralPair_deep_fixed A p x hy)
  rw [←he,Homeomorph.symm_apply_apply]
  exact (controlledInteriorLiteralPair_deep_fixed A p x hy).symm

theorem controlledInteriorLiteralPair_ends_iff
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : (((nativeInteriorRegion A p∩{x | g x≤c-A.b/4})∪range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P)))) :
    ((controlledInteriorLiteralPairHomeomorph A p x).1∈range (bottom (U:Set P)) ↔ x.1∈range (bottom (U:Set P))) ∧
    ((controlledInteriorLiteralPairHomeomorph A p x).1∈range (top (U:Set P)) ↔ x.1∈range (top (U:Set P))) := by
  have hxr : x.1∈nativeInteriorRegion A p := by
    rcases x.2 with hx|hx
    · exact hx.1
    · exact whole_original_interior_cell_subset_nativeRegion A p hx
  have hi := interior_region_not_original_ends A p x.1 hxr
  have ho := interior_region_not_original_ends A p _ (controlledInteriorLiteralPairHomeomorph A p x).2.1
  exact ⟨iff_of_false ho.1 hi.1,iff_of_false ho.2 hi.2⟩

end Poincare4D.ControlledAllStrataAttachment
