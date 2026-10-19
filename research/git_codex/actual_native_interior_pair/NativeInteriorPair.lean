import OriginalInteriorCell

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeInteriorPair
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

theorem nativeInteriorPoint_mem_interiorRegion
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (y : MorseModel 5)
    (hy : morseNorm 5 y<(A.qI p).R₂) :
    (A.DI p).χ y∈interior (nativeInteriorRegion A p) := by
  have hsub : ActualInteriorModelOnCore.interiorCore (A.DI p) (A.qI p)⊆
      nativeInteriorRegion A p := by
    rintro x ⟨z,hz,rfl⟩
    exact ⟨⟨z,(show morseNorm 5 z<(A.qI p).R₂ from hz).le⟩,rfl⟩
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((ActualInteriorModelOnCore.isOpen_interiorCore
      (D:=A.DI p) (q:=A.qI p)).mem_nhds ⟨y,hy,rfl⟩) hsub)

theorem nativeInteriorRegion_subset_originalMap
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    nativeInteriorRegion A p⊆range (oldMap F c (.inl p)) := by
  rintro x ⟨y,rfl⟩
  change (A.DI p).χ y.1∈range (closedHandle (F.interior.D p.val))
  rw [(A.sameI p).1]
  exact small_model_mem_closedHandle _ _ (y.2.trans (A.boundI p).1.le)

theorem nativeInteriorRegions_pairwise_disjoint :
    Pairwise (fun p q : InteriorAt (g:=g) (u:=u) (v:=v) c =>
      Disjoint (nativeInteriorRegion A p) (nativeInteriorRegion A q)) := by
  intro p q hpq
  exact (oldMaps_separated F c (show (Sum.inl p : Index F c)≠.inl q from
    fun h => hpq (Sum.inl.inj h))).mono
      (nativeInteriorRegion_subset_originalMap A p) (nativeInteriorRegion_subset_originalMap A q)

theorem interiorKernel_subset_interiorRegion
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    ActualThreeStratumJointPatch.kernel A (.inl p)⊆interior (nativeInteriorRegion A p) := by
  rintro x ⟨y,hy,rfl⟩
  exact nativeInteriorPoint_mem_interiorRegion A p y (hy.trans_lt (A.qI p).R₁_R₂)

variable [T2Space P]

/-- Actual interior Morse attachment on the unchanged native W, with the
entire original common-cut closed cell.  The chart is five-dimensional and
interior, but W itself is allowed its true boundary. -/
def nativeInteriorLiteralPairHomeomorph
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    (((nativeInteriorRegion A p ∩ {x | g x≤c-A.b/4}) ∪
       range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P))) ≃ₜ
    (nativeInteriorRegion A p ∩ {x | interiorInitialValue A p x≤c-A.b/4} :
      Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (nativeInteriorSource_range_eq A p).symm).trans
    ((nativeInteriorPairHomeomorph A p).trans
      (Homeomorph.setCongr (nativeInteriorTarget_range_eq A p)))

theorem nativeInteriorLiteralPair_apply
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (z : interiorSourceFace A p) :
    (nativeInteriorLiteralPairHomeomorph A p
      ⟨nativeInteriorSourceMap A p z,(Set.ext_iff.mp (nativeInteriorSource_range_eq A p) _).mp ⟨z,rfl⟩⟩).1 =
        nativeInteriorTargetMap A p (interiorPhysicalFaceHomeomorph A p z) := by
  exact congrArg Subtype.val (nativeInteriorPair_apply A p z)

/-- Pointwise outer-seam identity, in the original native space. -/
theorem nativeInteriorLiteralPair_outer_fixed
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : (((nativeInteriorRegion A p ∩ {x | g x≤c-A.b/4}) ∪
      range (A.cut.cellMap (.inl p))) : Set (CappedCylinder (U:Set P))))
    (hx : x.1∉interior (nativeInteriorRegion A p)) :
    (nativeInteriorLiteralPairHomeomorph A p x).1=x.1 := by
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
  rw [he,nativeInteriorLiteralPair_apply]
  exact congrArg (fun a : MorseModel 5×ℝ => (A.DI p).χ a.1)
    (interiorPhysicalFace_outer_fixed A p z hb)

end Poincare4D.ActualNativeInteriorPair
