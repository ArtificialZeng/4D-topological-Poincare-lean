import ActualJointEndPairs

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut ActualEndRoundingPatch
open EndLocalRounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

private theorem original_region_bounds {k : ℕ} {hk : k≤4} {a : ℝ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euclidean4 X] {f : X→ℝ}
    (D : MorseChart 4 k hk a fourModel f) (R : ℝ) (e : unitInterval)
    (hR0 : 0≤R) (hR : R<handleRadius D) (he : R^2<(e:ℝ)) (z : endRegion 4 R) :
    morseNorm 4 z.1.1<handleRadius D ∧ z.1.2<(e:ℝ)/2 := by
  have hh := handleRadius_positive D
  have hn : 0≤morseNorm 4 z.1.1 := norm_nonneg _
  have ht := z.2.1
  have hs := z.2.2
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (morseNorm 4 z.1.1)]

theorem bottomRegion_bounds (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂) :
    morseNorm 4 z.1.1<handleRadius (F.bottom.D p.val) ∧ z.1.2<(F.bottom.e p.val:ℝ)/2 :=
  original_region_bounds (F.bottom.D p.val) (A.qB p).R₂ (F.bottom.e p.val)
    ((A.qB p).R₀_nonneg.trans ((A.qB p).R₀_R₁.trans (A.qB p).R₁_R₂).le)
    (A.boundB p).1 (A.boundB p).2.1 z

theorem topRegion_bounds (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qT p).R₂) :
    morseNorm 4 z.1.1<handleRadius (F.top.D p.val) ∧ z.1.2<(F.top.e p.val:ℝ)/2 :=
  original_region_bounds (F.top.D p.val) (A.qT p).R₂ (F.top.e p.val)
    ((A.qT p).R₀_nonneg.trans ((A.qT p).R₀_R₁.trans (A.qT p).R₁_R₂).le)
    (A.boundT p).1 (A.boundT p).2.1 z

private theorem small_mem_original_source {k : ℕ} {hk : k≤4} {a : ℝ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace Euclidean4 X] {f : X→ℝ}
    (D : MorseChart 4 k hk a fourModel f) {y : MorseModel 4}
    (hy : morseNorm 4 y<handleRadius D) : y∈D.χ.source := by
  apply D.closedBall_subset_source
  have hp := lt_min D.radius_pos D.smoothRadius_pos
  have hmin := min_le_left D.R D.smoothRadius
  have hr : handleRadius D≤D.R := by dsimp [handleRadius]; linarith
  exact hy.le.trans hr

theorem bottomRegion_source (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂) : z.1.1∈(F.bottom.D p.val).χ.source :=
  small_mem_original_source (F.bottom.D p.val) (bottomRegion_bounds A p z).1
theorem topRegion_source (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qT p).R₂) : z.1.1∈(F.top.D p.val).χ.source :=
  small_mem_original_source (F.top.D p.val) (topRegion_bounds A p z).1

def nativeBottomPoint (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂) : CappedCylinder (U:Set P) :=
  ⟨((F.bottom.D p.val).χ z.1.1,⟨z.1.2, z.2.1, by
    have ht := (bottomRegion_bounds A p z).2
    have he := (F.bottom.e p.val).property.2
    linarith⟩),Or.inl (by
      change z.1.2<1
      have ht := (bottomRegion_bounds A p z).2
      have he := (F.bottom.e p.val).property.2
      linarith)⟩

def nativeTopPoint (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qT p).R₂) : CappedCylinder (U:Set P) :=
  ⟨(((F.top.D p.val).χ z.1.1).val,⟨1-z.1.2,by
    constructor
    · have ht := (topRegion_bounds A p z).2
      have he := (F.top.e p.val).property.2
      linarith
    · linarith [z.2.1]⟩),Or.inr ((F.top.D p.val).χ z.1.1).property⟩

theorem continuous_nativeBottomPoint (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    Continuous (nativeBottomPoint A p) := by
  have hx : Continuous (fun z : endRegion 4 (A.qB p).R₂ => (F.bottom.D p.val).χ z.1.1) :=
    (F.bottom.D p.val).χ.continuousOn.comp_continuous
      (continuous_fst.comp continuous_subtype_val) (bottomRegion_source A p)
  exact (hx.prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

theorem continuous_nativeTopPoint (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    Continuous (nativeTopPoint A p) := by
  have hx : Continuous (fun z : endRegion 4 (A.qT p).R₂ => (F.top.D p.val).χ z.1.1) :=
    (F.top.D p.val).χ.continuousOn.comp_continuous
      (continuous_fst.comp continuous_subtype_val) (topRegion_source A p)
  exact ((continuous_subtype_val.comp hx).prodMk
    ((continuous_const.sub (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _

theorem nativeBottomPoint_injective (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    Injective (nativeBottomPoint A p) := by
  intro z w h
  apply Subtype.ext
  apply Prod.ext
  · exact (F.bottom.D p.val).χ.injOn (bottomRegion_source A p z) (bottomRegion_source A p w)
      (congrArg (fun v : CappedCylinder (U:Set P) => v.val.1) h)
  · exact congrArg (fun v : CappedCylinder (U:Set P) => (v.val.2:ℝ)) h

theorem nativeTopPoint_injective (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    Injective (nativeTopPoint A p) := by
  intro z w h
  apply Subtype.ext
  apply Prod.ext
  · exact (F.top.D p.val).χ.injOn (topRegion_source A p z) (topRegion_source A p w)
      (Subtype.ext (congrArg (fun v : CappedCylinder (U:Set P) => v.val.1) h))
  · have ht := congrArg (fun v : CappedCylinder (U:Set P) => (v.val.2:ℝ)) h
    change 1-z.1.2=1-w.1.2 at ht
    linarith

variable [T2Space P]

theorem isEmbedding_nativeBottomPoint (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    IsEmbedding (nativeBottomPoint A p) := by
  let : CompactSpace (endRegion 4 (A.qB p).R₂) := isCompact_iff_compactSpace.mp
    (endRegion_isCompact 4 _ ((A.qB p).R₀_nonneg.trans ((A.qB p).R₀_R₁.trans (A.qB p).R₁_R₂).le))
  exact ((continuous_nativeBottomPoint A p).isClosedEmbedding (nativeBottomPoint_injective A p)).isEmbedding

theorem isEmbedding_nativeTopPoint (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    IsEmbedding (nativeTopPoint A p) := by
  let : CompactSpace (endRegion 4 (A.qT p).R₂) := isCompact_iff_compactSpace.mp
    (endRegion_isCompact 4 _ ((A.qT p).R₀_nonneg.trans ((A.qT p).R₀_R₁.trans (A.qT p).R₁_R₂).le))
  exact ((continuous_nativeTopPoint A p).isClosedEmbedding (nativeTopPoint_injective A p)).isEmbedding

end Poincare4D.ActualBoundedEndPair
