import ControlledNativeEndPair

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledDeepPairScale
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualJointGlobalRegularFamily CappedEndRounding
open EndLocalRounding EndRoundingSameCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η) [T2Space P]

/-- The controlled map has exactly the same whole original cut half-cell,
original physical region and actual normalized target as the old map.
Only its internally produced auxiliary collar depth has changed. -/
def controlledBottomGlobalPairHomeomorph
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    bottomGlobalSource A p ≃ₜ
    (range (nativeBottomPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (nativeBottomSourceMap_range_global A p).symm).trans
    ((nativeBottomPairHomeomorph A p).trans
      (Homeomorph.setCongr ((nativeBottomTarget_range_eq A p).trans (nativeBottomTarget_global A p))))

def controlledTopGlobalPairHomeomorph
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    topGlobalSource A p ≃ₜ
    (range (nativeTopPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P))) :=
  (Homeomorph.setCongr (nativeTopSourceMap_range_global A p).symm).trans
    ((nativeTopPairHomeomorph A p).trans
      (Homeomorph.setCongr ((nativeTopTarget_range_eq A p).trans (nativeTopTarget_global A p))))

theorem controlledBottomGlobalPair_apply
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) // z.1∈endRegion 4 (A.qB p).R₂}) :
    (controlledBottomGlobalPairHomeomorph A p (bottomGlobalSourcePoint A p x)).1 =
      nativeBottomTargetMap A p (bottomPhysicalHomeomorph A p x) :=
  congrArg (fun z : range (nativeBottomTargetMap A p) => z.1) (nativeBottomPair_apply A p x)

theorem controlledTopGlobalPair_apply
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) // z.1∈endRegion 4 (A.qT p).R₂}) :
    (controlledTopGlobalPairHomeomorph A p (topGlobalSourcePoint A p x)).1 =
      nativeTopTargetMap A p (topPhysicalHomeomorph A p x) :=
  congrArg (fun z : range (nativeTopTargetMap A p) => z.1) (nativeTopPair_apply A p x)

theorem controlledBottomGlobalPair_end_iff
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) (x : bottomGlobalSource A p) :
    (((controlledBottomGlobalPairHomeomorph A p x).1).val.2:ℝ)=0 ↔ (x.1.val.2:ℝ)=0 :=
  nativeBottomPair_end_iff A p ⟨x.1,(nativeBottomSourceMap_range_global A p).symm ▸ x.2⟩

theorem controlledTopGlobalPair_end_iff
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) (x : topGlobalSource A p) :
    (((controlledTopGlobalPairHomeomorph A p x).1).val.2:ℝ)=1 ↔ (x.1.val.2:ℝ)=1 :=
  nativeTopPair_end_iff A p ⟨x.1,(nativeTopSourceMap_range_global A p).symm ▸ x.2⟩

omit [T2Space P] in
private theorem bottom_range_height_lt_one
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (w : CappedCylinder (U:Set P)) (hw : w∈range (nativeBottomPoint A p)) :
    (w.val.2:ℝ)<1 := by
  rcases hw with ⟨z,rfl⟩
  change z.1.2<1
  linarith [(bottomRegion_bounds A p z).2,(F.bottom.e p.val).property.2]

omit [T2Space P] in
private theorem top_range_height_pos
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (w : CappedCylinder (U:Set P)) (hw : w∈range (nativeTopPoint A p)) :
    0<(w.val.2:ℝ) := by
  rcases hw with ⟨z,rfl⟩
  change 0<1-z.1.2
  linarith [(topRegion_bounds A p z).2,(F.top.e p.val).property.2]

omit [T2Space P] in
private theorem bottom_source_in_point_range
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) (x : bottomGlobalSource A p) :
    x.1∈range (nativeBottomPoint A p) := by
  have hxr : x.1∈range (nativeBottomSourceMap A p) := by
    rw [nativeBottomSourceMap_range_global A p]; exact x.2
  rcases hxr with ⟨z,hz⟩
  exact ⟨⟨z.1.1,z.2⟩,hz⟩

omit [T2Space P] in
private theorem top_source_in_point_range
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) (x : topGlobalSource A p) :
    x.1∈range (nativeTopPoint A p) := by
  have hxr : x.1∈range (nativeTopSourceMap A p) := by
    rw [nativeTopSourceMap_range_global A p]; exact x.2
  rcases hxr with ⟨z,hz⟩
  exact ⟨⟨z.1.1,z.2⟩,hz⟩

/-- The bottom comparison also preserves the opposite original end: its
entire original chart lies strictly below physical height one. -/
theorem controlledBottomGlobalPair_top_iff
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) (x : bottomGlobalSource A p) :
    (((controlledBottomGlobalPairHomeomorph A p x).1).val.2:ℝ)=1 ↔ (x.1.val.2:ℝ)=1 := by
  have ho := bottom_range_height_lt_one A p _ (controlledBottomGlobalPairHomeomorph A p x).2.1
  have hi := bottom_range_height_lt_one A p _ (bottom_source_in_point_range A p x)
  constructor <;> intro h <;> linarith

theorem controlledTopGlobalPair_bottom_iff
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) (x : topGlobalSource A p) :
    (((controlledTopGlobalPairHomeomorph A p x).1).val.2:ℝ)=0 ↔ (x.1.val.2:ℝ)=0 := by
  have ho := top_range_height_pos A p _ (controlledTopGlobalPairHomeomorph A p x).2.1
  have hi := top_range_height_pos A p _ (top_source_in_point_range A p x)
  constructor <;> intro h <;> linarith

theorem controlledBottomGlobalPair_symm_bottom_iff
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (y : (range (nativeBottomPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P)))) :
    ((((controlledBottomGlobalPairHomeomorph A p).symm y).1).val.2:ℝ)=0 ↔ (y.1.val.2:ℝ)=0 := by
  have h := controlledBottomGlobalPair_end_iff A p ((controlledBottomGlobalPairHomeomorph A p).symm y)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

theorem controlledBottomGlobalPair_symm_top_iff
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (y : (range (nativeBottomPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P)))) :
    ((((controlledBottomGlobalPairHomeomorph A p).symm y).1).val.2:ℝ)=1 ↔ (y.1.val.2:ℝ)=1 := by
  have h := controlledBottomGlobalPair_top_iff A p ((controlledBottomGlobalPairHomeomorph A p).symm y)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

theorem controlledTopGlobalPair_symm_bottom_iff
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (y : (range (nativeTopPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P)))) :
    ((((controlledTopGlobalPairHomeomorph A p).symm y).1).val.2:ℝ)=0 ↔ (y.1.val.2:ℝ)=0 := by
  have h := controlledTopGlobalPair_bottom_iff A p ((controlledTopGlobalPairHomeomorph A p).symm y)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

theorem controlledTopGlobalPair_symm_top_iff
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (y : (range (nativeTopPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P)))) :
    ((((controlledTopGlobalPairHomeomorph A p).symm y).1).val.2:ℝ)=1 ↔ (y.1.val.2:ℝ)=1 := by
  have h := controlledTopGlobalPair_end_iff A p ((controlledTopGlobalPairHomeomorph A p).symm y)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- Genuine relative fixed point conclusion in the original function g,
with the same b as the actual rounding, independent of the old collar depth. -/
theorem controlledBottomGlobalPair_deep_fixed
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) (x : bottomGlobalSource A p)
    (hx : g x.1≤c-A.b) :
    (controlledBottomGlobalPairHomeomorph A p x).1=x.1 := by
  have hxr : x.1∈range (nativeBottomSourceMap A p) := by
    rw [nativeBottomSourceMap_range_global A p]; exact x.2
  obtain ⟨z,hz⟩ := hxr
  have he : x=bottomGlobalSourcePoint A p z := Subtype.ext hz.symm
  subst x
  rw [controlledBottomGlobalPair_apply]
  change nativeBottomPoint A p ⟨(bottomModelHomeomorph A p z.1).1,_⟩ =
    nativeBottomPoint A p ⟨z.1.1,z.2⟩
  congr 1
  apply Subtype.ext
  apply bottomModel_deep_fixed A p z.1 z.2.1
  change g (nativeBottomPoint A p ⟨z.1.1,z.2⟩)≤c-A.b at hx
  rwa [bottom_native_original_value A p ⟨z.1.1,z.2⟩] at hx

theorem controlledTopGlobalPair_deep_fixed
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) (x : topGlobalSource A p)
    (hx : g x.1≤c-A.b) :
    (controlledTopGlobalPairHomeomorph A p x).1=x.1 := by
  have hxr : x.1∈range (nativeTopSourceMap A p) := by
    rw [nativeTopSourceMap_range_global A p]; exact x.2
  obtain ⟨z,hz⟩ := hxr
  have he : x=topGlobalSourcePoint A p z := Subtype.ext hz.symm
  subst x
  rw [controlledTopGlobalPair_apply]
  change nativeTopPoint A p ⟨(topModelHomeomorph A p z.1).1,_⟩ =
    nativeTopPoint A p ⟨z.1.1,z.2⟩
  congr 1
  apply Subtype.ext
  apply topModel_deep_fixed A p z.1 z.2.1
  change g (nativeTopPoint A p ⟨z.1.1,z.2⟩)≤c-A.b at hx
  rwa [top_native_original_value A p ⟨z.1.1,z.2⟩] at hx

/-- The inverse also fixes the literal original deep sublevel, rather than
merely the image of a separately chosen subset. -/
theorem controlledBottomGlobalPair_symm_deep_fixed
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (y : (range (nativeBottomPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P))))
    (hy : g y.1≤c-A.b) : ((controlledBottomGlobalPairHomeomorph A p).symm y).1 = y.1 := by
  let x : bottomGlobalSource A p := ⟨y.1,Or.inl ⟨y.2.1,by dsimp; linarith [A.positive]⟩⟩
  have h : controlledBottomGlobalPairHomeomorph A p x=y :=
    Subtype.ext (controlledBottomGlobalPair_deep_fixed A p x hy)
  rw [←h,Homeomorph.symm_apply_apply]
  exact (controlledBottomGlobalPair_deep_fixed A p x hy).symm

theorem controlledTopGlobalPair_symm_deep_fixed
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (y : (range (nativeTopPoint A p)∩{w | normalizedFamily A (w,0)≤0} : Set (CappedCylinder (U:Set P))))
    (hy : g y.1≤c-A.b) : ((controlledTopGlobalPairHomeomorph A p).symm y).1 = y.1 := by
  let x : topGlobalSource A p := ⟨y.1,Or.inl ⟨y.2.1,by dsimp; linarith [A.positive]⟩⟩
  have h : controlledTopGlobalPairHomeomorph A p x=y :=
    Subtype.ext (controlledTopGlobalPair_deep_fixed A p x hy)
  rw [←h,Homeomorph.symm_apply_apply]
  exact (controlledTopGlobalPair_deep_fixed A p x hy).symm

theorem controlledBottomGlobalPair_outer_fixed
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) // z.1∈endRegion 4 (A.qB p).R₂})
    (hz : (A.qB p).R₂^2≤morseNorm 4 x.1.1.1^2+2*x.1.1.2) :
    (controlledBottomGlobalPairHomeomorph A p (bottomGlobalSourcePoint A p x)).1 =
      nativeBottomSourceMap A p x := by
  rw [controlledBottomGlobalPair_apply]
  change nativeBottomPoint A p ⟨(bottomModelHomeomorph A p x.1).1,_⟩ =
    nativeBottomPoint A p ⟨x.1.1,x.2⟩
  congr 1
  exact Subtype.ext (bottomModel_outer_fixed A p x.1 hz)

theorem controlledTopGlobalPair_outer_fixed
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (x : {z : cutSource (F.top.hk p.val) c (topCut A p) // z.1∈endRegion 4 (A.qT p).R₂})
    (hz : (A.qT p).R₂^2≤morseNorm 4 x.1.1.1^2+2*x.1.1.2) :
    (controlledTopGlobalPairHomeomorph A p (topGlobalSourcePoint A p x)).1 =
      nativeTopSourceMap A p x := by
  rw [controlledTopGlobalPair_apply]
  change nativeTopPoint A p ⟨(topModelHomeomorph A p x.1).1,_⟩ =
    nativeTopPoint A p ⟨x.1.1,x.2⟩
  congr 1
  exact Subtype.ext (topModel_outer_fixed A p x.1 hz)

end Poincare4D.ControlledDeepPairScale
