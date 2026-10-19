import NativeInteriorValues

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

def interiorCellPhysical (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)) : interiorSourceFace A p := by
  refine ⟨cutCellPhysical (F.interior.hk p.val) c (interiorCut A p)
    (interiorCut_radius_pos A p) (A.qI p) ((selectedScales A).interior p)
    (interiorCut_epsilon A p) (x,0),?_⟩
  change (interiorCut A p).e*((parameters (interiorCut A p) (x,0)).2:ℝ)/2=0
  rw [(parameters_zero_time_iff _ _).mpr rfl]
  simp

/-- The zero-face restriction retains the ENTIRE original common-cut cell,
with its literal original `interiorParameters`, original chart and map. -/
theorem nativeInteriorSource_original_cell (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)) :
    nativeInteriorSourceMap A p (interiorCellPhysical A p x)=A.cut.cellMap (.inl p) x := by
  change (A.DI p).χ (modelHandleMap (F.interior.hk p.val) (interiorCut A p).E
    (interiorCut A p).R (parameters (interiorCut A p) (x,0)).1)=
      (F.interior.D p.val).χ (modelHandleMap (F.interior.hk p.val)
        (handleHeight (F.interior.D p.val)) (handleRadius (F.interior.D p.val))
        (interiorParameters (interiorCut A p) x))
  rw [(A.sameI p).1,A.cut.E_eq,A.cut.R_eq]
  rfl

theorem whole_original_interior_cell_subset_nativeRegion
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    range (A.cut.cellMap (.inl p)) ⊆ nativeInteriorRegion A p := by
  rintro x ⟨z,rfl⟩
  rw [←nativeInteriorSource_original_cell A p z]
  exact ⟨interiorSourceCoordinate A p (interiorCellPhysical A p z),rfl⟩

theorem nativeInteriorSource_range_eq (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    range (nativeInteriorSourceMap A p) =
      (nativeInteriorRegion A p ∩ {x | g x≤c-A.b/4}) ∪ range (A.cut.cellMap (.inl p)) := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    rcases z.1.1.2 with hz | ⟨q,hq⟩
    · apply Or.inl
      refine ⟨⟨interiorSourceCoordinate A p z,rfl⟩,?_⟩
      apply (nativeInterior_lower_iff A p (interiorSourceCoordinate A p z)).mp
      convert hz using 1
      exact Prod.ext rfl z.2.symm
    · have ht : (parameters (interiorCut A p) q).2=0 := by
        apply Subtype.ext
        have he := (interiorCut A p).e_pos
        have hs := congrArg Prod.snd hq
        rw [z.2] at hs
        change (interiorCut A p).e*((parameters (interiorCut A p) q).2:ℝ)/2=0 at hs
        change ((parameters (interiorCut A p) q).2:ℝ)=0
        nlinarith
      have hq0 : q=(q.1,0) := Prod.ext rfl ((parameters_zero_time_iff _ _).mp ht)
      apply Or.inr
      refine ⟨q.1,?_⟩
      rw [←nativeInteriorSource_original_cell A p q.1]
      change (A.DI p).χ (modelHandleMap (F.interior.hk p.val) (interiorCut A p).E
        (interiorCut A p).R (parameters (interiorCut A p) (q.1,0)).1)=
          (A.DI p).χ z.1.1.1.1
      rw [←hq0]
      exact congrArg (A.DI p).χ (congrArg Prod.fst hq)
  · rintro (⟨⟨y,rfl⟩,hy⟩|⟨z,rfl⟩)
    · have hl := (nativeInterior_lower_iff A p y).mpr hy
      let z : interiorSourceFace A p := ⟨⟨⟨(y.1,0),Or.inl hl⟩,
        ⟨by norm_num,by
          change morseNorm 5 y.1^2+2*0≤(A.qI p).R₂^2
          have hn : 0≤morseNorm 5 y.1 := norm_nonneg _
          have hR := (A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le
          nlinarith [mul_nonneg (sub_nonneg.mpr (show morseNorm 5 y.1≤(A.qI p).R₂ from y.2)) (add_nonneg hR hn)]⟩⟩,rfl⟩
      exact ⟨z,rfl⟩
    · exact ⟨interiorCellPhysical A p z,nativeInteriorSource_original_cell A p z⟩

theorem nativeInteriorTarget_range_eq (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    range (nativeInteriorTargetMap A p) =
      nativeInteriorRegion A p ∩ {x | interiorInitialValue A p x≤c-A.b/4} := by
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨interiorTargetCoordinate A p z,rfl⟩,?_⟩
    apply (nativeInterior_initial_iff A p (interiorTargetCoordinate A p z)).mp
    convert z.1.1.2 using 1
    exact Prod.ext rfl z.2.symm
  · rintro ⟨⟨y,rfl⟩,hy⟩
    have hl := (nativeInterior_initial_iff A p y).mpr hy
    let z : interiorTargetFace A p := ⟨⟨⟨(y.1,0),hl⟩,
      ⟨by norm_num,by
        change morseNorm 5 y.1^2+2*0≤(A.qI p).R₂^2
        have hn : 0≤morseNorm 5 y.1 := norm_nonneg _
        have hR := (A.qI p).R₀_nonneg.trans ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂).le
        nlinarith [mul_nonneg (sub_nonneg.mpr (show morseNorm 5 y.1≤(A.qI p).R₂ from y.2)) (add_nonneg hR hn)]⟩⟩,rfl⟩
    exact ⟨z,rfl⟩

end Poincare4D.ActualNativeInteriorPair
