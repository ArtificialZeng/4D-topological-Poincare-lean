import LiteralNativeEndPair
import NormalizedRegularFamily

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeJointEndPair
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualEndRoundingPatch ActualCappedLocalCorrection
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily CappedEndRounding

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- The original cut, rather than a replacement radius, uses the same common
quarter-scale as the global moving-level normalization. -/
theorem bottomCut_quarter (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    (bottomCut A p).δ = A.b/4 :=
  (A.cut.δ_eq _).trans A.cut_eq

theorem topCut_quarter (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    (topCut A p).δ = A.b/4 :=
  (A.cut.δ_eq _).trans A.cut_eq

theorem nativeBottom_mem_boxCore (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) :
    nativeBottomPoint A p z ∈ bottomBoxCore U (F.bottom.D p.val) (F.bottom.e p.val) :=
  ⟨⟨z.1.1,(bottomRegion_bounds A p z).1,rfl⟩,(bottomRegion_bounds A p z).2⟩

theorem nativeTop_mem_boxCore (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qT p).R₂) :
    nativeTopPoint A p z ∈ topBoxCore U (F.top.D p.val) (F.top.e p.val) := by
  refine ⟨⟨(F.top.D p.val).χ z.1.1,⟨z.1.1,(topRegion_bounds A p z).1,rfl⟩,rfl⟩,?_⟩
  change 1-(1-z.1.2)<_
  linarith [(topRegion_bounds A p z).2]

theorem nativeBottom_mem_oldMap (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) :
    nativeBottomPoint A p z ∈ range (oldMap F c (.inr (.inl p))) :=
  bottomBoxCore_subset_original_box U (F.bottom.D p.val) (F.bottom.e p.val)
    (F.bottom.positive p.val) (nativeBottom_mem_boxCore A p z)

theorem nativeTop_mem_oldMap (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qT p).R₂) :
    nativeTopPoint A p z ∈ range (oldMap F c (.inr (.inr p))) :=
  topBoxCore_subset_original_box U (F.top.D p.val) (F.top.e p.val)
    (F.top.positive p.val) (nativeTop_mem_boxCore A p z)

theorem nativeBottom_not_mem_other_kernel
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) (j : Index F c)
    (hj : j ≠ .inr (.inl p)) : nativeBottomPoint A p z ∉ kernel A j := by
  intro hz
  exact (Set.disjoint_left.mp (oldMaps_separated F c hj.symm))
    (nativeBottom_mem_oldMap A p z) (kernel_subset_oldMap A j hz)

theorem nativeTop_not_mem_other_kernel
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qT p).R₂) (j : Index F c)
    (hj : j ≠ .inr (.inr p)) : nativeTopPoint A p z ∉ kernel A j := by
  intro hz
  exact (Set.disjoint_left.mp (oldMaps_separated F c hj.symm))
    (nativeTop_mem_oldMap A p z) (kernel_subset_oldMap A j hz)

theorem nativeBottom_other_correction_zero
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) (j : Index F c)
    (hj : j ≠ .inr (.inl p)) (s : ℝ) :
    correction A j (nativeBottomPoint A p z,s) = 0 :=
  correction_off_kernel A j _ (nativeBottom_not_mem_other_kernel A p z j hj) s

theorem nativeTop_other_correction_zero
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qT p).R₂) (j : Index F c)
    (hj : j ≠ .inr (.inr p)) (s : ℝ) :
    correction A j (nativeTopPoint A p z,s) = 0 :=
  correction_off_kernel A j _ (nativeTop_not_mem_other_kernel A p z j hj) s

variable [T2Space P]

/-- All other ORIGINAL interior, bottom and top corrections vanish on the
whole original native physical region. Original whole-handle separation
supplies this statement; no support-disjointness premise is added. -/
theorem jointFunction_nativeBottom_selected
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) (s : ℝ) :
    jointFunction A (nativeBottomPoint A p z,s) = g (nativeBottomPoint A p z) +
      correction A (.inr (.inl p)) (nativeBottomPoint A p z,s) :=
  (jointFunction_eventually_selected_on_oldMap A (.inr (.inl p))
    (nativeBottomPoint A p z) (nativeBottom_mem_oldMap A p z)).self_of_nhds s

theorem jointFunction_nativeTop_selected
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qT p).R₂) (s : ℝ) :
    jointFunction A (nativeTopPoint A p z,s) = g (nativeTopPoint A p z) +
      correction A (.inr (.inr p)) (nativeTopPoint A p z,s) :=
  (jointFunction_eventually_selected_on_oldMap A (.inr (.inr p))
    (nativeTopPoint A p z) (nativeTop_mem_oldMap A p z)).self_of_nhds s

/-- Equality with the actual global normalized family holds at every real
parameter on the entire original R₂ region, including its physical boundary. -/
theorem normalizedFamily_nativeBottom
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) (s : ℝ) :
    normalizedFamily A (nativeBottomPoint A p z,s) =
      bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r (A.qB p).δ
        (A.qB p).R₀ (A.qB p).R₁ s (nativeBottomPoint A p z) := by
  unfold normalizedFamily
  rw [jointFunction_nativeBottom_selected A p z s]
  change g (nativeBottomPoint A p z) + bottomCorrection U F.bottom p.val
    (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁
      (nativeBottomPoint A p z,s) - c + A.b/4*(1-2*s) = _
  have hshift : g (nativeBottomPoint A p z)-f₀ p.val.val+(A.qB p).ε*(1-2*s) =
      g (nativeBottomPoint A p z)-c+A.b/4*(1-2*s) := by
    exact congrArg₂ (fun a b : ℝ => g (nativeBottomPoint A p z)-a+b*(1-2*s))
      p.property (A.ratiosB p).1
  rw [bottomCorrection_on_core U F.bottom p.val _ _ _ _ _ _
    (nativeBottom_mem_boxCore A p z),hshift]
  ring

theorem normalizedFamily_nativeTop
    (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qT p).R₂) (s : ℝ) :
    normalizedFamily A (nativeTopPoint A p z,s) =
      topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r (A.qT p).δ
        (A.qT p).R₀ (A.qT p).R₁ s (nativeTopPoint A p z) := by
  unfold normalizedFamily
  rw [jointFunction_nativeTop_selected A p z s]
  change g (nativeTopPoint A p z) + topCorrection U F.top p.val
    (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁
      (nativeTopPoint A p z,s) - c + A.b/4*(1-2*s) = _
  have hshift : g (nativeTopPoint A p z)-f₁ p.val.val+(A.qT p).ε*(1-2*s) =
      g (nativeTopPoint A p z)-c+A.b/4*(1-2*s) := by
    exact congrArg₂ (fun a b : ℝ => g (nativeTopPoint A p z)-a+b*(1-2*s))
      p.property (A.ratiosT p).1
  rw [topCorrection_on_core U F.top p.val _ _ _ _ _ _
    (nativeTop_mem_boxCore A p z),hshift]
  ring

end Poincare4D.ActualNativeJointEndPair
