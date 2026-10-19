import InteriorMorseCorrection
import TopCorrection
import AllStrataAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualThreeStratumJointPatch
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open ProperMorseHandleCharts AllStrataCommonCut ActualJointRoundingContract
open ActualInteriorMorseCorrection ActualCappedLocalCorrection ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- Literal corrections on the three ORIGINAL strata and the same original W. -/
def correction (A : JointRoundings F c η) : Index F c → CappedCylinder (U : Set P) × ℝ → ℝ
  | .inl p => interiorCorrection (D := A.DI p) (q := A.qI p)
  | .inr (.inl p) => bottomCorrection U F.bottom p.val
      (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁
  | .inr (.inr p) => topCorrection U F.top p.val
      (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁

/-- The already constructed compact supports; no support certificate is an input. -/
def kernel (A : JointRoundings F c η) : Index F c → Set (CappedCylinder (U : Set P))
  | .inl p => correctionBall (D := A.DI p) (q := A.qI p)
  | .inr (.inl p) => bottomKernel U (F.bottom.D p.val) (F.bottom.e p.val) (A.qB p).R₁
  | .inr (.inr p) => topKernel U (F.top.D p.val) (F.top.e p.val) (A.qT p).R₁

theorem kernel_isCompact (A : JointRoundings F c η) (i : Index F c) :
    IsCompact (kernel A i) := by
  rcases i with p | (p | p)
  · exact isCompact_correctionBall
  · exact bottomKernel_isCompact U _ _ _ (F.bottom.embedding p.val).continuous
  · exact topKernel_isCompact U _ _ _ (F.top.embedding p.val).continuous

theorem correction_off_kernel (A : JointRoundings F c η) (i : Index F c)
    (x : CappedCylinder (U : Set P)) (hx : x ∉ kernel A i) (s : ℝ) :
    correction A i (x,s) = 0 := by
  rcases i with p | (p | p)
  · exact interiorCorrection_eq_zero_of_not_mem (x,s) hx
  · exact bottomCorrection_off_kernel U F.bottom p.val _ _ _ _ _
      (A.qB p).R₀_R₁ (A.qB p).R₀_nonneg x hx s
  · exact topCorrection_off_kernel U F.top p.val _ _ _ _ _
      (A.qT p).R₀_R₁ (A.qT p).R₀_nonneg x hx s

theorem correction_one (A : JointRoundings F c η) (i : Index F c)
    (x : CappedCylinder (U : Set P)) : correction A i (x,1) = 0 := by
  rcases i with p | (p | p)
  · exact interiorCorrection_at_one x
  · exact bottomCorrection_one U F.bottom p.val _ _ _ _ _ x
  · exact topCorrection_one U F.top p.val _ _ _ _ _ x

theorem kernel_subset_oldMap (A : JointRoundings F c η) (i : Index F c) :
    kernel A i ⊆ range (oldMap F c i) := by
  rcases i with p | (p | p)
  · exact correctionBall_subset_closedHandle_range A p
  · rintro z ⟨q, _, rfl⟩
    exact ⟨q,rfl⟩
  · rintro z ⟨q, _, rfl⟩
    exact ⟨q,rfl⟩

theorem kernels_pairwise_disjoint (A : JointRoundings F c η) :
    Pairwise (fun i j : Index F c => Disjoint (kernel A i) (kernel A j)) := by
  intro i j hij
  exact (oldMaps_separated F c hij).mono (kernel_subset_oldMap A i) (kernel_subset_oldMap A j)

/-- The interior correction is smooth in the NATIVE boundary atlas as well as
the finite-dimensional Morse coordinate model. Only the model is reindexed. -/
theorem interior_correction_native_smooth [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (correction A (.inl p)) := by
  let q := A.qI p
  have hf5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates).mpr hg
  have hr5 := contMDiff_morseRoundedFunction (F.interior.hk p.val) (g p.val.val)
    q.ε q.r q.δ q.R₀ q.R₁ q.R₂ (A.DI p) hf5
    q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le q.R₂_smooth
  have hr : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞
      (morseRoundedFunction (F.interior.hk p.val) (g p.val.val)
        q.ε q.r q.δ q.R₀ q.R₁ (A.DI p)) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) fiveCoordinates).mp hr5
  have heq : correction A (.inl p) = fun z : CappedCylinder (U : Set P) × ℝ =>
      (1-z.2) * (morseRoundedFunction (F.interior.hk p.val) (g p.val.val)
        q.ε q.r q.δ q.R₀ q.R₁ (A.DI p) z.1-g z.1-q.ε) :=
    funext fun z => interiorCorrection_eq z
  rw [heq]
  exact (contMDiff_const.sub contMDiff_snd).mul
    (((hr.comp contMDiff_fst).sub (hg.comp contMDiff_fst)).sub contMDiff_const)

theorem correction_native_smooth [T2Space P]
    (A : JointRoundings F c η)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (i : Index F c) :
    ContMDiff (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (correction A i) := by
  rcases i with p | (p | p)
  · exact interior_correction_native_smooth A hg p
  · apply bottomCorrection_joint_smooth U F.bottom p.val _ _ _ _ _ hg
      (A.qB p).R₀_R₁ (A.qB p).R₀_nonneg
    · exact (A.qB p).R₁_R₂.trans (A.boundB p).1
    · have hpos := (A.qB p).R₀_nonneg.trans_lt (A.qB p).R₀_R₁
      nlinarith [(A.qB p).R₁_R₂, (A.boundB p).2.1]
  · apply topCorrection_joint_smooth U F.top p.val _ _ _ _ _ hg
      (A.qT p).R₀_R₁ (A.qT p).R₀_nonneg
    · exact (A.qT p).R₁_R₂.trans (A.boundT p).1
    · have hpos := (A.qT p).R₀_nonneg.trans_lt (A.qT p).R₀_R₁
      nlinarith [(A.qT p).R₁_R₂, (A.boundT p).2.1]

end Poincare4D.ActualThreeStratumJointPatch
