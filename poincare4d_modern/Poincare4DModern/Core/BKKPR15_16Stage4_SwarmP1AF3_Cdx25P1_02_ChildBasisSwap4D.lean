import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Poincare4DModern.Core.BKKPR17_18ContractionAndPushOff4D

/-!
# Sub2.5: shell basis symmetry of the literal abstract Body interface

The frozen body carrier and partner metadata are invariant under an exact smooth
reparametrization exchanging the two attaching regions. This is an internal
symmetry of the quantified inputs, not an ambient perturbation.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Swap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}

omit [SecondCountableTopology M] in
/-- Swap the two symplectic basis attaching regions while retaining all body geometry,
all punctures, all target labels, and all literal full B-boundary clearance fields. -/
def cdx25p1_swapPunctured (Q : Extra05ESub25PuncturedBody G x) :
    Extra05ESub25PuncturedBody G x where
  C := Q.C
  hSub_G := Q.hSub_G
  g := Q.g
  hg := Q.hg
  u := Q.u
  δ := Q.δ
  hδ0 := Q.hδ0
  hu_in := Q.hu_in
  hu_disj := Q.hu_disj
  hC_inj := Q.hC_inj
  torusMap := fun j => Q.torusMap j ∘ torusSwapAB4D
  torusOpenDom := fun j => torusSwapOpenDom ∩ torusSwapAB4D ⁻¹' Q.torusOpenDom j
  htor_open := fun j =>
    (contDiffOn_torusSwapAB4DWithSign 1).continuousOn.isOpen_inter_preimage
      isOpen_torusSwapOpenDom (Q.htor_open j)
  htor_cd := fun j =>
    (Q.htor_cd j).comp
      (((contDiffOn_torusSwapAB4DWithSign 1).contMDiffOn).mono inter_subset_left) inter_subset_right
  htor_bij := fun j z hz => by
    have h1 : DifferentiableAt ℝ torusSwapAB4D z :=
      ((contDiffOn_torusSwapAB4DWithSign 1).contDiffAt (isOpen_torusSwapOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (chartAt Euc4 (Q.torusMap j (torusSwapAB4D z)) ∘ Q.torusMap j) (torusSwapAB4D z) := by
      have hcd := (Q.htor_cd j).contMDiffAt ((Q.htor_open j).mem_nhds hz.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Q.torusMap j (torusSwapAB4D z)))
          (Q.torusMap j (torusSwapAB4D z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp (torusSwapAB4D z) hcd).contDiffAt).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Q.torusMap j (torusSwapAB4D z)) ∘ Q.torusMap j) ∘ torusSwapAB4D) z)
    rw [fderiv_comp z h2 h1]
    exact (Q.htor_bij j (torusSwapAB4D z) hz.2).comp (torusSwapAB4D_bijective_fderiv hz.1)
  htor_dom := fun j z hz =>
    ⟨modelPuncturedTorus4D_subset_torusSwapOpenDom hz,
      Q.htor_dom j (torusSwapAB4D_image_modelPuncturedTorus4D ▸ ⟨z, hz, rfl⟩)⟩
  htor_inj := fun j z₁ hz₁ z₂ hz₂ hEq => by
    have ht₁ : torusSwapAB4D z₁ ∈ modelPuncturedTorus4D :=
      torusSwapAB4D_image_modelPuncturedTorus4D ▸ ⟨z₁, hz₁, rfl⟩
    have ht₂ : torusSwapAB4D z₂ ∈ modelPuncturedTorus4D :=
      torusSwapAB4D_image_modelPuncturedTorus4D ▸ ⟨z₂, hz₂, rfl⟩
    have h2 := congrArg torusSwapAB4DInv (Q.htor_inj j ht₁ ht₂ hEq)
    rwa [torusSwapAB4D_leftInv (modelPuncturedTorus4D_subset_torusSwapOpenDom hz₁),
      torusSwapAB4D_leftInv (modelPuncturedTorus4D_subset_torusSwapOpenDom hz₂)] at h2
  htor_pw := fun j₁ j₂ hne => by
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.htor_pw hne
  htor_K := fun j => by
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.htor_K j
  seamParam := fun j => (Q.seamParam j).trans torusPuncturedBdrySwap
  hseam_glue := fun j p => by
    rw [Q.hseam_glue j p]
    dsimp only [Function.comp_apply, Homeomorph.trans_apply, torusPuncturedBdrySwap]
    congr 1
    let q := Q.seamParam j ⟨p.1.1.1, p.2⟩
    have hθ : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.1.2
    have hφ : ‖(q.1.2 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2.2
    have hv : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hq : ‖(q.1.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := q.2
    have hsw : ‖(q.1.2 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.1.1 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := by
      linarith only [hq]
    exact (torusSwapAB4D_seam hφ hθ hv hsw).symm
  hbase_inter_torus := fun j => by
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.hbase_inter_torus j
  hseam_open := fun j p hp hv => by
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4DInt]
    exact Q.hseam_open j p hp hv
  bA := Q.bB
  bB := Q.bA
  hbA_eq := fun j p => by
    rw [Function.comp_apply, torusSwapAB4D_basisA, Q.hbB_eq]
  hbB_eq := fun j p => by
    rw [Function.comp_apply, torusSwapAB4D_basisB, Q.hbA_eq]
  hC_punc_lower := Q.hC_punc_lower
  htor_lower := fun j => by
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.htor_lower j
  target := Q.target
  T_arm := Q.T_arm
  S_shell := Q.S_shell
  hT_sub := Q.hT_sub
  hS_small := Q.hS_small
  hCT := Q.hCT
  hTS := Q.hTS
  htor_sub_armShell := fun j => by
    rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.htor_sub_armShell j
  hBody_clear_exact := fun m => by
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.hBody_clear_exact m
  hBody_clear_MA1 := fun m => by
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.hBody_clear_MA1 m
  hBody_clear_crescent := fun m => by
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.hBody_clear_crescent m
  hBody_clear_ext := by
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.hBody_clear_ext
  hOpenBody_clear_bB := fun m => by
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
    exact Q.hOpenBody_clear_bB m

omit [SecondCountableTopology M] in
def cdx25p1_swapBranch (B : Extra05ESub25BodyBranch G x) :
    Extra05ESub25BodyBranch G x :=
  match B with
  | .embedded E => .embedded E
  | .punctured Q => .punctured (cdx25p1_swapPunctured Q)

@[simp] theorem cdx25p1_swapBranch_bodyEnv (B : Extra05ESub25BodyBranch G x) :
    (cdx25p1_swapBranch B).bodyEnv = B.bodyEnv := by
  cases B with
  | embedded E => rfl
  | punctured Q =>
    simp only [cdx25p1_swapBranch, Extra05ESub25BodyBranch.bodyEnv, cdx25p1_swapPunctured]
    simp_rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]

@[simp] theorem cdx25p1_swapBranch_genus (B : Extra05ESub25BodyBranch G x) :
    (cdx25p1_swapBranch B).genus = B.genus := by cases B <;> rfl

def cdx25p1_swapIdx (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    Fin (cdx25p1_swapBranch B).genus :=
  j.cast (cdx25p1_swapBranch_genus B).symm

@[simp] theorem cdx25p1_swapBranch_bA (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    (cdx25p1_swapBranch B).bA (cdx25p1_swapIdx B j) = B.bB j := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q => rfl

@[simp] theorem cdx25p1_swapBranch_bB (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    (cdx25p1_swapBranch B).bB (cdx25p1_swapIdx B j) = B.bA j := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q => rfl

@[simp] theorem cdx25p1_swapBranch_target (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    (cdx25p1_swapBranch B).target (cdx25p1_swapIdx B j) = B.target j := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q => rfl

/-- The globally swapped body still satisfies the frozen body package, with identical envelopes. -/
def cdx25p1_swapBody (Body : Extra05ESub25BodyData G) : Extra05ESub25BodyData G where
  branch := fun y => cdx25p1_swapBranch (Body.branch y)
  bodies_pw := fun x y hne => by
    simp only [cdx25p1_swapBranch_bodyEnv]
    exact Body.bodies_pw hne

end Swap

#print axioms cdx25p1_swapPunctured
#print axioms cdx25p1_swapBranch
#print axioms cdx25p1_swapIdx
#print axioms cdx25p1_swapBranch_bodyEnv
#print axioms cdx25p1_swapBranch_genus
#print axioms cdx25p1_swapBranch_bA
#print axioms cdx25p1_swapBranch_bB
#print axioms cdx25p1_swapBranch_target
#print axioms cdx25p1_swapBody

end Poincare4DModern.Core
