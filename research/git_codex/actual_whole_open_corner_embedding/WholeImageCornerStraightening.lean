import ActualTwoTubeOpenCornerEmbedding
import ActualCornerThickeningChart
import ActualFramedCornerGerm

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.CornerThickeningChart
open Poincare4D.PrescribedCornerNormalFrame

namespace Poincare4D.WholeOpenCornerEmbedding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- An actual local patch-germ chart and a genuine embedding of the WHOLE
parameter domain yield an ambient pair chart for the WHOLE original image.
Only an ambient neighborhood is restricted; C, W and H stay unchanged. -/
theorem exists_whole_image_patch_chart {p : X}
    (C : ActualCornerChart O T Q S a b p) (H : (ℝ×ℝ)→X)
    (W : Set (ℝ×ℝ)) (z : ℝ×ℝ)
    (hG : HasActualPatchGermChart O T Q S a b C H W z)
    (hEmb : Topology.IsEmbedding (fun y : W=>H y.val)) :
    ∃Ψ : OpenPartialHomeomorph X D4,
      H z∈Ψ.source ∧ Ψ (H z)=(z,0) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
      (∀x∈Ψ.source,(Ψ x).2=0 ↔ x∈range (fun y : W=>H y.val)) := by
  obtain ⟨J,hzJ,hJW,hzΨ,hcenter,hs,hi,hzero,haxis⟩ := hG
  let Ψ₀ := patchGermChart O T Q S a b C J
  let U₀ : Set W := {y | (y.val,(0:ℝ×ℝ))∈J.source}
  have hU : IsOpen U₀ :=
    J.open_source.preimage (continuous_subtype_val.prodMk continuous_const)
  obtain ⟨V,hV,hpre⟩ := hEmb.isInducing.isOpen_iff.mp hU
  have hzW : z∈W := hJW hzJ
  have hzV : H z∈V := by
    have hmem : (⟨z,hzW⟩ : W)∈U₀ := hzJ
    rw [←hpre] at hmem
    exact hmem
  let Ψ := Ψ₀.restrOpen V hV
  refine ⟨Ψ,⟨hzΨ,hzV⟩,hcenter,?_,?_,?_⟩
  · exact hs.mono (fun x hx=>hx.1)
  · exact hi.mono (fun w hw=>hw.1)
  · intro x hx
    change (Ψ₀ x).2=0 ↔ x∈range (fun y : W=>H y.val)
    constructor
    · intro hxzero
      obtain ⟨y,hyJ,hxy⟩ := (haxis x hx.1).mp hxzero
      exact ⟨⟨y,hJW hyJ⟩,hxy.symm⟩
    · rintro ⟨y,rfl⟩
      have hyU : y∈U₀ := by
        rw [←hpre]
        exact hx.2
      exact (haxis (H y.val) hx.1).mpr ⟨y.val,hyU,rfl⟩

/-- Original smooth injective regular prescribed curves give a genuine smooth
pair chart of the WHOLE original open patch image at each original point. -/
theorem exists_prescribed_patch_whole_image_chart {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0)
    {ε : ℝ} (hε : 0<ε) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    {z : ℝ×ℝ} (hz : z∈openSquare ε) :
    ∃Ψ : OpenPartialHomeomorph X D4,
      H z∈Ψ.source ∧ Ψ (H z)=(z,0) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
      (∀x∈Ψ.source,(Ψ x).2=0 ↔
        x∈range (fun y : {y : ℝ×ℝ // y∈openSquare ε}=>H y.val)) := by
  have hG : HasActualPatchGermChart O T Q S a b C H (openSquare ε) z :=
    exists_actual_patch_germ_chart O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel H hH hz
  exact exists_whole_image_patch_chart O T Q S a b C H (openSquare ε) z hG
    (prescribed_patch_isEmbedding O T Q S a b C A B hA hB hAinj hBinj hAfirst hBsecond
      hε H hH)

/-- Consume the actual framed-germ producer ONCE, preserve its SAME C, ε, H,
complete hH, true frame and literal vectors, and append whole-domain embedding
and genuine ambient pair charts of the WHOLE original open image. -/
theorem exists_actual_framed_whole_image_corner_charts
    (u v : CellBoundary 3)
    (h : normalSlice O T a u=normalSlice Q S b v)
    (ht : MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) u v h)
    (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Injective A) (hBinj : Injective B)
    (hA0 : A 0=normalSlice O T a u)
    (hB0 : B 0=normalSlice O T a u)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0) :
    ∃C : ActualCornerChart O T Q S a b (normalSlice O T a u),
      ∃ε : ℝ,0<ε ∧ ∃H : (ℝ×ℝ)→X,
        ∃hH : PrescribedPatchData O T Q S a b C A B ε H,
          ∃F : ContinuousNormalFrameOn H (openSquare ε),
            (∀(z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2),
              F.vector z i=actualNormalVector O T Q S a b C A B H hH z i) ∧
            (∀z∈openSquare ε,HasActualPatchGermChart O T Q S a b C H (openSquare ε) z) ∧
            Topology.IsEmbedding (fun y : {y : ℝ×ℝ // y∈openSquare ε}=>H y.val) ∧
            ∀z∈openSquare ε,∃Ψ : OpenPartialHomeomorph X D4,
              H z∈Ψ.source ∧ Ψ (H z)=(z,0) ∧
              ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
              ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
              (∀x∈Ψ.source,(Ψ x).2=0 ↔
                x∈range (fun y : {y : ℝ×ℝ // y∈openSquare ε}=>H y.val)) := by
  obtain ⟨C,ε,hε,H,hH,F,hF,hG⟩ :=
    Poincare4D.CornerThickeningChart.exists_actual_framed_corner_germs
      O T Q S a b u v h ht A B hA hB hAinj hBinj hA0 hB0 hAfirst hBsecond hAvel hBvel
  have hEmb := prescribed_patch_isEmbedding O T Q S a b C A B hA hB hAinj hBinj
    hAfirst hBsecond hε H hH
  refine ⟨C,ε,hε,H,hH,F,hF,hG,hEmb,?_⟩
  intro z hz
  exact exists_whole_image_patch_chart O T Q S a b C H (openSquare ε) z (hG z hz) hEmb

end Poincare4D.WholeOpenCornerEmbedding
