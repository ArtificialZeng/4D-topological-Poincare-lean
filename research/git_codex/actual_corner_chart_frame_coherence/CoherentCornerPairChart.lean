import FixedCenterChartDerivative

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
open Poincare4D.PrescribedCornerImmersion
open Poincare4D.PrescribedCornerNormalFrame
open Poincare4D.CornerThickeningChart
open Poincare4D.WholeOpenCornerEmbedding

namespace Poincare4D.CornerChartFrameCoherence

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- A centered true whole-image pair chart whose inverse standard vertical
derivatives are the SAME specified frame vectors, at the SAME actual base. -/
def HasCenteredFrameCoherentChart (H : (ℝ×ℝ)→X) (W : Set (ℝ×ℝ))
    (F : ContinuousNormalFrameOn H W) (z : W) : Prop :=
  ∃Ψ : OpenPartialHomeomorph X D4,
    H z.val∈Ψ.source ∧ Ψ (H z.val)=(z.val,0) ∧ (z.val,0)∈Ψ.target ∧
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
    ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
    (∀x∈Ψ.source,(Ψ x).2=0 ↔ x∈range (fun y : W=>H y.val)) ∧
    ∃hbase : Ψ.symm (z.val,0)=H z.val,
      ∀i : Fin 2,transportTangent hbase
        (mfderiv 𝓘(ℝ,D4) (𝓡∂ 4) Ψ.symm (z.val,0) (verticalTangent z.val i)) =
          F.vector z i

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Strengthen the actual fixed-center construction by retaining its true
forward formula. The existing inverse theorem is invoked; it is not rebuilt. -/
theorem exists_fixed_center_coherent_germ {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) :
    ∃J : OpenPartialHomeomorph D4 (E2×E2),
      (z.val,0)∈J.source ∧ J.source⊆Prod.fst ⁻¹' openSquare ε ∧
      (J : D4→E2×E2)=thickening
        (fun t : ℝ=>(C.chart (A t)).2) (fun t : ℝ=>(C.chart (B t)).1) z.val ∧
      let Ψ := patchGermChart O T Q S a b C J
      H z.val∈Ψ.source ∧ Ψ (H z.val)=(z.val,0) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
      (∀y : ℝ×ℝ,(y,0)∈J.source → H y∈Ψ.source ∧ Ψ (H y)=(y,0)) ∧
      (∀x∈Ψ.source,(Ψ x).2=0 ↔ ∃y : ℝ×ℝ,(y,0)∈J.source ∧ x=H y) ∧
      ∃hbase : Ψ.symm (z.val,0)=H z.val,
        ∀i : Fin 2,transportTangent hbase
          (mfderiv 𝓘(ℝ,D4) (𝓡∂ 4) Ψ.symm (z.val,0) (verticalTangent z.val i)) =
            actualNormalVector O T Q S a b C A B H hH z i := by
  let α : ℝ→E2 := fun t=>(C.chart (A t)).2
  let β : ℝ→E2 := fun t=>(C.chart (B t)).1
  have hW : IsOpen (openSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hα (t : ℝ) (ht : t∈Ioo (-2*ε) (2*ε)) : ContDiffAt ℝ ∞ α t := by
    have hs := (hH.curves_source t ht).1
    exact (((C.smooth (A t) hs).contMDiffAt
      (C.chart.open_source.mem_nhds hs)).comp t (hA t)).contDiffAt.snd
  have hβ (t : ℝ) (ht : t∈Ioo (-2*ε) (2*ε)) : ContDiffAt ℝ ∞ β t := by
    have hs := (hH.curves_source t ht).2
    exact (((C.smooth (B t) hs).contMDiffAt
      (C.chart.open_source.mem_nhds hs)).comp t (hB t)).contDiffAt.fst
  have hM : ContDiffOn ℝ ∞ (fun y : ℝ×ℝ=>(β y.2,α y.1)) (openSquare ε) := by
    intro y hy
    exact (((hβ y.2 hy.2).comp y contDiff_snd.contDiffAt).prodMk
      ((hα y.1 hy.1).comp y contDiff_fst.contDiffAt)).contDiffWithinAt
  have hav := first_curve_coordinate_velocity_ne_zero O T Q S a b C A hA hAfirst
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).1) z.property.1 (hAvel z.val.1)
  have hbv := second_curve_coordinate_velocity_ne_zero O T Q S a b C B hB hBsecond
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).2) z.property.2 (hBvel z.val.2)
  obtain ⟨J,hzJ,hJW,hJF,hJs,hJi,hJzero⟩ := exists_thickening_chart α β hW hM z.property
    ((hα z.val.1 z.property.1).differentiableAt (by simp))
    ((hβ z.val.2 z.property.2).differentiableAt (by simp)) hav hbv
  let Ψ := patchGermChart O T Q S a b C J
  have hcoord (y : ℝ×ℝ) (hy : y∈openSquare ε) :
      C.chart (H y)=(β y.2,α y.1) := by
    rw [hH.formula y]
    exact C.chart.right_inv (hH.coordinates_target y hy)
  have hzero (y : ℝ×ℝ) (hy : (y,0)∈J.source) : H y∈Ψ.source ∧ Ψ (H y)=(y,0) := by
    have hyW : y∈openSquare ε := hJW hy
    have hc : C.chart (H y)=J (y,0) := (hcoord y hyW).trans (hJzero y).symm
    constructor
    · exact ⟨hH.image_source y hyW,by change C.chart (H y)∈J.target;rw [hc];exact J.map_source hy⟩
    · change J.symm (C.chart (H y))=(y,0)
      rw [hc]
      exact J.left_inv hy
  refine ⟨J,hzJ,hJW,hJF,(hzero z.val hzJ).1,(hzero z.val hzJ).2,?_,?_,hzero,?_,?_⟩
  · intro x hx
    have hc := (C.smooth x hx.1).contMDiffAt (C.chart.open_source.mem_nhds hx.1)
    have hj := (hJi (C.chart x) hx.2).contDiffAt (J.open_target.mem_nhds hx.2)
    exact (hj.contMDiffAt.comp x hc).contMDiffWithinAt
  · intro w hw
    have hj := (hJs w hw.1).contDiffAt (J.open_source.mem_nhds hw.1)
    have hc := (C.inverse_smooth (J w) hw.2).contMDiffAt
      (C.chart.open_target.mem_nhds hw.2)
    exact (hc.comp w hj.contMDiffAt).contMDiffWithinAt
  · intro x hx
    constructor
    · intro hn
      have hxJ : Ψ x∈J.source := (Ψ.map_source hx).1
      have he : Ψ x=((Ψ x).1,0) := Prod.ext rfl hn
      have hy : ((Ψ x).1,0)∈J.source := he ▸ hxJ
      refine ⟨(Ψ x).1,hy,?_⟩
      exact Ψ.injOn hx (hzero _ hy).1 (he.trans (hzero _ hy).2.symm)
    · rintro ⟨y,hy,rfl⟩
      rw [(hzero y hy).2]
  · exact fixed_center_inverse_normal_derivatives O T Q S a b C A B hA hB H hH z J hJF

/-- The actual fixed-center coherent inverse survives the ambient open cut
that upgrades the local germ to the WHOLE original patch image. -/
theorem exists_centered_frame_coherent_chart {p : X}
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
    (F : ContinuousNormalFrameOn H (openSquare ε))
    (hF : ∀(z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2),
      F.vector z i=actualNormalVector O T Q S a b C A B H hH z i)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) :
    HasCenteredFrameCoherentChart H (openSquare ε) F z := by
  obtain ⟨J,hzJ,hJW,_hJF,hzΨ,hcenter,hs,hi,_hzero,haxis,hbase,hder⟩ :=
    exists_fixed_center_coherent_germ O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel H hH z
  let Ψ₀ := patchGermChart O T Q S a b C J
  let U₀ : Set {y : ℝ×ℝ // y∈openSquare ε} := {y | (y.val,(0:ℝ×ℝ))∈J.source}
  have hU : IsOpen U₀ :=
    J.open_source.preimage (continuous_subtype_val.prodMk continuous_const)
  have hEmb := prescribed_patch_isEmbedding O T Q S a b C A B hA hB hAinj hBinj
    hAfirst hBsecond hε H hH
  obtain ⟨V,hV,hpre⟩ := hEmb.isInducing.isOpen_iff.mp hU
  have hzV : H z.val∈V := by
    have hmem : z∈U₀ := hzJ
    rw [←hpre] at hmem
    exact hmem
  let Ψ := Ψ₀.restrOpen V hV
  have hsrc : H z.val∈Ψ.source := ⟨hzΨ,hzV⟩
  have hctgt : (z.val,0)∈Ψ.target := by
    rw [←hcenter]
    exact Ψ.map_source hsrc
  refine ⟨Ψ,hsrc,hcenter,hctgt,?_,?_,?_,hbase,?_⟩
  · exact hs.mono (fun x hx=>hx.1)
  · exact hi.mono (fun w hw=>hw.1)
  · intro x hx
    change (Ψ₀ x).2=0 ↔ x∈range (fun y : {y : ℝ×ℝ // y∈openSquare ε}=>H y.val)
    constructor
    · intro hxzero
      obtain ⟨y,hyJ,hxy⟩ := (haxis x hx.1).mp hxzero
      exact ⟨⟨y,hJW hyJ⟩,hxy.symm⟩
    · rintro ⟨y,rfl⟩
      have hyU : y∈U₀ := by
        rw [←hpre]
        exact hx.2
      exact (haxis (H y.val) hx.1).mpr ⟨y.val,hyU,rfl⟩
  · intro i
    exact (hder i).trans (hF z i).symm

end Poincare4D.CornerChartFrameCoherence
