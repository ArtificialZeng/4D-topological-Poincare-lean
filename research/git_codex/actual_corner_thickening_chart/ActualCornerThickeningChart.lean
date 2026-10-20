import MixedCornerThickening
import ActualTwoTubeCornerImmersion

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion

namespace Poincare4D.CornerThickeningChart

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

def patchGermChart {p : X} (C : ActualCornerChart O T Q S a b p)
    (J : OpenPartialHomeomorph D4 (E2×E2)) : OpenPartialHomeomorph X D4 :=
  C.chart.trans J.symm

/-- Exact local normal-thickening data for an unchanged parametrized patch.
The zero-axis equivalence is for the selected local parameter germ. -/
def HasActualPatchGermChart {p : X} (C : ActualCornerChart O T Q S a b p)
    (H : (ℝ×ℝ)→X) (W : Set (ℝ×ℝ)) (z : ℝ×ℝ) : Prop :=
    ∃J : OpenPartialHomeomorph D4 (E2×E2),
      (z,0)∈J.source ∧ J.source⊆Prod.fst ⁻¹' W ∧
      let Ψ := patchGermChart O T Q S a b C J
      H z∈Ψ.source ∧ Ψ (H z)=(z,0) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
      (∀y:ℝ×ℝ,(y,0)∈J.source → H y∈Ψ.source ∧ Ψ (H y)=(y,0)) ∧
      (∀x∈Ψ.source,(Ψ x).2=0 ↔
        ∃y:ℝ×ℝ,(y,0)∈J.source ∧ x=H y)

/-- The SAME actual patch admits a genuine smooth ambient normal-thickening
chart at every point. Only the local parameter neighborhood is selected;
the actual chart, global patch and its original radius are retained.
The axis equivalence describes precisely that local patch germ, not a global
Whitney disk or its prescribed boundary framing. -/
theorem exists_actual_patch_germ_chart {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀t:ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t:ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t:ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t:ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0)
    {ε:ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    {z:ℝ×ℝ} (hz:z∈openSquare ε) :
    ∃J : OpenPartialHomeomorph D4 (E2×E2),
      (z,0)∈J.source ∧ J.source⊆Prod.fst ⁻¹' openSquare ε ∧
      let Ψ := patchGermChart O T Q S a b C J
      H z∈Ψ.source ∧ Ψ (H z)=(z,0) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ,D4) ∞ Ψ Ψ.source ∧
      ContMDiffOn 𝓘(ℝ,D4) (𝓡∂ 4) ∞ Ψ.symm Ψ.target ∧
      (∀y:ℝ×ℝ,(y,0)∈J.source → H y∈Ψ.source ∧ Ψ (H y)=(y,0)) ∧
      (∀x∈Ψ.source,(Ψ x).2=0 ↔
        ∃y:ℝ×ℝ,(y,0)∈J.source ∧ x=H y) := by
  let α : ℝ→E2 := fun t=>(C.chart (A t)).2
  let β : ℝ→E2 := fun t=>(C.chart (B t)).1
  have hW : IsOpen (openSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hα (t:ℝ) (ht:t∈Ioo (-2*ε) (2*ε)) : ContDiffAt ℝ ∞ α t := by
    have hs := (hH.curves_source t ht).1
    exact (((C.smooth (A t) hs).contMDiffAt
      (C.chart.open_source.mem_nhds hs)).comp t (hA t)).contDiffAt.snd
  have hβ (t:ℝ) (ht:t∈Ioo (-2*ε) (2*ε)) : ContDiffAt ℝ ∞ β t := by
    have hs := (hH.curves_source t ht).2
    exact (((C.smooth (B t) hs).contMDiffAt
      (C.chart.open_source.mem_nhds hs)).comp t (hB t)).contDiffAt.fst
  have hM : ContDiffOn ℝ ∞ (fun y:ℝ×ℝ=>(β y.2,α y.1)) (openSquare ε) := by
    intro y hy
    exact (((hβ y.2 hy.2).comp y contDiff_snd.contDiffAt).prodMk
      ((hα y.1 hy.1).comp y contDiff_fst.contDiffAt)).contDiffWithinAt
  have hav := first_curve_coordinate_velocity_ne_zero O T Q S a b C A hA hAfirst
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).1) hz.1 (hAvel z.1)
  have hbv := second_curve_coordinate_velocity_ne_zero O T Q S a b C B hB hBsecond
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).2) hz.2 (hBvel z.2)
  obtain ⟨J,hzJ,hJW,_hJF,hJs,hJi,hJzero⟩ := exists_thickening_chart α β hW hM hz
    ((hα z.1 hz.1).differentiableAt (by simp))
    ((hβ z.2 hz.2).differentiableAt (by simp)) hav hbv
  let Ψ := patchGermChart O T Q S a b C J
  have hcoord (y:ℝ×ℝ) (hy:y∈openSquare ε) :
      C.chart (H y)=(β y.2,α y.1) := by
    rw [hH.formula y]
    exact C.chart.right_inv (hH.coordinates_target y hy)
  have hzero (y:ℝ×ℝ) (hy:(y,0)∈J.source) : H y∈Ψ.source ∧ Ψ (H y)=(y,0) := by
    have hyW : y∈openSquare ε := hJW hy
    have hc : C.chart (H y)=J (y,0) := (hcoord y hyW).trans (hJzero y).symm
    constructor
    · exact ⟨hH.image_source y hyW,by change C.chart (H y)∈J.target;rw [hc];exact J.map_source hy⟩
    · change J.symm (C.chart (H y))=(y,0)
      rw [hc]
      exact J.left_inv hy
  refine ⟨J,hzJ,hJW,(hzero z hzJ).1,(hzero z hzJ).2,?_,?_,hzero,?_⟩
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

end Poincare4D.CornerThickeningChart
