import SBA5R4ShapePlumbing
import SBA5R4ShapeOuter
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead
open GlobalSelfPlumbing (normalRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem model_compat_of_boundary_windows (i : SBase.BaseIndex sign) (e : SBase.Chart sign)
    (he : SBase.GoodChart sign e)
    (hw : ∀ x ∈ (SBase.baseChart sign i).source, x ∈ e.source → x ∈ FiniteKinkBoundary.boundarySet sign →
      ∃ j : SBase.BaseIndex sign, x ∈ (SBase.baseChart sign j).source ∧ Compat e (SBase.baseChart sign j)) :
    Compat (SBase.baseChart sign i) e := by
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
  have hs := (SBase.baseChart sign i).map_target hy.1
  by_cases hb : (SBase.baseChart sign i).symm y ∈ FiniteKinkBoundary.boundarySet sign
  · obtain ⟨j,hj,hc⟩ := hw _ hs hy.2 hb
    exact ⟨SBase.baseChart sign j,hj,SBase.baseChart_compat sign i j,hc.symm⟩
  · obtain ⟨b,q,hq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).cover ⟨(SBase.baseChart sign i).symm y,hb⟩
    refine ⟨(SBase.blockPatch sign b).half,?_,(SBase.baseChart_good sign i).2 b,(he.2 b).symm⟩
    rw [AmbientPatch.half_source]
    exact ⟨q,congrArg Subtype.val hq⟩

theorem model_compat_plumbing_formula (i : SBase.BaseIndex sign) (e : SBase.Chart sign)
    (k : Fin n) (σ α β η : ℝ) (hp : 0 < η)
    (he : SBase.Formula sign (SBase.plumbingDomain σ η) (SBase.plumbingCoord α β) (SBase.LocalRep sign k) e) :
    Compat (SBase.baseChart sign i) e :=
  model_compat_of_boundary_windows i e he.2.2 (fun x _ hx hb => plumbing_standard_at_boundary e k σ α β η hp he x hx hb)

theorem model_compat_outer_formula (i : SBase.BaseIndex sign) (e : SBase.Chart sign)
    (α η : ℝ) (hp : 0 < η) (hs : η < 1/16)
    (he : SBase.Formula sign (SBase.outerDomain η) (SBase.outerCoord n α) (SBase.OutsideRep sign) e) :
    Compat (SBase.baseChart sign i) e :=
  model_compat_of_boundary_windows i e he.2.2 (fun x _ hx _ => outer_standard e α η hp hs he x hx)
end Poincare4D.SBA5.R4
