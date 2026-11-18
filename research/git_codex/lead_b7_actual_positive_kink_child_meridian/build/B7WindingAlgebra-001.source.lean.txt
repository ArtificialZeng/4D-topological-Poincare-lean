import B7PeripheralWinding

/-! Winding rules measured on the existing based parameter loop. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7ChildOutgoing

open DifferentialGeometry.Topology (loopCircle)
open FramingInvariant (baseCircleLoop baseCircleLoop_apply)

private def loopTrack (f : C(loopCircle,loopCircle)) : C(I,loopCircle) :=
  ⟨fun t => f (baseCircleLoop t),f.continuous.comp baseCircleLoop.continuous⟩

private theorem realTrack_exists (f : C(loopCircle,loopCircle)) :
    ∃ u : C(I,ℝ), ((↑) : ℝ → loopCircle) ∘ u = loopTrack f := by
  have hs : Function.Surjective ((↑) : ℝ → loopCircle) := QuotientAddGroup.mk_surjective
  obtain ⟨x,hx⟩ := hs (loopTrack f 0)
  obtain ⟨u,hu,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).exists_path_lifts (loopTrack f) x hx.symm
  exact ⟨u,hu⟩

private theorem winding_eq_endpoints (f : C(loopCircle,loopCircle)) (u : C(I,ℝ))
    (hu : ((↑) : ℝ → loopCircle) ∘ u = loopTrack f) :
    (winding f : ℝ) = u 1 - u 0 := by
  exact (AddCircle.windingNumber_eq_div (baseCircleLoop.map f.continuous) u hu).trans (div_one _)

theorem winding_id : winding (ContinuousMap.id loopCircle) = 1 := by
  let u : C(I,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  have he : ((↑) : ℝ → loopCircle) ∘ u = loopTrack (ContinuousMap.id _) :=
    funext fun t => (baseCircleLoop_apply t).symm
  exact_mod_cast (winding_eq_endpoints (ContinuousMap.id _) u he).trans (show (1 : ℝ) - 0 = 1 by norm_num)

theorem winding_add (f g : C(loopCircle,loopCircle)) :
    winding (f+g) = winding f + winding g := by
  obtain ⟨u,hu⟩ := realTrack_exists f
  obtain ⟨v,hv⟩ := realTrack_exists g
  have h : ((↑) : ℝ → loopCircle) ∘ (u+v : C(I,ℝ)) = loopTrack (f+g) := by
    funext t
    exact (AddCircle.coe_add (1 : ℝ) (u t) (v t)).trans
      (congrArg₂ (· + ·) (congr_fun hu t) (congr_fun hv t))
  have hf := winding_eq_endpoints f u hu
  have hg := winding_eq_endpoints g v hv
  have hfg := winding_eq_endpoints (f+g) (u+v) h
  change (winding (f+g) : ℝ) = u 1 + v 1 - (u 0 + v 0) at hfg
  exact_mod_cast (show (winding (f+g) : ℝ) = (winding f : ℝ) + (winding g : ℝ) by linarith)

theorem winding_sub (f g : C(loopCircle,loopCircle)) :
    winding (f-g) = winding f - winding g := by
  have h := winding_add (f-g) g
  rw [sub_add_cancel] at h
  omega

theorem winding_sum {ι : Type} (s : Finset ι) (f : ι → C(loopCircle,loopCircle)) :
    winding (∑ i ∈ s, f i) = ∑ i ∈ s, winding (f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact winding_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,winding_add,ih]

theorem winding_homotopic_eq {f g : C(loopCircle,loopCircle)} (h : f.Homotopic g) :
    winding f = winding g := by
  obtain ⟨H⟩ := h
  let J : C(I × loopCircle,loopCircle) :=
    H.toContinuousMap - f.comp ⟨Prod.snd,continuous_snd⟩
  let z := ContinuousMap.const loopCircle (0 : ℝ)
  have hzero (x : loopCircle) : J (0,x) = realQuotient (z x) := by
    change H (0,x) - f x = (0 : loopCircle)
    rw [H.apply_zero,sub_self]
  let cov := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  let L := cov.liftHomotopy J z hzero
  let l := L.comp ((ContinuousMap.const loopCircle (1 : I)).prodMk (ContinuousMap.id loopCircle))
  have hl : realQuotient.comp l = g-f := by
    apply ContinuousMap.ext
    intro x
    exact (congr_fun (cov.liftHomotopy_lifts J z hzero) (1,x)).trans
      (congrArg (fun y => y-f x) (H.apply_one x))
  have hh := winding_zero_of_simplyConnected l realQuotient
  rw [hl,winding_sub] at hh
  omega

end Poincare4D.B7ChildOutgoing
