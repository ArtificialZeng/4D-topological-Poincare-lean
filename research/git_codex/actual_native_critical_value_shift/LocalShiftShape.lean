import DifferentialGeometry.Topology.Morse.Rearrangement.MonotoneShift
import DifferentialGeometry.Topology.Morse.RelativePerturbationChart
import Mathlib.Geometry.Manifold.BumpFunction

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Poincare4D.ActualNativeCriticalValueShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

/-- Constant translation preserves the actual derivative, including on manifolds with boundary. -/
theorem critical_add_const_iff {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (ε : ℝ) (x : M) :
    IsCriticalPointAt I (fun y => f y + ε) x ↔ IsCriticalPointAt I f x := by
  unfold IsCriticalPointAt
  have h : (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun y=>f y+ε) x) =
      (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) f x) +
      (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun _ : M=>ε) x) := by
    exact mfderiv_add ((hf x).mdifferentiableAt (by simp))
      (mdifferentiableAt_const (c:=ε) (I:=I) (x:=x))
  have hconst : (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun _ : M=>ε) x)=0 := by
    exact mfderiv_const
  rw [hconst,add_zero] at h
  constructor
  · intro hc
    have hz : (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) (fun y=>f y+ε) x)=0 := by exact hc
    exact h.symm.trans hz
  · intro hc
    have hz : (show TangentSpace I x →L[ℝ] ℝ from mfderiv I 𝓘(ℝ,ℝ) f x)=0 := by exact hc
    exact h.trans hz

theorem hessian_add_const (f : M → ℝ) (ε : ℝ) (x : M) :
    hessianAt I (fun y => f y + ε) x = hessianAt I f x :=
  MonotoneShift.chartHessianAt_add_const _ _ ε

theorem index_add_const (f : M → ℝ) (ε : ℝ) (x : M) :
    morseIndex I (fun y => f y + ε) x = morseIndex I f x := by
  unfold morseIndex
  rw [hessian_add_const]

/-- The exact local alternatives arising from a real bump shift. -/
def LocalShiftShape (f g : M → ℝ) (ε : ℝ) (x : M) : Prop :=
  (g =ᶠ[𝓝 x] f) ∨ (g =ᶠ[𝓝 x] fun y => f y + ε) ∨
    (¬IsCriticalPointAt I f x ∧ ¬IsCriticalPointAt I g x)

theorem LocalShiftShape.critical_iff {f g : M → ℝ} {ε : ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (h : LocalShiftShape (I:=I) f g ε x) :
    IsCriticalPointAt I g x ↔ IsCriticalPointAt I f x := by
  rcases h with h | h | h
  · exact MonotoneShift.isCriticalPointAt_congr_nhds h
  · exact (MonotoneShift.isCriticalPointAt_congr_nhds h).trans (critical_add_const_iff hf ε x)
  · exact iff_of_false h.2 h.1

theorem LocalShiftShape.nondegenerate_iff {f g : M → ℝ} {ε : ℝ} {x : M}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (h : LocalShiftShape (I:=I) f g ε x) :
    IsNondegenerateCriticalPointAt I g x ↔ IsNondegenerateCriticalPointAt I f x := by
  rcases h with h | h | h
  · exact MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds h
  · apply (MonotoneShift.isNondegenerateCriticalPointAt_congr_nhds h).trans
    change (IsCriticalPointAt I (fun y=>f y+ε) x ∧
      (QuadraticMap.associated (R:=ℝ) (hessianAt I (fun y=>f y+ε) x)).SeparatingLeft) ↔
      (IsCriticalPointAt I f x ∧ (QuadraticMap.associated (R:=ℝ) (hessianAt I f x)).SeparatingLeft)
    rw [critical_add_const_iff hf, hessian_add_const]
  · exact iff_of_false (fun hn=>h.2 hn.1) (fun hn=>h.1 hn.1)

theorem LocalShiftShape.index_eq {f g : M → ℝ} {ε : ℝ} {x : M}
    (h : LocalShiftShape (I:=I) f g ε x) (hc : IsCriticalPointAt I f x) :
    morseIndex I g x = morseIndex I f x := by
  rcases h with h | h | h
  · exact MonotoneShift.morseIndex_congr_nhds h
  · exact (MonotoneShift.morseIndex_congr_nhds h).trans (index_add_const f ε x)
  · exact (h.1 hc).elim

/-- Native MorseStrip preservation uses actual germ control and strip control, not Boundaryless. -/
theorem morseStrip_of_localShiftShape {f g : M → ℝ} {a b ε : ℝ}
    (hf : MorseStrip I f a b) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (hm : ModifiedWithin f a b g) (hl : ∀x, LocalShiftShape (I:=I) f g ε x) :
    MorseStrip I g a b := by
  refine ⟨hg,hf.lt,?_,?_,?_⟩
  · rw [hm.preimage_Icc]; exact hf.compact
  · intro x hx hc
    have hx' : f x=a ∨ f x=b := by
      rcases hx with h|h
      · left
        have : x∈g ⁻¹' {a} := h
        rwa [hm.preimage_singleton_left] at this
      · right
        have : x∈g ⁻¹' {b} := h
        rwa [hm.preimage_singleton_right] at this
    exact hf.regular x hx' ((hl x).critical_iff hf.smooth |>.mp hc)
  · intro x hx hc
    have hx' : f x∈Ioo a b := by
      have : x∈g ⁻¹' Ioo a b := hx
      rwa [hm.preimage_Ioo] at this
    exact ((hl x).nondegenerate_iff hf.smooth).mpr
      (hf.nondegenerate x hx' ((hl x).critical_iff hf.smooth |>.mp hc))

end Poincare4D.ActualNativeCriticalValueShift
