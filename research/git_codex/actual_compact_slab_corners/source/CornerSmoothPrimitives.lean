import SlabQuarterCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners

/-- Canonical nonnegative half-line map. Its smoothness is only asserted
on a genuine nonnegative domain, using the existing corner-model inverse. -/
def halfLineOfReal (t : ℝ) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm (t • EuclideanSpace.single 0 1)

theorem halfLineOfReal_readout {t : ℝ} (ht : 0≤t) : (halfLineOfReal t).val 0=t := by
  simp [halfLineOfReal,modelWithCornersEuclideanHalfSpace_symm_apply,max_eq_left ht]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffOn_halfLineOfReal {f : M→ℝ} {s : Set M}
    (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f s) (hn : ∀x∈s,0≤f x) :
    ContMDiffOn I (𝓡∂ 1) ∞ (fun x => halfLineOfReal (f x)) s := by
  have hv : ContMDiffOn I 𝓘(ℝ,EuclideanSpace ℝ (Fin 1)) ∞
      (fun x => f x • EuclideanSpace.single (0:Fin 1) (1:ℝ)) s := hf.smul contMDiffOn_const
  apply (𝓡∂ 1).contMDiffOn_symm.comp hv
  intro x hx
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0≤(f x • EuclideanSpace.single (0:Fin 1) (1:ℝ)) 0
  simpa only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul,ite_true,mul_one] using hn x hx

theorem halfLineVal_smooth : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
    (fun u : EuclideanHalfSpace 1 => u.val 0) := by
  exact (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 1 => ℝ) 0).contMDiff.comp
    (𝓡∂ 1).contMDiff

theorem corner_first_normal_smooth : ContMDiff cornerModel5 𝓘(ℝ,ℝ) ∞
    (fun u : Corner5 => u.1.val 0) := by
  have hv := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))).contMDiff.comp (cornerModel5.contMDiff (n:=∞))
  exact (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 1 => ℝ) 0).contMDiff.comp hv

theorem corner_last_normal_smooth : ContMDiff cornerModel5 𝓘(ℝ,ℝ) ∞
    (fun u : Corner5 => u.2.2.val 0) := by
  have hv := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))).contMDiff.comp (cornerModel5.contMDiff (n:=∞))
  have hd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 1))).contMDiff.comp hv
  exact (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 1 => ℝ) 0).contMDiff.comp hd

theorem corner_foot_smooth : ContMDiff cornerModel5 (𝓡 3) ∞
    (fun u : Corner5 => u.2.1) := by
  have hv := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))).contMDiff.comp (cornerModel5.contMDiff (n:=∞))
  exact (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 1))).contMDiff.comp hv

def cornerOfCoordinates (h : ℝ) (z : EuclideanSpace ℝ (Fin 3)) (d : ℝ) : Corner5 :=
  cornerModel5.symm (h • EuclideanSpace.single 0 1,(z,d • EuclideanSpace.single 0 1))

theorem contMDiffOn_cornerOfCoordinates {h d : M→ℝ} {z : M→EuclideanSpace ℝ (Fin 3)}
    {s : Set M} (hh : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ h s)
    (hz : ContMDiffOn I (𝓡 3) ∞ z s) (hd : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ d s)
    (hn : ∀x∈s,0≤h x) (dn : ∀x∈s,0≤d x) :
    ContMDiffOn I cornerModel5 ∞ (fun x => cornerOfCoordinates (h x) (z x) (d x)) s := by
  have hv : ContMDiffOn I 𝓘(ℝ,CornerVector5) ∞
      (fun x => (h x • EuclideanSpace.single (0:Fin 1) (1:ℝ),
        (z x,d x • EuclideanSpace.single (0:Fin 1) (1:ℝ)))) s :=
    (hh.smul contMDiffOn_const).prodMk_space (hz.prodMk_space (hd.smul contMDiffOn_const))
  apply cornerModel5.contMDiffOn_symm.comp hv
  intro x hx
  have hh0 : 0≤(h x • EuclideanSpace.single (0:Fin 1) (1:ℝ)) 0 := by
    simpa only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul,ite_true,mul_one] using hn x hx
  have hd0 : 0≤(d x • EuclideanSpace.single (0:Fin 1) (1:ℝ)) 0 := by
    simpa only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul,ite_true,mul_one] using dn x hx
  exact ⟨(⟨_,hh0⟩,(z x,⟨_,hd0⟩)),rfl⟩

end Poincare4D.ActualCompactSlabCorners
