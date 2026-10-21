import NativeNegativeDualCoordinates
import NativeNegativeDualReference

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeNegativeDualTargets NativeNegativeDualCoordinates

section Maps
variable {X : Type*}

theorem coordinate_ball (radius : ℝ) (y : Fin 5→ℝ) :
    coordinateEquiv y∈Metric.ball 0 radius ↔ y∈Metric.ball 0 radius := by
  simp only [Metric.mem_ball,dist_zero_right,coordinateEquiv_apply,pi_norm_reverse]

theorem image_comp_coordinate (f : (Fin 5→ℝ)→X) {S : Set (Fin 5→ℝ)}
    (hS : ∀ y,coordinateEquiv y∈S ↔ y∈S) : (f ∘ coordinateEquiv) '' S=f '' S := by
  ext x
  constructor
  · rintro ⟨y,hy,hx⟩
    exact ⟨coordinateEquiv y,(hS y).mpr hy,hx⟩
  · rintro ⟨y,hy,hx⟩
    refine ⟨coordinateEquiv y,(hS y).mpr hy,?_⟩
    simpa only [Function.comp_apply,coordinateEquiv_apply,reverse_reverse] using hx

end Maps

section Charts
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ (Fin 5→ℝ) H} [IsManifold I ∞ M]
  {f : M→ℝ} {p : M}

/-- Criticality is derived from the actual supplied normal form and inverse
chart. No new original-criticality certificate is required by either Target. -/
theorem critical_of_normalChart (d : MorseNormalChart I f p) : IsCriticalPointAt I f p := by
  have hNF : ModelField.nfDeriv d.hk (0 : Fin 5→ℝ)=0 := by
    ext v
    change inner ℝ (CellAttachment.posPart d.hk 0) (CellAttachment.posPart d.hk v)-
      inner ℝ (CellAttachment.negPart d.hk 0) (CellAttachment.negPart d.hk v)=0
    have hpos : CellAttachment.posPart d.hk (0 : Fin 5→ℝ)=0 := by ext i;rfl
    have hneg : CellAttachment.negPart d.hk (0 : Fin 5→ℝ)=0 := by ext i;rfl
    simp only [hpos,hneg,inner_zero_left,sub_self]
  have hd := ModelField.hasFDerivAt_nf d.hk (f p) (0 : Fin 5→ℝ)
  rw [hNF] at hd
  have hcompF := hd.congr_of_eventuallyEq (d.comp_eventuallyEq_nf (by simpa only [morseNorm_zero] using d.R_pos))
  have hcompM : HasMFDerivAt 𝓘(ℝ,Fin 5→ℝ) 𝓘(ℝ,ℝ) (f ∘ d.χ) 0 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hcompF
  have hinv : d.χ.symm p=0 := calc
    d.χ.symm p=d.χ.symm (d.χ 0) := congrArg d.χ.symm d.hχ0.symm
    _=0 := d.χ.left_inv (d.hball d.zero_mem_ball)
  have hm : MDifferentiableAt 𝓘(ℝ,Fin 5→ℝ) 𝓘(ℝ,ℝ) (f ∘ d.χ) (d.χ.symm p) := by
    rw [hinv]
    exact hcompM.mdifferentiableAt
  have hc := mfderiv_comp p hm (d.mdifferentiableAt_symm d.p_mem_image_ball)
  rw [hinv,hcompM.mfderiv,ContinuousLinearMap.zero_comp] at hc
  have he : (f ∘ d.χ) ∘ d.χ.symm=ᶠ[𝓝 p] f := by
    filter_upwards [d.isOpen_image_ball.mem_nhds d.p_mem_image_ball] with x hx
    simp only [Function.comp_apply,d.symm_image_eq hx]
  change mfderiv I 𝓘(ℝ,ℝ) f p=0
  exact he.mfderiv_eq.symm.trans hc

/-- Actual negated-height Morse chart with the ORIGINAL images and radii. -/
def negatedChart (d : MorseNormalChart I f p) (hn : IsNondegenerateCriticalPointAt I f p) :
    MorseNormalChart I (fun x=>-f x) p where
  k := 5-d.k
  hk := Nat.sub_le 5 d.k
  hkidx := by
    rw [Poincare4D.NativeNegativeDualReference.NegDual.morseIndex_neg_eq hn,d.hkidx]
  χ := coordinateEquiv.toHomeomorph.toOpenPartialHomeomorph.trans d.χ
  R := d.R
  R' := d.R'
  r₀ := d.r₀
  hr₀ := d.hr₀
  hr₀R := d.hr₀R
  hRR' := d.hRR'
  hχ0 := by change d.χ (coordinateEquiv 0)=p;rw [map_zero,d.hχ0]
  hball := by
    intro y hy
    exact ⟨mem_univ y,d.hball ((coordinate_ball d.R' y).mpr hy)⟩
  hsrc := by
    intro y hy
    refine ⟨mem_univ y,d.hsrc (coordinateEquiv y) ?_⟩
    simpa only [coordinateEquiv_apply,morseNorm_reverse] using hy
  hnorm := by
    intro y hy
    change -f (d.χ (coordinateEquiv y))=morseNormalForm (Nat.sub_le 5 d.k) (-f p) y
    rw [d.hnorm _ (by simpa only [coordinateEquiv_apply,morseNorm_reverse] using hy),coordinateEquiv_apply]
    have hh := normalForm_reverse d.hk (f p) y
    linarith only [hh]
  hχ := by
    change ContMDiffOn 𝓘(ℝ,Fin 5→ℝ) I ∞ (d.χ ∘ coordinateEquiv) (Metric.ball 0 d.R')
    exact d.hχ.comp coordinateEquiv.contDiff.contMDiff.contMDiffOn (fun y hy=>(coordinate_ball d.R' y).mpr hy)
  hχsymm := by
    change ContMDiffOn I 𝓘(ℝ,Fin 5→ℝ) ∞ (coordinateEquiv.symm ∘ d.χ.symm)
      ((d.χ ∘ coordinateEquiv) '' Metric.ball 0 d.R')
    rw [image_comp_coordinate d.χ (coordinate_ball d.R')]
    exact coordinateEquiv.symm.contDiff.contMDiff.comp_contMDiffOn d.hχsymm

@[simp] theorem negatedChart_apply (d : MorseNormalChart I f p) (hn : IsNondegenerateCriticalPointAt I f p)
    (y : Fin 5→ℝ) : (negatedChart d hn).χ y=d.χ (reverseCoords y) := rfl

@[simp] theorem negatedChart_symm_apply (d : MorseNormalChart I f p) (hn : IsNondegenerateCriticalPointAt I f p)
    (x : M) : (negatedChart d hn).χ.symm x=reverseCoords (d.χ.symm x) := rfl

theorem negatedChart_image_ball (d : MorseNormalChart I f p) (hn : IsNondegenerateCriticalPointAt I f p)
    (radius : ℝ) : (negatedChart d hn).χ '' Metric.ball 0 radius=d.χ '' Metric.ball 0 radius :=
  image_comp_coordinate d.χ (coordinate_ball radius)

theorem negatedChart_image_morse_le (d : MorseNormalChart I f p) (hn : IsNondegenerateCriticalPointAt I f p)
    (radius : ℝ) : (negatedChart d hn).χ '' {y | morseNorm 5 y≤radius}=d.χ '' {y | morseNorm 5 y≤radius} :=
  image_comp_coordinate d.χ (fun y=>by simp only [mem_setOf_eq,coordinateEquiv_apply,morseNorm_reverse])

theorem negatedChart_image_morse_lt (d : MorseNormalChart I f p) (hn : IsNondegenerateCriticalPointAt I f p)
    (radius : ℝ) : (negatedChart d hn).χ '' {y | morseNorm 5 y<radius}=d.χ '' {y | morseNorm 5 y<radius} :=
  image_comp_coordinate d.χ (fun y=>by simp only [mem_setOf_eq,coordinateEquiv_apply,morseNorm_reverse])

end Charts
end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualCharts
