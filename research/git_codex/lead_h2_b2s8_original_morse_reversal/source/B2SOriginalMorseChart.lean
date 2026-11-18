import B2SOriginalMorseBlocks
import B2SOriginalMorseScalars
import DifferentialGeometry.Topology.Manifold.InteriorChart

noncomputable section
open Set Function Metric
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ (Fin 5 → ℝ) H} {f : M → ℝ} {p : M}

/-- The old smooth ball chart already certifies that its center is a manifold
interior point, including when the ambient model has boundary. -/
theorem originalMorseChart_interior (d : MorseNormalChart I f p) : I.IsInteriorPoint p := by
  let e := d.χ.restrOpen (ball 0 d.R') isOpen_ball
  have hs : e.source = ball 0 d.R' :=
    (d.χ.restrOpen_source _ isOpen_ball).trans (inter_eq_right.mpr d.hball)
  have ht : e.target = d.χ '' ball 0 d.R' := by
    rw [← e.image_source_eq_target, hs]
    rfl
  let c : PartialDiffeomorph 𝓘(ℝ,Fin 5 → ℝ) I (Fin 5 → ℝ) M ∞ :=
    ⟨e.toPartialEquiv,e.open_source,e.open_target,
      by change ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) I ∞ d.χ e.source; rw [hs]; exact d.hχ,
      by change ContMDiffOn I 𝓘(ℝ,Fin 5 → ℝ) ∞ d.χ.symm e.target; rw [ht]; exact d.hχsymm⟩
  have hz : (0 : Fin 5 → ℝ) ∈ c.source := by
    change (0 : Fin 5 → ℝ) ∈ e.source
    rw [hs]
    exact d.zero_mem_ball
  have hi := DifferentialGeometry.Manifold.isInteriorPoint_of_model_partialDiffeomorph
    I ∞ c (by simp) hz
  change I.IsInteriorPoint (d.χ 0) at hi
  rwa [d.hχ0] at hi

private theorem reversedCoordinates_image_ball (k : ℕ) (R : ℝ) :
    reversedCoordinates k '' ball 0 R = ball 0 R := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp hx)
  · intro hy
    let e := reversedCoordinates k
    refine ⟨e.symm y,mem_ball_zero_iff.mpr ?_,e.apply_symm_apply y⟩
    have hnorm := norm_reversedCoordinates k (e.symm y)
    change ‖e (e.symm y)‖ = ‖e.symm y‖ at hnorm
    rw [e.apply_symm_apply] at hnorm
    exact hnorm ▸ mem_ball_zero_iff.mp hy

/-- The actual old normal chart after the literal block permutation. All three
radii, the source model and the physical center are retained. -/
def reflectedMorseNormalChart (d : MorseNormalChart I f p)
    (hindex : morseIndex I (reflectedHeight f) p = 5-d.k) :
    MorseNormalChart I (reflectedHeight f) p where
  k := 5-d.k
  hk := by omega
  hkidx := hindex
  χ := (reversedCoordinates d.k).toHomeomorph.transOpenPartialHomeomorph d.χ
  R := d.R
  R' := d.R'
  r₀ := d.r₀
  hr₀ := d.hr₀
  hr₀R := d.hr₀R
  hRR' := d.hRR'
  hχ0 := by
    change d.χ (reversedCoordinates d.k 0) = p
    simpa only [map_zero] using d.hχ0
  hball := by
    intro y hy
    change reversedCoordinates d.k y ∈ d.χ.source
    exact d.hball (mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp hy))
  hsrc y hy := by
    change reversedCoordinates d.k y ∈ d.χ.source
    exact d.hsrc _ (by simpa using hy)
  hnorm y hy := by
    change 1 - f (d.χ (reversedCoordinates d.k y)) = _
    rw [d.hnorm _ (by simpa using hy)]
    exact morseNormalForm_reversedCoordinates d.hk (f p) y
  hχ := by
    change ContMDiffOn 𝓘(ℝ,Fin 5 → ℝ) I ∞
      (d.χ ∘ reversedCoordinates d.k) (ball 0 d.R')
    refine d.hχ.comp (reversedCoordinates d.k).contDiff.contMDiff.contMDiffOn ?_
    intro y hy
    exact mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp hy)
  hχsymm := by
    change ContMDiffOn I 𝓘(ℝ,Fin 5 → ℝ) ∞
      ((reversedCoordinates d.k).symm ∘ d.χ.symm)
      ((d.χ ∘ reversedCoordinates d.k) '' ball 0 d.R')
    rw [image_comp, reversedCoordinates_image_ball]
    exact (reversedCoordinates d.k).symm.contDiff.contMDiff.comp_contMDiffOn d.hχsymm

/-- The reversed field obeys the frozen normalized model equation in the
reflected chart, via the chain rule for the actual inverse and the signed
coordinate identity for the original model field. -/
theorem reflectedMorseNormalChart_model (d : MorseNormalChart I f p)
    (hindex : morseIndex I (reflectedHeight f) p = 5-d.k)
    (V : (x : M) → TangentSpace I x)
    (hV : ∀ y, ‖y‖ < d.r₀ →
      mfderiv I 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y) (V (d.χ y)) =
        ModelField.modelField d.k d.r₀ y)
    (y : Fin 5 → ℝ) (hy : ‖y‖ < d.r₀) :
    let d' := reflectedMorseNormalChart d hindex
    mfderiv I 𝓘(ℝ,Fin 5 → ℝ) d'.χ.symm (d'.χ y) (-V (d'.χ y)) =
      ModelField.modelField d'.k d'.r₀ y := by
  let e := reversedCoordinates d.k
  let z := d.χ (e y)
  have hsmall : ‖e y‖ < d.r₀ := by simpa [e] using hy
  have hr : d.r₀ < d.R' := by linarith [d.hr₀, d.hr₀R, d.hRR']
  have hz : z ∈ d.χ '' ball 0 d.R' :=
    ⟨e y,mem_ball_zero_iff.mpr (hsmall.trans hr),rfl⟩
  have hd := (d.hχsymm.contMDiffAt (d.isOpen_image_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hes : ContMDiff 𝓘(ℝ,Fin 5 → ℝ) 𝓘(ℝ,Fin 5 → ℝ) ∞ e.symm :=
    e.symm.contDiff.contMDiff
  have he := hes.mdifferentiableAt (x := d.χ.symm z) (by simp)
  have hchain :
      mfderiv I 𝓘(ℝ,Fin 5 → ℝ) (e.symm ∘ d.χ.symm) z =
        e.symm.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm z) := by
    rw [mfderiv_comp z he hd,mfderiv_eq_fderiv,e.symm.fderiv]
    rfl
  change mfderiv I 𝓘(ℝ,Fin 5 → ℝ) (e.symm ∘ d.χ.symm) z (-V z) =
    ModelField.modelField (5-d.k) d.r₀ y
  rw [hchain]
  apply e.injective
  let A : TangentSpace I z →L[ℝ] (Fin 5 → ℝ) := mfderiv I 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm z
  change e (e.symm (A (-V z))) = _
  have hA : A (V z) = ModelField.modelField d.k d.r₀ (e y) := hV (e y) hsmall
  rw [e.apply_symm_apply,map_neg,hA]
  exact (modelField_reversedCoordinates d.hk d.r₀ y).symm

end Poincare4D.B2S
