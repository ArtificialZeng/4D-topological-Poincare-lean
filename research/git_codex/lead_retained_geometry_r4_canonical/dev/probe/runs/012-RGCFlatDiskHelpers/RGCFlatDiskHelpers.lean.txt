import FlatCellStar
import ActualBetaDecomposition

/-!
# T3 Helper: Elementary Flat-Disk & Open-Ball Embeddings in `ℝ⁴ ≃ₜ ℂ × ℂ`

Provides `isOpenEmbedding_of_comp_embedding`, `e4ToCC`, `squashE4`, `affineCC`, and
`planeEmb : Disk → E4` with `range planeEmb = BingShrinking.plane ∩ closedBall 0 1`,
used by `RGCActualBetaWitness` to construct pairwise disjoint flat 2-disks inside
`(ActualStableStage.definingData T hT).Retained`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology

namespace Poincare4D.ActualBetaDesignR4
open BingShrinking (E4 plane)

lemma isOpenEmbedding_of_comp_embedding {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A → B} {g : B → C}
    (hg : IsEmbedding g) (hcomp : IsOpenEmbedding (g ∘ f)) : IsOpenEmbedding f := by
  refine ⟨hg.of_comp_iff.mp hcomp.isEmbedding, ?_⟩
  have hr : range f = g ⁻¹' range (g ∘ f) := by
    ext b; constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, hg.injective ha⟩
  rw [hr]
  exact hcomp.isOpen_range.preimage hg.continuous

def e4ToCC : E4 ≃ₜ ℂ × ℂ where
  toFun v := ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I, (v 2 : ℂ) + (v 3 : ℂ) * Complex.I)
  invFun z := (EuclideanSpace.equiv (Fin 4) ℝ).symm ![z.1.re, z.1.im, z.2.re, z.2.im]
  left_inv v := by
    ext i; fin_cases i <;> simp [EuclideanSpace.equiv]
  right_inv z := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [EuclideanSpace.equiv]
  continuous_toFun := by
    have h0 : Continuous (fun v : E4 => v 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have h1 : Continuous (fun v : E4 => v 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have h2 : Continuous (fun v : E4 => v 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have h3 : Continuous (fun v : E4 => v 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    exact ((Complex.continuous_ofReal.comp h0).add
      ((Complex.continuous_ofReal.comp h1).mul continuous_const)).prodMk
      ((Complex.continuous_ofReal.comp h2).add
      ((Complex.continuous_ofReal.comp h3).mul continuous_const))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_snd

lemma e4ToCC_norm_fst_le (v : E4) : ‖(e4ToCC v).1‖ ≤ ‖v‖ := by
  have h1 : ‖(e4ToCC v).1‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [e4ToCC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]
  have h2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (e4ToCC v).1, norm_nonneg v, sq_nonneg (v 2), sq_nonneg (v 3)]

lemma e4ToCC_norm_snd_le (v : E4) : ‖(e4ToCC v).2‖ ≤ ‖v‖ := by
  have h1 : ‖(e4ToCC v).2‖ ^ 2 = (v 2) ^ 2 + (v 3) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [e4ToCC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]
  have h2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (e4ToCC v).2, norm_nonneg v, sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma squashE4_mem (v : E4) : (1 / (1 + ‖v‖)) • v ∈ ball (0 : E4) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_lt_iff₀ (by positivity)]
  linarith

def squashE4 : E4 ≃ₜ ball (0 : E4) 1 where
  toFun v := ⟨(1 / (1 + ‖v‖)) • v, squashE4_mem v⟩
  invFun y := (1 / (1 - ‖y.val‖)) • y.val
  left_inv v := by
    have hp : (0 : ℝ) < 1 + ‖v‖ := by positivity
    have hn : ‖(1 / (1 + ‖v‖)) • v‖ = ‖v‖ / (1 + ‖v‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    change (1 / (1 - ‖(1 / (1 + ‖v‖)) • v‖)) • (1 / (1 + ‖v‖)) • v = v
    rw [hn, smul_smul]
    have hcoeff : (1 / (1 - ‖v‖ / (1 + ‖v‖))) * (1 / (1 + ‖v‖)) = 1 := by
      field_simp [hp.ne']; ring
    rw [hcoeff, one_smul]
  right_inv y := by
    have hlt : ‖y.val‖ < 1 := mem_ball_zero_iff.mp y.property
    have hp : (0 : ℝ) < 1 - ‖y.val‖ := sub_pos.mpr hlt
    have hn : ‖(1 / (1 - ‖y.val‖)) • y.val‖ = ‖y.val‖ / (1 - ‖y.val‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    apply Subtype.ext
    change (1 / (1 + ‖(1 / (1 - ‖y.val‖)) • y.val‖)) • (1 / (1 - ‖y.val‖)) • y.val = y.val
    rw [hn, smul_smul]
    have hcoeff : (1 / (1 + ‖y.val‖ / (1 - ‖y.val‖))) * (1 / (1 - ‖y.val‖)) = 1 := by
      field_simp [hp.ne']; ring
    rw [hcoeff, one_smul]
  continuous_toFun :=
    (show Continuous (fun v : E4 => (1 / (1 + ‖v‖)) • v) from
      (continuous_const.div (continuous_const.add continuous_norm)
        fun v => (by positivity : (1 + ‖v‖) ≠ 0)).smul continuous_id).subtype_mk squashE4_mem
  continuous_invFun :=
    (continuous_const.div (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
      fun y => (sub_pos.mpr (mem_ball_zero_iff.mp y.property)).ne').smul continuous_subtype_val

def affineCC (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ) : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun z := (c + (ρ : ℂ) * z.1, (ρ : ℂ) * z.2)
  invFun w := (((ρ⁻¹ : ℝ) : ℂ) * (w.1 - c), ((ρ⁻¹ : ℝ) : ℂ) * w.2)
  left_inv z := by
    have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    refine Prod.ext ?_ ?_ <;> simp [← mul_assoc, inv_mul_cancel₀ hne]
  right_inv w := by
    have hne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    refine Prod.ext ?_ ?_ <;> simp [← mul_assoc, mul_inv_cancel₀ hne]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def planeEmb : ActualBetaDesign.Disk → E4 :=
  fun x => (EuclideanSpace.equiv (Fin 4) ℝ).symm ![x.val 0, x.val 1, 0, 0]

lemma planeEmb_continuous : Continuous planeEmb := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  · exact continuous_const
  · exact continuous_const

lemma planeEmb_embedding : IsEmbedding planeEmb := by
  have hinj : Function.Injective planeEmb := by
    intro x y h
    apply Subtype.ext; ext i; fin_cases i
    · simpa [planeEmb, EuclideanSpace.equiv] using congrArg (fun v : E4 => v 0) h
    · simpa [planeEmb, EuclideanSpace.equiv] using congrArg (fun v : E4 => v 1) h
  exact (planeEmb_continuous.isClosedEmbedding hinj).isEmbedding

lemma planeEmb_range : range planeEmb = plane ∩ closedBall (0 : E4) 1 := by
  ext v; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨by simp [planeEmb, EuclideanSpace.equiv], by simp [planeEmb, EuclideanSpace.equiv]⟩, ?_⟩
    rw [mem_closedBall_zero_iff]
    have hx : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    have h1 : ‖planeEmb x‖ ^ 2 = ‖x.val‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [planeEmb, EuclideanSpace.equiv, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (planeEmb x), norm_nonneg x.val]
  · rintro ⟨⟨h2, h3⟩, hnorm⟩
    let x0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 0, v 1]
    have hx : x0 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff]
      have hv : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hnorm
      have h1 : ‖x0‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [x0, h2, h3, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg x0, norm_nonneg v]
    refine ⟨⟨x0, hx⟩, ?_⟩
    ext i; fin_cases i <;> simp [planeEmb, x0, EuclideanSpace.equiv, h2, h3]

end Poincare4D.ActualBetaDesignR4
