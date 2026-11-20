import B4AStatements
import Poincare4D.CircleGeneratorIndex
import Poincare4D.FiniteOuterTorusTwist
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# LEAD-R16-AGY-B4B, module 8: compiled boundary-dome obstruction to the un-repaired target

Certifies why `MovedCoresOffBoundary` cannot be dropped from `geometricDualNegligibleTarget`:
any `M : MovedCores E` realizing `BoundaryDomeData M` fails `M.Negligible`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design
open Poincare4D.TwoKinkFundamentalGroup
open DifferentialGeometry.Topology (loopCircle fundamentalGroupUnitAddCircleEquivInt)

private theorem domeHeight_nonneg (u : ℂ) : 0 ≤ domeHeight u := by
  unfold domeHeight; split_ifs; exact (Real.exp_pos _).le; exact le_rfl

private theorem exp_neg_one_bounds : (36 / 100 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 37 / 100 := by
  have h1 := Real.exp_one_gt_d9; have h2 := Real.exp_one_lt_d9; have hp := Real.exp_pos 1
  rw [Real.exp_neg, ← one_div]
  exact ⟨(lt_div_iff₀ hp).mpr (by nlinarith), (div_lt_iff₀ hp).mpr (by nlinarith)⟩

private theorem domeHeight_le_exp_neg_one (u : ℂ) : domeHeight u ≤ Real.exp (-1) := by
  unfold domeHeight; split_ifs with h
  · apply Real.exp_le_exp.mpr
    have h1 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have h3 : (1 : ℝ) ≤ 1 / (1 - ‖u‖ ^ 2) := (one_le_div h1).mpr (by nlinarith [norm_nonneg u])
    rw [neg_div]; linarith
  · exact (Real.exp_pos _).le

private theorem continuous_domeHeight : Continuous domeHeight := by
  rw [continuous_iff_continuousAt]; intro u₀
  rcases lt_trichotomy ‖u₀‖ 1 with hlt | heq | hgt
  · have hcongr : domeHeight =ᶠ[𝓝 u₀] fun u => Real.exp (-1 / (1 - ‖u‖ ^ 2)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
        (fun _ hu => ite_eq_left hu)
    refine ContinuousAt.congr ?_ hcongr.symm
    fun_prop (disch := exact (by nlinarith [norm_nonneg u₀] : 1 - ‖u₀‖ ^ 2 ≠ 0))
  · rw [Metric.continuousAt_iff]; intro ε hε
    have hval : domeHeight u₀ = 0 := ite_eq_right (by linarith)
    let M : ℝ := max 1 (-Real.log ε + 1); have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM : Real.exp (-M) < ε :=
      (Real.exp_lt_exp.mpr (by have := le_max_right (1 : ℝ) (-Real.log ε + 1); linarith)).trans_eq (Real.exp_log hε)
    let δ := 1 / (2 * M + 2); refine ⟨δ, by positivity, fun u hu => ?_⟩
    rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (domeHeight_nonneg u)]
    by_cases hu1 : ‖u‖ < 1
    · rw [domeHeight, ite_eq_left hu1]
      have hdist : 1 - ‖u‖ < δ := by
        have htr := abs_norm_sub_norm_le u u₀; rw [heq] at htr
        linarith [(abs_le.mp htr).1, (by simpa [dist_eq_norm] using hu : ‖u - u₀‖ < δ)]
      have hsq : 1 - ‖u‖ ^ 2 < 2 * δ := by nlinarith [norm_nonneg u]
      have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      have h2δ : 2 * δ ≤ 1 / M := by
        rw [le_div_iff₀ hMpos]; dsimp [δ]
        have hmul : 2 * (1 / (2 * M + 2)) * M = (2 * M) / (2 * M + 2) := by ring
        rw [hmul, div_le_iff₀ (by linarith : 0 < 2 * M + 2)]; linarith
      have hinv : M < 1 / (1 - ‖u‖ ^ 2) := (lt_div_iff₀ hpos).mpr
        ((mul_lt_mul_of_pos_left hsq hMpos).trans_le ((mul_le_mul_of_nonneg_left h2δ hMpos.le).trans_eq
          (mul_one_div_cancel hMpos.ne')))
      exact (Real.exp_lt_exp.mpr (by rw [neg_div]; linarith)).trans hM
    · rw [domeHeight, ite_eq_right hu1]; exact hε
  · have hcongr : domeHeight =ᶠ[𝓝 u₀] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
        (fun _ hu => ite_eq_right (not_lt.mpr hu.le))
    exact continuousAt_const.congr hcongr.symm

private def rampChi (r : ℝ) : ℝ := max 0 (min 1 (2 * (r - 1)))
private def blendBeta (p : (ℂ × ℝ) × ℝ) : ℝ :=
  max 0 (min 1 (max (2 * (‖p.1.1‖ - 3 / 2)) (max (2 * (|p.1.2| - 1 / 2)) (2 * (p.2 - 1 / 2)))))
private def domeTheta (p : (ℂ × ℝ) × ℝ) : ℂ :=
  ((p.2 + rampChi ‖p.1.1‖ - domeHeight p.1.1 : ℝ) : ℂ) + (p.1.2 : ℂ) * Complex.I
private def boxDetector (p : (ℂ × ℝ) × ℝ) : ℂ :=
  ((1 - blendBeta p : ℝ) : ℂ) * domeTheta p + ((blendBeta p : ℝ) : ℂ)

private theorem continuous_boxDetector : Continuous boxDetector := by
  have hc1 : Continuous rampChi := by unfold rampChi; fun_prop
  have hc2 : Continuous blendBeta := by unfold blendBeta; fun_prop
  have hc3 : Continuous domeTheta :=
    (Complex.continuous_ofReal.comp ((continuous_snd.add (hc1.comp (continuous_norm.comp
      (continuous_fst.comp continuous_fst)))).sub (continuous_domeHeight.comp
      (continuous_fst.comp continuous_fst)))).add
    ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul continuous_const)
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub hc2)).mul hc3).add
    (Complex.continuous_ofReal.comp hc2)

private theorem boxDetector_ne_zero {Q : LevelTree} {E : Row3Geometry Q} {M : MovedCores E}
    (D : BoundaryDomeData M) (p : ↥halfBox) (hp : (D.chart p).val ∉ M.spine) :
    boxDetector p.val ≠ 0 := by
  have hβ0 : 0 ≤ blendBeta p.val := le_max_left _ _
  have hβ1 : blendBeta p.val ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hχ0 : 0 ≤ rampChi ‖p.val.1.1‖ := le_max_left _ _
  have hθ_re : (domeTheta p.val).re = p.val.2 + rampChi ‖p.val.1.1‖ - domeHeight p.val.1.1 := by simp [domeTheta]
  have hθ_im : (domeTheta p.val).im = p.val.1.2 := by simp [domeTheta]
  have hθ_ne : domeTheta p.val ≠ 0 := by
    intro h0
    have him : p.val.1.2 = 0 := by rw [← hθ_im, h0]; simp
    have hre : p.val.2 + rampChi ‖p.val.1.1‖ - domeHeight p.val.1.1 = 0 := by rw [← hθ_re, h0]; simp
    by_cases hu : ‖p.val.1.1‖ ≤ 3 / 2
    · apply hp; rw [D.spine_eq p hu]; refine ⟨him, ?_⟩
      by_cases hu1 : ‖p.val.1.1‖ < 1
      · have hχ : rampChi ‖p.val.1.1‖ = 0 := by unfold rampChi; exact max_eq_left ((min_le_right _ _).trans (by linarith))
        linarith
      · have hd : domeHeight p.val.1.1 = 0 := ite_eq_right hu1; linarith [p.2.2.2.1]
    · have hχ : rampChi ‖p.val.1.1‖ = 1 := by unfold rampChi; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hd : domeHeight p.val.1.1 = 0 := ite_eq_right (by linarith); linarith [p.2.2.2.1]
  by_cases hβz : blendBeta p.val = 0
  · rw [boxDetector, hβz]; simp [hθ_ne]
  · by_cases hβo : blendBeta p.val = 1
    · rw [boxDetector, hβo]; simp
    · have hβpos : 0 < blendBeta p.val := lt_of_le_of_ne hβ0 (Ne.symm hβz)
      have hβlt : blendBeta p.val < 1 := lt_of_le_of_ne hβ1 hβo
      have hmax : 0 < max (2 * (‖p.val.1.1‖ - 3 / 2)) (max (2 * (|p.val.1.2| - 1 / 2)) (2 * (p.val.2 - 1 / 2))) := by
        by_contra hle; push Not at hle
        exact hβz (by unfold blendBeta; exact max_eq_left ((min_le_right _ _).trans hle))
      intro h0
      have him0 : (boxDetector p.val).im = 0 := by rw [h0]; simp
      have hre0 : (boxDetector p.val).re = 0 := by rw [h0]; simp
      simp only [boxDetector, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, hθ_im] at him0
      have hz0 : p.val.1.2 = 0 := (mul_eq_zero.mp him0).resolve_left (by linarith)
      simp only [boxDetector, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hθ_re] at hre0
      have hθpos : 0 < p.val.2 + rampChi ‖p.val.1.1‖ - domeHeight p.val.1.1 := by
        rcases lt_max_iff.mp hmax with h1 | h23
        · have hχ : rampChi ‖p.val.1.1‖ = 1 := by unfold rampChi; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          have hd : domeHeight p.val.1.1 = 0 := ite_eq_right (by linarith); linarith [p.2.2.2.1]
        · rcases lt_max_iff.mp h23 with h2 | h3
          · rw [hz0, abs_zero] at h2; linarith
          · linarith [domeHeight_le_exp_neg_one p.val.1.1, exp_neg_one_bounds.2]
      nlinarith

private theorem boxDetector_boundary (p : ↥halfBox)
    (hb : ¬ (‖p.val.1.1‖ < 2 ∧ |p.val.1.2| < 1 ∧ p.val.2 < 1)) : boxDetector p.val = 1 := by
  have h1 : 1 ≤ max (2 * (‖p.val.1.1‖ - 3 / 2)) (max (2 * (|p.val.1.2| - 1 / 2)) (2 * (p.val.2 - 1 / 2))) := by
    by_contra hlt; push Not at hlt
    exact hb ⟨by linarith [(max_lt_iff.mp hlt).1],
      by linarith [(max_lt_iff.mp (max_lt_iff.mp hlt).2).1],
      by linarith [(max_lt_iff.mp (max_lt_iff.mp hlt).2).2]⟩
  rw [boxDetector, (show blendBeta p.val = 1 by unfold blendBeta; rw [min_eq_left h1, max_eq_right zero_le_one])]
  simp

private theorem halfBox_eq : halfBox = (closedBall (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨⟨u, z⟩, w⟩
  simp only [halfBox, mem_prod, mem_closedBall_zero_iff, mem_Icc, abs_le, mem_ofPred_eq]
  tauto

private def normToCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

/-- **Compiled obstruction:** any `M : MovedCores E` admitting a boundary dome fails `M.Negligible`. -/
theorem not_negligible_of_boundaryDome {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (D : BoundaryDomeData M) : ¬ M.Negligible := by
  intro ⟨_, hbij⟩
  let toComp : C(↥M.spineᶜ, Complement Q) := complInclusion M.spine_sub
  let A : Set ↥M.spineᶜ := toComp ⁻¹' range D.chart
  let innerBox : Set ↥halfBox := {p | ‖p.val.1.1‖ < 2 ∧ |p.val.1.2| < 1 ∧ p.val.2 < 1}
  let B : Set ↥M.spineᶜ := toComp ⁻¹' (D.chart '' innerBox)ᶜ
  have hcomp_hb : IsCompact halfBox := by
    rw [halfBox_eq]; exact ((isCompact_closedBall (0 : ℂ) 2).prod isCompact_Icc).prod isCompact_Icc
  have : CompactSpace ↥halfBox := isCompact_iff_compactSpace.mp hcomp_hb
  have hAcl : IsClosed A := (isCompact_range D.chart.continuous).isClosed.preimage toComp.continuous
  have hBcl : IsClosed B := D.open_inner.isClosed_compl.preimage toComp.continuous
  have hcov : A ∪ B = univ := eq_univ_of_forall fun x => by
    by_cases h : toComp x ∈ D.chart '' innerBox
    · left; obtain ⟨p, _, hp⟩ := h; exact ⟨p, hp⟩
    · right; exact h
  let e := D.embedding.toHomeomorph
  let fA : C(↥A, ℂ) := ⟨fun x => boxDetector (e.symm ⟨toComp x.val, x.2⟩).val,
    continuous_boxDetector.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp ((toComp.continuous.comp continuous_subtype_val).subtype_mk _)))⟩
  have hAB : ∀ (x : ↥M.spineᶜ) (hA : x ∈ A), x ∈ B → fA ⟨x, hA⟩ = 1 := fun x hA hB =>
    boxDetector_boundary _ fun hin =>
      hB ⟨e.symm ⟨toComp x, hA⟩, hin, congrArg Subtype.val (e.apply_symm_apply ⟨toComp x, hA⟩)⟩
  let Ffun : ↥M.spineᶜ → ℂ := fun x => by
    classical exact if h : x ∈ A then fA ⟨x, h⟩ else 1
  have hF_A : ∀ (x : ↥M.spineᶜ) (p : ↥halfBox), toComp x = D.chart p → Ffun x = boxDetector p.val := by
    intro x p hp
    have hA : x ∈ A := ⟨p, hp.symm⟩
    have h1 : Ffun x = fA ⟨x, hA⟩ := by simp [Ffun, hA]
    rw [h1]; change boxDetector (e.symm ⟨toComp x, hA⟩).val = boxDetector p.val; congr 1
    exact congrArg Subtype.val (D.embedding.injective
      ((congrArg Subtype.val (e.apply_symm_apply ⟨toComp x, hA⟩)).trans hp))
  have hF_B : ∀ x ∈ B, Ffun x = 1 := fun x hxB => by
    by_cases hA : x ∈ A
    · have : Ffun x = fA ⟨x, hA⟩ := by simp [Ffun, hA]
      rw [this, hAB x hA hxB]
    · simp [Ffun, hA]
  have hF_cont : Continuous Ffun := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hF_B) hAcl hBcl
    rw [continuousOn_iff_continuous_domRestrict]
    exact fA.continuous.congr fun x => (by simp [Ffun, x.property] : fA x = Ffun x.val)
  let F : C(↥M.spineᶜ, ℂ) := ⟨Ffun, hF_cont⟩
  have hF_ne : ∀ x : ↥M.spineᶜ, F x ≠ 0 := by
    intro x; change Ffun x ≠ 0
    rcases eq_univ_iff_forall.mp hcov x with ⟨p, hp⟩ | hB
    · rw [hF_A x p hp.symm]; exact boxDetector_ne_zero D p (by rw [← hp.symm]; exact x.property)
    · rw [hF_B x hB]; exact one_ne_zero
  let det : C(↥M.spineᶜ, loopCircle) :=
    (⟨FiniteOuterTorusTwist.phaseCoordinate.symm, FiniteOuterTorusTwist.phaseCoordinate.symm.continuous⟩ :
        C(Circle, loopCircle)).comp
      ⟨fun x => normToCircle (F x) (hF_ne x),
        (F.continuous.div (Complex.continuous_ofReal.comp F.continuous.norm)
          (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hF_ne x)))).subtype_mk _⟩
  let h₀ := Real.exp (-1); let ρ : ℝ := 1 / 10
  have hρ_eq : ρ = 1 / 10 := rfl
  have hh₀_eq : h₀ = Real.exp (-1) := rfl
  have h0_eq : domeHeight 0 = h₀ := by unfold domeHeight; simp [h₀]
  have hbox_pt : ∀ t : I,
      (((0 : ℂ), ρ * Real.sin (2 * Real.pi * t)), h₀ + ρ * Real.cos (2 * Real.pi * t)) ∈ halfBox := fun t => by
    have hs := Real.abs_sin_le_one (2 * Real.pi * (t : ℝ))
    have hcs := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (t : ℝ)))
    refine ⟨by norm_num, ?_,
      by rw [hh₀_eq, hρ_eq]; linarith [exp_neg_one_bounds.1],
      by rw [hh₀_eq, hρ_eq]; linarith [exp_neg_one_bounds.2]⟩
    rw [abs_mul, hρ_eq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; nlinarith
  let γ_box : C(I, ↥halfBox) :=
    ⟨fun t => ⟨(((0 : ℂ), ρ * Real.sin (2 * Real.pi * t)), h₀ + ρ * Real.cos (2 * Real.pi * t)), hbox_pt t⟩, by fun_prop⟩
  have hγ_off : ∀ t : I, (D.chart (γ_box t)).val ∉ M.spine := fun t => by
    rw [D.spine_eq (γ_box t) (by norm_num [γ_box])]; rintro ⟨hs, hc⟩
    change ρ * Real.sin (2 * Real.pi * (t : ℝ)) = 0 at hs
    change h₀ + ρ * Real.cos (2 * Real.pi * (t : ℝ)) = domeHeight 0 at hc
    have h1 : Real.sin (2 * Real.pi * (t : ℝ)) = 0 := by rw [hρ_eq] at hs; linarith
    have h2 : Real.cos (2 * Real.pi * (t : ℝ)) = 0 := by rw [h0_eq, hρ_eq] at hc; linarith
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ)); rw [h1, h2] at hsq; norm_num at hsq
  have hγ_end : γ_box 1 = γ_box 0 := Subtype.ext (by simp [γ_box, Real.sin_two_pi, Real.cos_two_pi])
  let x₀ : ↥M.spineᶜ := ⟨(D.chart (γ_box 0)).val, hγ_off 0⟩
  let γ : Path x₀ x₀ :=
    { toFun := fun t => ⟨(D.chart (γ_box t)).val, hγ_off t⟩
      continuous_toFun := (continuous_subtype_val.comp (D.chart.continuous.comp γ_box.continuous)).subtype_mk _
      source' := rfl, target' := Subtype.ext (congrArg (fun p => (D.chart p).val) hγ_end) }
  have hconv : Convex ℝ halfBox := by
    rw [halfBox_eq]; exact ((convex_closedBall (0 : ℂ) 2).prod (convex_Icc (-1 : ℝ) 1)).prod (convex_Icc (0 : ℝ) 1)
  have : ContractibleSpace ↥halfBox := hconv.contractibleSpace ⟨(γ_box 0).val, (γ_box 0).property⟩
  let γ_b : Path (γ_box 0) (γ_box 0) := { toContinuousMap := γ_box, source' := rfl, target' := hγ_end }
  have hnull_comp : (γ.map toComp.continuous).Homotopic (Path.refl (toComp x₀)) :=
    (SimplyConnectedSpace.paths_homotopic γ_b (Path.refl (γ_box 0))).map D.chart
  have hγ_null : γ.Homotopic (Path.refl x₀) := by
    have hmap : FundamentalGroup.map toComp x₀ (FundamentalGroup.fromPath ⟦γ⟧) = 1 :=
      congrArg FundamentalGroup.fromPath (Quotient.sound hnull_comp)
    exact Quotient.exact (congrArg FundamentalGroup.toPath ((hbij x₀).1 (hmap.trans (map_one _).symm)))
  have hdet_eq : ∀ t : I, det (γ t) = standardCircleLoop t := fun t => by
    have hF : F (γ t) = (ρ : ℂ) * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) := by
      change Ffun (γ t) = _
      rw [hF_A (γ t) (γ_box t) (Subtype.ext rfl)]
      have hβ : blendBeta (γ_box t).val = 0 := by
        change max 0 (min 1 (max (2 * (‖(0 : ℂ)‖ - 3 / 2))
          (max (2 * (|ρ * Real.sin (2 * Real.pi * (t : ℝ))| - 1 / 2))
            (2 * ((h₀ + ρ * Real.cos (2 * Real.pi * (t : ℝ))) - 1 / 2))))) = 0
        have hs := Real.abs_sin_le_one (2 * Real.pi * (t : ℝ))
        have hc := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (t : ℝ)))
        exact max_eq_left ((min_le_right _ _).trans (max_le (by norm_num) (max_le
          (by rw [abs_mul, hρ_eq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]; nlinarith)
          (by rw [hh₀_eq, hρ_eq]; linarith [exp_neg_one_bounds.2]))))
      rw [boxDetector, hβ]; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero]
      change (((h₀ + ρ * Real.cos (2 * Real.pi * (t : ℝ)) + rampChi ‖(0 : ℂ)‖ - domeHeight 0 : ℝ) : ℂ) +
        ((ρ * Real.sin (2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) = _
      rw [h0_eq, norm_zero, (show rampChi 0 = 0 by unfold rampChi; norm_num), add_zero, add_sub_cancel_left]
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hnorm : ‖F (γ t)‖ = ρ := by
      rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ ρ), Circle.norm_coe, mul_one]
    apply FiniteOuterTorusTwist.phaseCoordinate.injective
    change FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterTorusTwist.phaseCoordinate.symm
      (normToCircle (F (γ t)) (hF_ne (γ t)))) = FiniteOuterTorusTwist.phaseCoordinate (standardCircleLoop t)
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change F (γ t) / (‖F (γ t)‖ : ℂ) = (FiniteOuterTorusTwist.phaseCoordinate (standardCircleLoop t) : ℂ)
    have hdiv : F (γ t) / (‖F (γ t)‖ : ℂ) = (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) := by
      rw [hnorm, hF, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by rw [hρ_eq]; norm_num))]
    exact hdiv.trans (by
      change (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) =
        (AddCircle.homeomorphCircle one_ne_zero ((t : ℝ) : loopCircle) : ℂ)
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      exact congrArg (fun x : ℝ => (Circle.exp x : ℂ)) (by ring))
  have hdet0 : (0 : loopCircle) = det x₀ := (hdet_eq 0).symm
  have hstd_null : standardCircleLoop.Homotopic (Path.refl (0 : loopCircle)) := by
    have h1 := (hγ_null.map det).pathCast hdet0 hdet0
    rw [show ((γ.map det.continuous).cast hdet0 hdet0) = standardCircleLoop from Path.ext (funext hdet_eq),
      show ((Path.refl x₀).map det.continuous).cast hdet0 hdet0 = Path.refl 0 from Path.ext (funext fun _ => hdet0.symm)] at h1
    exact h1
  have hidx1 := standardCircleLoop_index
  have hidx0 : fundamentalGroupUnitAddCircleEquivInt (FundamentalGroup.fromPath ⟦standardCircleLoop⟧) = 1 := by
    rw [show (FundamentalGroup.fromPath ⟦standardCircleLoop⟧ : FundamentalGroup loopCircle 0) = 1 from
      congrArg FundamentalGroup.fromPath (Quotient.sound hstd_null), map_one]
  rw [hidx0] at hidx1
  exact (by decide : (1 : ℤ) ≠ 0) (Multiplicative.ofAdd.injective hidx1.symm)

end Poincare4D.Row4Design.B4A
