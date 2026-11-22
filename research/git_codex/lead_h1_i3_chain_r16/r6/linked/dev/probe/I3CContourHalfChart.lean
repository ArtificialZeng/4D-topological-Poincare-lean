import I3CUpperLevelExtension
import DifferentialGeometry.Topology.Manifold.OneManifold.PlaneHalfChartBCF

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

open DifferentialGeometry.Topology
private abbrev iso := Complex.orthonormalBasisOneI.repr

/-- A regular scalar and an independent coordinate induce a half chart
at a level point, with coordinate zero exactly in the boundary case. -/
theorem complex_half_chart_of_scalar_pair {Z V : Set ℂ} {p : ℂ}
    {g w : ℂ → ℝ} (hV : IsOpen V) (hp : p ∈ V)
    (hg : ContDiffOn ℝ ∞ g V) (hw : ContDiffOn ℝ ∞ w V)
    (hReg : Injective (fun v => (fderiv ℝ g p v, fderiv ℝ w p v)))
    (boundary : Prop)
    (hZ : ∀ z ∈ V, z ∈ Z ↔ g z = g p ∧ (boundary → w z ≤ w p)) :
    ∃ (B : Set ℂ) (d : HalfChart_BCF B Z), p ∈ d.O ∧
      (d.L p + d.κ = 0 ↔ boundary) := by
  classical
  let σ (x : EuclideanSpace ℝ (Fin 2)) := iso.symm x + p
  have hσ₀ : σ 0 = p := by simp [σ]
  have hσ : ContDiff ℝ ∞ σ := iso.symm.toContinuousLinearMap.contDiff.add contDiff_const
  have huσ (x : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt σ iso.symm.toContinuousLinearMap x :=
    iso.symm.toContinuousLinearMap.hasFDerivAt.add_const p
  have hσi : IsEmbedding σ :=
    (Homeomorph.addRight p).isEmbedding.comp iso.symm.toHomeomorph.isEmbedding
  have hσd (x : EuclideanSpace ℝ (Fin 2)) : Injective (fderiv ℝ σ x) := by
    rw [(huσ x).fderiv]
    exact iso.symm.injective
  have hσr : range σ = (univ : Set ℂ) ∩ univ := by
    rw [inter_self]
    exact ((Homeomorph.addRight p).surjective.comp iso.symm.surjective).range_eq
  let P := σ ⁻¹' V
  let u := fun x => g (σ x) - g p
  let v := fun x => w (σ x) - w p
  have hP : IsOpen P := hV.preimage hσ.continuous
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := by
    change σ 0 ∈ V
    rwa [hσ₀]
  have hU : ContDiffOn ℝ ∞ u P := (hg.comp_contDiffOn hσ.contDiffOn (fun _ h => h)).sub contDiffOn_const
  have hW : ContDiffOn ℝ ∞ v P := (hw.comp_contDiffOn hσ.contDiffOn (fun _ h => h)).sub contDiffOn_const
  have hU0 : u 0 = 0 := by dsimp [u]; rw [hσ₀,sub_self]
  have hW0 : v 0 = 0 := by dsimp [v]; rw [hσ₀,sub_self]
  have hIndep : Injective (fun x => (fderiv ℝ u 0 x, fderiv ℝ v 0 x)) := by
    have hG := ((hg.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hG' : HasFDerivAt g (fderiv ℝ g p) (σ 0) := hσ₀.symm ▸ hG
    have hV₀ := ((hw.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hV' : HasFDerivAt w (fderiv ℝ w p) (σ 0) := hσ₀.symm ▸ hV₀
    rw [((hG'.comp 0 (huσ 0)).sub_const (g p)).fderiv,
      ((hV'.comp 0 (huσ 0)).sub_const (w p)).fderiv]
    exact hReg.comp iso.symm.injective
  by_cases hB : boundary
  · have hCut : ∀ x ∈ P, σ x ∈ Z ↔ u x = 0 ∧ v x ≤ 0 := by
      intro x hx
      change σ x ∈ V at hx
      simpa only [u,v,sub_eq_zero,sub_nonpos,hB,true_imp_iff] using hZ (σ x) hx
    obtain ⟨B,d,hp',hEq⟩ :=
      exists_halfChart_of_plane_corner_BCF hσ hσi hσd isOpen_univ hσr (subset_univ Z)
        hP h0 hU hW hU0 hW0 hIndep hCut
    rw [hσ₀] at hp' hEq
    exact ⟨B,d,hp',by simp [hEq,hB]⟩
  · have hIn : ∀ x ∈ P, σ x ∈ Z ↔ u x = 0 := by
      intro x hx
      change σ x ∈ V at hx
      simpa [u,hB] using hZ (σ x) hx
    obtain ⟨B,d,hp',hPos⟩ :=
      exists_halfChart_of_plane_interior_BCF hσ hσi hσd isOpen_univ hσr (subset_univ Z)
        hP h0 hU hW hU0 hW0 hIndep hIn
    rw [hσ₀] at hp' hPos
    exact ⟨B,d,hp',by simp [hPos.ne',hB]⟩

theorem complex_linear_complement (L : ℂ →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ W : ℂ →L[ℝ] ℝ, Injective (fun v => (L v,W v)) := by
  have hRepr (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  by_cases h : L 1 = 0
  · have hI : L Complex.I ≠ 0 := by
      intro hI
      apply hL
      ext z
      rw [hRepr z,map_add,map_smul,map_smul,h,hI]
      simp
    refine ⟨Complex.reCLM,?_⟩
    let A := L.prod Complex.reCLM
    apply A.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hzR : z.re = 0 := congrArg Prod.snd hz
    have hzL : L z = 0 := congrArg Prod.fst hz
    rw [hRepr z,hzR,zero_smul,zero_add,map_smul,smul_eq_mul] at hzL
    exact Complex.ext hzR ((mul_eq_zero.mp hzL).resolve_right hI)
  · refine ⟨Complex.imCLM,?_⟩
    let A := L.prod Complex.imCLM
    apply A.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have hzI : z.im = 0 := congrArg Prod.snd hz
    have hzL : L z = 0 := congrArg Prod.fst hz
    rw [hRepr z,hzI,zero_smul,add_zero,map_smul,smul_eq_mul] at hzL
    exact Complex.ext ((mul_eq_zero.mp hzL).resolve_right h) hzI

end Poincare4D.H1.Handle.I3C
