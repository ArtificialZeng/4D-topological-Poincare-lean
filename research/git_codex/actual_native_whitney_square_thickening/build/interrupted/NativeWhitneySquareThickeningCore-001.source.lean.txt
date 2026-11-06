import NativeWhitneySquareThickeningLiteral

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySquareThickening
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open CornerThickeningChart (D4 exists_thickening_chart)

theorem nativeWhitneySquareThickeningTarget_holds : nativeWhitneySquareThickeningTarget := by
  intro X _ _ _ _ c α β ε _hε I M H hα hβ hVel hRead z hz
  have hI : IsOpen I := isOpen_ball
  have hM : ContDiffOn ℝ ∞ M (I ×ˢ I) :=
    (hβ.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)).prodMk
      (hα.comp contDiff_fst.contDiffOn (fun _ hz => hz.1))
  have hαAt := (hα.contDiffAt (hI.mem_nhds hz.1)).differentiableAt (by simp)
  have hβAt := (hβ.contDiffAt (hI.mem_nhds hz.2)).differentiableAt (by simp)
  obtain ⟨J,hzJ,hJW,hJ,hJs,hJi,hJzero⟩ :=
    exists_thickening_chart α β (hI.prod hI) hM hz hαAt hβAt
      (hVel z.1 hz.1).1 (hVel z.2 hz.2).2
  let P : PartialDiffeomorph 𝓘(ℝ,D4) 𝓘(ℝ,E2 × E2) D4 (E2 × E2) ∞ :=
    { toPartialEquiv := J.toPartialEquiv
      open_source := J.open_source
      open_target := J.open_target
      contMDiffOn_toFun := hJs.contMDiffOn
      contMDiffOn_invFun := hJi.contMDiffOn }
  let Ψ := c.trans P.symm
  have hzero (y : ℝ × ℝ) (hyP : (y,0) ∈ P.source) :
      H y ∈ Ψ.source ∧ Ψ (H y) = (y,0) ∧ (y,0) ∈ Ψ.target ∧ Ψ.symm (y,0) = H y := by
    have hy : y ∈ I ×ˢ I := hJW hyP
    have hcP : c (H y) = P (y,0) := (hRead y hy).2.trans (hJzero y).symm
    have hHy : H y ∈ Ψ.source := by
      refine ⟨(hRead y hy).1, ?_⟩
      change c (H y) ∈ P.target
      rw [hcP]
      exact P.map_source hyP
    have hΨHy : Ψ (H y) = (y,0) := by
      change P.symm (c (H y)) = (y,0)
      rw [hcP]
      exact P.left_inv hyP
    refine ⟨hHy,hΨHy,?_,?_⟩
    · rw [← hΨHy]
      exact Ψ.map_source hHy
    · rw [← hΨHy]
      exact Ψ.left_inv hHy
  obtain ⟨hHz,hΨHz,hzΨ,hΨz⟩ := hzero z hzJ
  refine ⟨P,hzJ,hJW,hJ,hJzero,hHz,hΨHz,hzΨ,hΨz,hzero,?_⟩
  intro x hx
  constructor
  · intro hn
    have he : Ψ x = ((Ψ x).1,0) := Prod.ext rfl hn
    have hy : ((Ψ x).1,0) ∈ P.source := by
      rw [← he]
      exact (Ψ.map_source hx).1
    refine ⟨(Ψ x).1,hy,?_⟩
    calc
      x = Ψ.symm (Ψ x) := (Ψ.left_inv hx).symm
      _ = Ψ.symm ((Ψ x).1,0) := congrArg Ψ.symm he
      _ = H (Ψ x).1 := (hzero (Ψ x).1 hy).2.2.2
  · rintro ⟨y,hy,rfl⟩
    rw [(hzero y hy).2.1]

end Poincare4D.ActualNativeWhitneySquareThickening
#print axioms Poincare4D.ActualNativeWhitneySquareThickening.nativeWhitneySquareThickeningTarget_holds
