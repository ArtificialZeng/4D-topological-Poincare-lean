import BothCornerMovingChart

/-! Actual paired orientation is consumed to choose one stationary-source
normal sign, and the resulting two actual corner germs are simultaneously
realized along the entire moving boundary. The real parameter reverses at
the left endpoint; the normal sign is the same at both endpoints. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Literal source parameter change: independent real and imaginary signs. -/
def sourceSignMap (e σ : ℝ) : Plane →L[ℝ] Plane :=
  Complex.reCLM.smulRight (e : Plane)+Complex.imCLM.smulRight (σ • Complex.I)

theorem sourceSignMap_real (e σ t : ℝ) : sourceSignMap e σ (t : Plane)=(e*t : ℝ) := by
  simp [sourceSignMap,Complex.real_smul,mul_comm]

theorem fderiv_sourceSign_I (S : Plane → FourSpace) (hS : ContDiff ℝ ∞ S) (e σ : ℝ) :
    fderiv ℝ (fun z => S (sourceSignMap e σ z)) 0 Complex.I=σ • fderiv ℝ S 0 Complex.I := by
  have hS0 : HasFDerivAt S (fderiv ℝ S 0) (sourceSignMap e σ 0) := by
    simpa only [map_zero] using (hS.differentiable (by simp) 0).hasFDerivAt
  have hd := (hS0.comp (0 : Plane) (sourceSignMap e σ).hasFDerivAt).fderiv
  change (fderiv ℝ (S ∘ sourceSignMap e σ) 0) Complex.I=_
  rw [hd]
  change fderiv ℝ S 0 (sourceSignMap e σ Complex.I)=_
  have hi : sourceSignMap e σ Complex.I=σ • Complex.I := by
    simp [sourceSignMap]
  rw [hi,map_smul]

/-- The only orientation input is the genuine opposite sign of the two
moving/stationary surface intersections. The theorem constructs one common
normal sign and an actual whole-moving-boundary chart with both complete
nonlinear corner germs, retaining every original moving source parameter. -/
theorem exists_paired_corner_moving_chart {δ χ Sm Sp : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ)
    (hSm : ContDiff ℝ ∞ Sm) (hSp : ContDiff ℝ ∞ Sp)
    (hinj : InjOn (fun t : ℝ => δ (t : Plane)) (Icc (-1 : ℝ) 1))
    (hclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (hrealm : fderiv ℝ δ (-1 : Plane) 1=fderiv ℝ χ (-1 : Plane) 1)
    (himagm : fderiv ℝ δ (-1 : Plane) Complex.I=(-1 : ℝ) • fderiv ℝ Sm 0 1)
    (hrealp : fderiv ℝ δ (1 : Plane) 1=fderiv ℝ χ (1 : Plane) 1)
    (himagp : fderiv ℝ δ (1 : Plane) Complex.I=fderiv ℝ Sp 0 1)
    (hopposite : intersectionDet (fderiv ℝ χ (-1 : Plane)) (fderiv ℝ Sm 0) *
      intersectionDet (fderiv ℝ χ (1 : Plane)) (fderiv ℝ Sp 0) < 0) :
    ∃ σ : ℝ,(σ=1 ∨ σ=-1) ∧
    ∃ D : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞,
    ∃ ε : ℝ,0<ε ∧
      (∀ z : Plane,D (z,0)=δ z) ∧
      (∀ p : FourSpace,p.2.im=0 → D p=movingBoundaryMap δ χ p) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (boundaryAxis (-1))]
        cornerMap δ χ (fun z => Sm (sourceSignMap (-1) σ z))) ∧
      ((D : FourSpace → FourSpace)=ᶠ[𝓝 (boundaryAxis 1)]
        cornerMap δ χ (fun z => Sp (sourceSignMap 1 σ z))) ∧
      (∀ t∈Icc (-1 : ℝ) 1,∀ v : ℝ,∀ w : Plane,
        max |v| ‖w‖≤ε → ((⟨t,v⟩ : Plane),w)∈D.source) := by
  obtain ⟨σ,hσ,hm,hp⟩ := exists_common_corner_gauge
    (fderiv ℝ δ (-1 : Plane)) (fderiv ℝ χ (-1 : Plane)) (fderiv ℝ Sm 0)
    (fderiv ℝ δ (1 : Plane)) (fderiv ℝ χ (1 : Plane)) (fderiv ℝ Sp 0)
    hrealm himagm hrealp himagp hopposite
  have hleft : 0<volumeCovector (boundaryColumns δ χ (-1))
      (fderiv ℝ (fun z => Sm (sourceSignMap (-1) σ z)) 0 Complex.I) := by
    rw [fderiv_sourceSign_I Sm hSm]
    simpa [boundaryColumns] using hm
  have hright : 0<volumeCovector (boundaryColumns δ χ 1)
      (fderiv ℝ (fun z => Sp (sourceSignMap 1 σ z)) 0 Complex.I) := by
    rw [fderiv_sourceSign_I Sp hSp]
    simpa [boundaryColumns] using hp
  obtain ⟨D,ε,hε,hzero,hmoving,hgm,hgp,hbox⟩ := exists_both_corner_moving_chart
    hδ hχ (hSm.comp (sourceSignMap (-1) σ).contDiff)
      (hSp.comp (sourceSignMap 1 σ).contDiff) hinj hclean hleft hright
  exact ⟨σ,hσ,D,ε,hε,hzero,hmoving,hgm,hgp,hbox⟩

end Poincare4D.WhitneyBoundaryRealization
