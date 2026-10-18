import RelativeSmoothGerm

/-! A single actual curved-corner formula, using the genuine inverse
angular coordinate of the constructed upper-arc chart. Its pullback agrees
with the native stationary-corner formula on every parameter in the actual
chart source, not merely on the boundary zero section. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def circularCornerMap (r : Plane → ℝ) (δ χ S : Plane → FourSpace) (p : FourSpace) : FourSpace :=
  δ p.1+χ (⟨p.1.re,p.2.re⟩ : Plane)-χ (p.1.re : Plane)+
    S (⟨r p.1,p.2.im⟩ : Plane)-S (r p.1 : Plane)

def nativeCornerMap (δ χ S : Plane → FourSpace) (p : FourSpace) : FourSpace :=
  δ (UpperArc.radial p.1)+χ (⟨(UpperArc.radial p.1).re,p.2.re⟩ : Plane)-
    χ ((UpperArc.radial p.1).re : Plane)+
    S (⟨p.1.re,p.2.im⟩ : Plane)-S (p.1.re : Plane)

@[simp] theorem circularCornerMap_zero (r : Plane → ℝ) (δ χ S : Plane → FourSpace) (z : Plane) :
    circularCornerMap r δ χ S (z,0)=δ z := by
  have hr : (⟨z.re,0⟩ : Plane)=(z.re : Plane) := rfl
  have hi : (⟨r z,0⟩ : Plane)=(r z : Plane) := rfl
  simp [circularCornerMap,hr,hi]

theorem circularCornerMap_whole_moving (r : Plane → ℝ) (δ χ S : Plane → FourSpace)
    (p : FourSpace) (hp : p.2.im=0) :
    circularCornerMap r δ χ S p=movingBoundaryMap δ χ p := by
  have hh : (⟨r p.1,0⟩ : Plane)=(r p.1 : Plane) := rfl
  simp only [circularCornerMap,movingBoundaryMap,hp,hh,zero_smul,add_zero]
  module

private def cornerMovingRead : FourSpace →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((Complex.reCLM.comp (.fst ℝ Plane Plane)).prod (Complex.reCLM.comp (.snd ℝ Plane Plane)))
private def cornerRealRead : FourSpace →L[ℝ] Plane :=
  Complex.ofRealCLM.comp (Complex.reCLM.comp (.fst ℝ Plane Plane))
private def cornerNormalRead : FourSpace →L[ℝ] Plane :=
  (Complex.imCLM.comp (.snd ℝ Plane Plane)).smulRight Complex.I

private theorem cornerMovingRead_apply (p : FourSpace) :
    cornerMovingRead p=(⟨p.1.re,p.2.re⟩ : Plane) := by
  apply Complex.ext <;> simp [cornerMovingRead,Complex.equivRealProdCLM_symm_apply]

private theorem cornerNormalRead_apply (p : FourSpace) :
    cornerNormalRead p=(p.2.im : Plane)*Complex.I := by
  simp [cornerNormalRead,Complex.real_smul]

private theorem circlePair (r : Plane → ℝ) (p : FourSpace) :
    (⟨r p.1,p.2.im⟩ : Plane)=(r p.1 : Plane)+cornerNormalRead p := by
  rw [cornerNormalRead_apply]
  apply Complex.ext <;> simp

private theorem circularCornerMap_formula (r : Plane → ℝ) (δ χ S : Plane → FourSpace) :
    circularCornerMap r δ χ S=(fun p => δ p.1+χ (cornerMovingRead p)-χ (cornerRealRead p)+
      S ((r p.1 : Plane)+cornerNormalRead p)-S (r p.1 : Plane)) := by
  funext p
  rw [← circlePair,cornerMovingRead_apply]
  rfl

theorem contDiffOn_circularCornerMap {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    {r : Plane → ℝ} {O : Set Plane} (hO : IsOpen O) (hr : ContDiffOn ℝ ∞ r O) :
    ContDiffOn ℝ ∞ (circularCornerMap r δ χ S) (Prod.fst ⁻¹' O) := by
  rw [circularCornerMap_formula]
  intro p hp
  have hR : ContDiffAt ℝ ∞ (fun q : FourSpace => (r q.1 : Plane)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((hr.contDiffAt (hO.mem_nhds hp)).comp p contDiffAt_fst)
  exact (((((hδ.comp contDiff_fst).contDiffAt.add
    (hχ.comp cornerMovingRead.contDiff).contDiffAt).sub
      (hχ.comp cornerRealRead.contDiff).contDiffAt).add
    (hS.contDiffAt.comp p (hR.add cornerNormalRead.contDiff.contDiffAt))).sub
      (hS.contDiffAt.comp p hR)).contDiffWithinAt

theorem hasFDerivAt_circularCornerMap {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    {r : Plane → ℝ} (z : Plane) (hr : DifferentiableAt ℝ r z) :
    HasFDerivAt (circularCornerMap r δ χ S)
      (cornerDerivative (fderiv ℝ δ z) (fderiv ℝ χ (z.re : Plane))
        (fderiv ℝ S (r z : Plane))) (z,0) := by
  let R : FourSpace → Plane := fun p => (r p.1 : Plane)
  have hR := Complex.ofRealCLM.hasFDerivAt.comp (z,0)
    (hr.hasFDerivAt.comp (z,0) (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt)
  have hN : cornerNormalRead (z,0)=0 := by simp [cornerNormalRead]
  have hδp := (hδ.differentiable (by simp) z).hasFDerivAt.comp
    (z,0) (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hχp : HasFDerivAt χ (fderiv ℝ χ (z.re : Plane)) (cornerMovingRead (z,0)) := by
    simpa only [cornerMovingRead_apply,Complex.zero_re] using!
      (hχ.differentiable (by simp) (z.re : Plane)).hasFDerivAt
  have hχr : HasFDerivAt χ (fderiv ℝ χ (z.re : Plane)) (cornerRealRead (z,0)) := by
    simpa only [cornerRealRead] using! (hχ.differentiable (by simp) (z.re : Plane)).hasFDerivAt
  have hSp : HasFDerivAt S (fderiv ℝ S (r z : Plane))
      (R (z,0)+cornerNormalRead (z,0)) := by
    rw [hN,add_zero]
    exact (hS.differentiable (by simp) (r z : Plane)).hasFDerivAt
  have hSr : HasFDerivAt S (fderiv ℝ S (r z : Plane)) (R (z,0)) :=
    (hS.differentiable (by simp) (r z : Plane)).hasFDerivAt
  convert ((((hδp.add (hχp.comp (z,0) cornerMovingRead.hasFDerivAt)).sub
    (hχr.comp (z,0) cornerRealRead.hasFDerivAt)).add
      (hSp.comp (z,0) (hR.add cornerNormalRead.hasFDerivAt))).sub
        (hSr.comp (z,0) hR)) using 1
  · exact circularCornerMap_formula r δ χ S
  · apply ContinuousLinearMap.ext
    intro p
    rw [cornerDerivative_formula]
    change _=(fderiv ℝ δ z) p.1+
      (fderiv ℝ χ (z.re : Plane)) (cornerMovingRead p)-
      (fderiv ℝ χ (z.re : Plane)) (cornerRealRead p)+
      (fderiv ℝ S (r z : Plane)) (_+cornerNormalRead p)-
      (fderiv ℝ S (r z : Plane)) _
    rw [map_add,cornerMovingRead_apply,cornerNormalRead_apply]
    have hB : (fderiv ℝ χ (z.re : Plane)) (⟨p.1.re,p.2.re⟩ : Plane)=
        (fderiv ℝ χ (z.re : Plane)) (cornerRealRead p)+
          p.2.re • (fderiv ℝ χ (z.re : Plane)) Complex.I := by
      have hz : (⟨p.1.re,p.2.re⟩ : Plane)=(p.1.re : Plane)+p.2.re • Complex.I := by
        apply Complex.ext <;> simp
      rw [hz,map_add,map_smul]
      rfl
    rw [hB]
    have hI : (p.2.im : Plane)*Complex.I=p.2.im • Complex.I := by simp [Complex.real_smul]
    rw [hI,map_smul]
    module

def inverseCircleRead
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞) (z : Plane) : ℝ :=
  (E.symm z).re

theorem contDiffOn_inverseCircleRead
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞) :
    ContDiffOn ℝ ∞ (inverseCircleRead E) E.target := by
  intro z hz
  exact (Complex.reCLM.contDiff.contDiffAt.comp z
    (E.symm.contMDiffOn.contDiffOn.contDiffAt (E.open_target.mem_nhds hz))).contDiffWithinAt

/-- Actual inverse coordinates give complete band equality, retaining every
complex normal parameter. This is stronger than agreement on the unit arc. -/
theorem circularCornerMap_native
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (δ χ S : Plane → FourSpace) (p : FourSpace) (hp : p.1∈E.source) :
    circularCornerMap (inverseCircleRead E) δ χ S (UpperArc.radial p.1,p.2)=nativeCornerMap δ χ S p := by
  have he : inverseCircleRead E (UpperArc.radial p.1)=p.1.re := by
    change (E.symm (UpperArc.radial p.1)).re=p.1.re
    rw [← hE]
    exact congrArg Complex.re (E.left_inv hp)
  simp only [circularCornerMap,nativeCornerMap,he]

/-- The native curved-corner formula agrees with the stationary-band map on
its entire stationary normal hyperplane, before any endpoint cutoff. -/
theorem nativeCornerMap_whole_stationary (δ χ S : Plane → FourSpace)
    (p : FourSpace) (hp : p.2.re=0) :
    nativeCornerMap δ χ S p=stationaryBoundaryMap δ S p := by
  have hr : (⟨(UpperArc.radial p.1).re,0⟩ : Plane)=((UpperArc.radial p.1).re : Plane) := rfl
  have hs : swapNormal p.2=(p.2.im : Plane) := by
    apply Complex.ext <;> simp [hp]
  simp only [nativeCornerMap,stationaryBoundaryMap,swapBoundary_apply,movingBoundaryMap,
    hp,hr,hs,Complex.ofReal_re,Complex.ofReal_im,zero_smul,add_zero,Function.comp_apply]
  module

end Poincare4D.WhitneyBoundaryRealization
