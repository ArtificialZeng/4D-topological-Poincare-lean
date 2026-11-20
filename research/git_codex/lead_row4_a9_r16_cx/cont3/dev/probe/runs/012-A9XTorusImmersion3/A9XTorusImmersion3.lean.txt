import A9XTorusSource3
import A9XPortAtlas3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private def actualTorusCoordinates (r : ℝ) (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    strictStrip := by
  have h₁ := mem_sphere_zero_iff_norm.mp p.1.property
  have h₂ := mem_sphere_zero_iff_norm.mp p.2.property
  refine ⟨(r • (p.1 : ℂ),(p.2 : ℂ)),?_⟩
  change ‖r • (p.1 : ℂ)‖ < 1 ∧ ‖(p.2 : ℂ)‖ < 4 / 3 ∧
    r • (p.1 : ℂ) ≠ 0 ∧ (p.2 : ℂ) ≠ 0
  rw [norm_smul,Real.norm_of_nonneg hr.1.le,h₁,mul_one,h₂]
  exact ⟨hr.2,by norm_num,smul_ne_zero hr.1.ne' (norm_ne_zero_iff.mp
    (by rw [h₁]; exact one_ne_zero)),norm_ne_zero_iff.mp (by rw [h₂]; exact one_ne_zero)⟩

private def torusModel (r : ℝ) (p : S1 × S1) (z : ℂ) : FourSpace :=
  (r • ((p.1 : ℂ) * (Circle.exp z.re : ℂ)),(p.2 : ℂ) * (Circle.exp z.im : ℂ))

private theorem torusModel_smooth (r : ℝ) (p : S1 × S1) :
    ContDiff ℝ ∞ (torusModel r p) := by
  have he : ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp t : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact ((contDiff_const.mul (he.comp Complex.reCLM.contDiff)).const_smul r).prodMk
    (contDiff_const.mul (he.comp Complex.imCLM.contDiff))

private theorem circDerivative (u : S1) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (u : ℂ) * (Circle.exp y : ℂ))
      ((u : ℂ) * ((Circle.exp x : ℂ) * Complex.I)) x := by
  have h : HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ))
      ((Circle.exp x : ℂ) * Complex.I) x := by
    simpa only [Circle.coe_exp,id,Function.comp_def,one_mul] using
      (((Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).mul_const Complex.I)).comp_ofReal)
  exact h.const_mul (u : ℂ)

private theorem torusModel_rank (r : ℝ) (hr : 0 < r) (p : S1 × S1) (z : ℂ) :
    Function.Injective (fderiv ℝ (torusModel r p) z) := by
  let v : ℂ := r • ((p.1 : ℂ) * ((Circle.exp z.re : ℂ) * Complex.I))
  let w : ℂ := (p.2 : ℂ) * ((Circle.exp z.im : ℂ) * Complex.I)
  have h₁ : HasFDerivAt (fun q : ℂ => r • ((p.1 : ℂ) * (Circle.exp q.re : ℂ)))
      (Complex.reCLM.smulRight v) z := by
    exact ((circDerivative p.1 z.re).const_smul r).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have h₂ : HasFDerivAt (fun q : ℂ => (p.2 : ℂ) * (Circle.exp q.im : ℂ))
      (Complex.imCLM.smulRight w) z := by
    exact (circDerivative p.2 z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  rw [(show HasFDerivAt (torusModel r p)
    ((Complex.reCLM.smulRight v).prod (Complex.imCLM.smulRight w)) z from h₁.prodMk h₂).fderiv]
  have hn (x : S1) : (x : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
  have hv : v ≠ 0 := smul_ne_zero hr.ne'
    (mul_ne_zero (hn _) (mul_ne_zero (hn _) Complex.I_ne_zero))
  have hw : w ≠ 0 := mul_ne_zero (hn _) (mul_ne_zero (hn _) Complex.I_ne_zero)
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  have hx : t.re • v = 0 := congrArg Prod.fst ht
  have hy : t.im • w = 0 := congrArg Prod.snd ht
  exact Complex.ext ((smul_eq_zero.mp hx).resolve_right hv)
    ((smul_eq_zero.mp hy).resolve_right hw)

private theorem actualTorus_read {Q : LevelTree} (a : PortIndex Q 1) (r : ℝ)
    (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    (strictNativeChart a).symm (A9A.inwardTorus Q r hr a p).val.val =
      (r • (p.1 : ℂ),(p.2 : ℂ)) :=
  strictNativeChart_inverse a (actualTorusCoordinates r hr p)

private theorem torus_sheet (Q : LevelTree) (a₀ a : PortIndex Q 1) (r : ℝ)
    (hr : 0 < r ∧ r < 1) (p : S1 × S1) :
    sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1
      (nativePortAtlas a₀)) inwardTorusSource (A9A.inwardTorus Q r hr a) p
      (A9A.inwardTorus Q r hr a p) = torusModel r p := by
  have hc := nativePortAtlas_chart a₀ (Row34R3.inwardTorus_in_nativeChart Q a r hr p)
  funext z
  unfold sheetCoordinates
  change ((nativePortAtlas a₀).chart (A9A.inwardTorus Q r hr a p).val.val)
    (A9A.inwardTorus Q r hr a (inwardTorusParam p z)).val.val = _
  rw [hc,actualTorus_read,inwardTorusParam_eval]
  rfl

/-- The inward torus is a full-regular immersion in the same native atlas
as every other inward port torus. This uses the literal R3 map. -/
def actualInwardTorusImmersion (Q : LevelTree) (a₀ a : PortIndex Q 1)
    (r : ℝ) (hr : 0 < r ∧ r < 1) :
    ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1
      (nativePortAtlas a₀)) (A9A.inwardTorus Q r hr a) where
  source := inwardTorusSource
  image_regular p _ := mem_iUnion.mpr ⟨a,Row34R3.inwardTorus_in_nativeChart Q a r hr p⟩
  smooth p _ := by
    rw [torus_sheet]
    exact (torusModel_smooth r p).contDiffAt
  rank_two p _ := by
    rw [torus_sheet]
    exact torusModel_rank r hr.1 p _

theorem actualInwardTorus_regular (Q : LevelTree) (a₀ a : PortIndex Q 1) (r : ℝ)
    (hr : 0 < r ∧ r < 1) :
    (actualInwardTorusImmersion Q a₀ a r hr).source.regular = univ := rfl

end Poincare4D.A9X
