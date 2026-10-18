import StartEndpointPatch

/-! The exit sheet is imposed by the actual shared boundary parametrization.
Its transverse derivative determines a constant complex normal gauge. After
this genuine gauge, all remaining first-jet discrepancy is a tangent shear.
The nonlinear sheet, including its full boundary parameter, is then retained
by the endpoint cutoff construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

private def exitRead : FourSpace →L[ℝ] Plane :=
  ((Complex.imCLM.comp (.fst ℝ Plane Plane)).smulRight 1)+
    ((Complex.reCLM.comp (.snd ℝ Plane Plane)).smulRight Complex.I)
private def exitReal : FourSpace →L[ℝ] Plane :=
  (Complex.imCLM.comp (.fst ℝ Plane Plane)).smulRight 1

def exitMap (β f : Plane → FourSpace) (n : FourSpace) (p : FourSpace) : FourSpace :=
  β p.1+f (exitRead p)-f (exitReal p)+p.2.im • n

theorem exitMap_surface (β f : Plane → FourSpace) (n : FourSpace) (z : Plane) :
    exitMap β f n (z,0)=β z := by
  simp [exitMap,exitRead,exitReal]

theorem exitMap_other (β f : Plane → FourSpace) (e : ℝ) (n : FourSpace) (u v : ℝ)
    (hshare : f (u : Plane)=β ((e : Plane)+(u : Plane)*Complex.I)) :
    exitMap β f n (((e : Plane)+(u : Plane)*Complex.I),(v : Plane))=
      f ((u : Plane)+(v : Plane)*Complex.I) := by
  simp [exitMap,exitRead,exitReal,Complex.real_smul,← hshare,add_sub_cancel_left]

theorem contDiff_exitMap {β f : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f) (n : FourSpace) :
    ContDiff ℝ ∞ (exitMap β f n) :=
  (((hβ.comp contDiff_fst).add (hf.comp exitRead.contDiff)).sub
    (hf.comp exitReal.contDiff)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_const)

def exitDerivative (A B : Plane →L[ℝ] FourSpace) (n : FourSpace) : FourSpace →L[ℝ] FourSpace :=
  A.comp (.fst ℝ Plane Plane)+B.comp exitRead-B.comp exitReal+
    (Complex.imCLM.comp (.snd ℝ Plane Plane)).smulRight n

theorem hasFDerivAt_exitMap {β f : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f) (e : ℝ) (n : FourSpace) :
    HasFDerivAt (exitMap β f n)
      (exitDerivative (fderiv ℝ β (e : Plane)) (fderiv ℝ f 0) n) (axis e) := by
  have h0 := (hβ.differentiable (by simp) (e : Plane)).hasFDerivAt
  have hβ1 := h0.comp (axis e) (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hf0 : HasFDerivAt f (fderiv ℝ f 0) (exitRead (axis e)) := by
    simpa [exitRead,axis] using (hf.differentiable (by simp) 0).hasFDerivAt
  have hfp := hf0.comp (axis e) exitRead.hasFDerivAt
  have hf1 : HasFDerivAt f (fderiv ℝ f 0) (exitReal (axis e)) := by
    simpa [exitReal,axis] using (hf.differentiable (by simp) 0).hasFDerivAt
  have hfi := hf1.comp (axis e) exitReal.hasFDerivAt
  have hn := ((Complex.imCLM.hasFDerivAt.comp (axis e)
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt).smul_const n)
  convert ((hβ1.add hfp).sub hfi).add hn using 1
  · rfl
  · rfl

theorem exitDerivative_shear (E : FourSpace ≃L[ℝ] FourSpace) (A B : Plane →L[ℝ] FourSpace)
    (hA : ∀ z : Plane,E (z,0)=A z)
    (a : Plane) (hB : E (a,1)=B Complex.I) :
    exitDerivative A B (E (0,Complex.I))=
      E.toContinuousLinearMap.comp (tangentShear (Complex.reCLM.smulRight a) 1).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro p
  have hraw : exitDerivative A B (E (0,Complex.I)) p=
      A p.1+p.2.re • B Complex.I+p.2.im • E (0,Complex.I) := by
    change A p.1+B (p.1.im • (1 : Plane)+p.2.re • Complex.I)-B (p.1.im • (1 : Plane))+p.2.im • E (0,Complex.I)=_
    simp only [map_add,map_smul]
    module
  calc
    exitDerivative A B (E (0,Complex.I)) p =
        E (p.1,0)+p.2.re • E (a,1)+p.2.im • E (0,Complex.I) := by rw [hraw,hA,hB]
    _ = E ((p.1,0)+p.2.re • (a,1)+p.2.im • (0,Complex.I)) := by
      rw [map_add,map_add,map_smul,map_smul]
    _ = E (tangentShear (Complex.reCLM.smulRight a) 1 p) := by
      apply congrArg E
      rw [tangentShear_formula]
      apply Prod.ext
      · simp
      · apply Complex.ext <;> simp

/-- The actual exit curve, rather than a chosen frame, determines this
reparametrization and nonlinear patch. The only additional geometry is clean
intersection along the stated actual common boundary arc. -/
theorem exists_exit_sheet_patch {F₀ : FourSpace → FourSpace} {β f : Plane → FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f)
    (hbase : ∀ z : Plane,F₀ (z,0)=β z)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ F₀ (axis t)))
    (e : ℝ) (heI : e∈Icc (0 : ℝ) 1)
    (htrans : fderiv ℝ f 0 Complex.I∉LinearMap.range (fderiv ℝ β (e : Plane)).toLinearMap)
    (d : ℝ) (hd : 0<d) :
    ∃ q : Plane,∃ hq : q≠0,∃ n : FourSpace,∃ F : FourSpace → FourSpace,
      ContDiff ℝ ∞ F ∧ (∀ z : Plane,F (z,0)=β z) ∧
      (F=ᶠ[𝓝 (axis e)] exitMap β f n) ∧
      (∀ p : FourSpace,d≤|p.1.re-e| → F p=F₀ (normalGauge q hq p)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  let D := fderiv ℝ F₀ (axis e)
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap (hreg e heI)).toContinuousLinearEquiv
  have hE : fderiv ℝ F₀ (axis e)=E.toContinuousLinearMap := rfl
  have htan : tangentInclusion E=fderiv ℝ β (e : Plane) :=
    tangentInclusion_eq_surface_derivative hF₀ hbase e E hE
  let v := fderiv ℝ f 0 Complex.I
  let q := normalProjection E v
  have hq : q≠0 := by
    intro h
    apply htrans
    rw [← htan]
    exact (normalProjection_zero_iff E v).mp h
  let S := normalGauge q hq
  let E' := gaugedFrame E q hq
  let G := F₀ ∘ S
  have hSaxis (t : ℝ) : S (axis t)=axis t := by simp [S,normalGauge,axis]
  have hG : ContDiff ℝ ∞ G := hF₀.comp S.contDiff
  have hGb (z : Plane) : G (z,0)=β z := by simpa [G,S,normalGauge] using hbase z
  have hGreg : ∀ t ∈ Icc (0 : ℝ) 1,Function.Injective (fderiv ℝ G (axis t)) := by
    intro t ht
    have hpoint : HasFDerivAt F₀ (fderiv ℝ F₀ (axis t)) (S (axis t)) := by
      rw [hSaxis]; exact (hF₀.differentiable (by simp) (axis t)).hasFDerivAt
    have hg := hpoint.comp (axis t) S.hasFDerivAt
    have he : fderiv ℝ G (axis t)=(fderiv ℝ F₀ (axis t)).comp S.toContinuousLinearMap := by
      simpa only [hSaxis] using hg.fderiv
    rw [he]
    exact (hreg t ht).comp S.injective
  have hGderiv : fderiv ℝ G (axis e)=E'.toContinuousLinearMap := by
    have hpoint : HasFDerivAt F₀ (fderiv ℝ F₀ (axis e)) (S (axis e)) := by
      rw [hSaxis]; exact (hF₀.differentiable (by simp) (axis e)).hasFDerivAt
    have hg := hpoint.comp (axis e) S.hasFDerivAt
    change fderiv ℝ G (axis e)=E.toContinuousLinearMap.comp S.toContinuousLinearMap
    simpa only [hSaxis,hE] using hg.fderiv
  have hE'A (z : Plane) : E' (z,0)=fderiv ℝ β (e : Plane) z := by
    change tangentInclusion E' z=_
    rw [tangentInclusion_gaugedFrame,htan]
  let a := (E'.symm v).1
  have hcol : E' (a,1)=v := by
    have hz : (E'.symm v).2=1 := normalProjection_gauge_direction E v hq
    have hp : (a,1)=E'.symm v := Prod.ext rfl hz.symm
    rw [hp,E'.apply_symm_apply]
  let n := E' (0,Complex.I)
  let T := Complex.reCLM.smulRight a
  have hjet : fderiv ℝ (exitMap β f n) (axis e)=
      E'.toContinuousLinearMap.comp (tangentShear T 1).toContinuousLinearMap :=
    (hasFDerivAt_exitMap hβ hf e n).fderiv.trans
      (exitDerivative_shear E' _ _ hE'A a hcol)
  have haxis (t : ℝ) : exitMap β f n (axis t)=G (axis t) := by
    dsimp only [axis]
    rw [exitMap_surface,hGb]
  obtain ⟨F,hFs,hFa,hFb,hFg,hFfix,hFloc⟩ := exists_endpoint_germ_patch hG
    (contDiff_exitMap hβ hf n) haxis hGreg e E' T hGderiv hjet d hd
  refine ⟨q,hq,n,F,hFs,?_,hFg,hFfix,hFloc⟩
  intro z
  rw [hFb (fun z => (exitMap_surface _ _ _ z).trans (hGb z).symm),hGb]

end Poincare4D.CleanArcRealization
