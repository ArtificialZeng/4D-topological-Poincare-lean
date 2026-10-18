import EndpointGermPatch

/-! The starting endpoint patch is instantiated from the actual transverse
surface, not from a supplied simultaneous chart or supplied jet equality. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def startingMap (β f : Plane → FourSpace) (e : ℝ) (K : Plane ≃L[ℝ] Plane)
    (p : FourSpace) : FourSpace := β p.1+f (K p.2)-β (e : Plane)

theorem startingMap_surface (β f : Plane → FourSpace) (e : ℝ) (K : Plane ≃L[ℝ] Plane)
    (he : f 0=β (e : Plane)) (z : Plane) : startingMap β f e K (z,0)=β z := by
  simp [startingMap,he]

theorem startingMap_other (β f : Plane → FourSpace) (e : ℝ) (K : Plane ≃L[ℝ] Plane)
    (z : Plane) : startingMap β f e K ((e : Plane),z)=f (K z) := by
  simp [startingMap,add_sub_cancel_left]

theorem contDiff_startingMap {β f : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f) (e : ℝ) (K : Plane ≃L[ℝ] Plane) :
    ContDiff ℝ ∞ (startingMap β f e K) :=
  ((hβ.comp contDiff_fst).add (hf.comp (K.contDiff.comp contDiff_snd))).sub contDiff_const

theorem hasFDerivAt_startingMap {β f : Plane → FourSpace}
    (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f) (e : ℝ) (K : Plane ≃L[ℝ] Plane) :
    HasFDerivAt (startingMap β f e K)
      ((fderiv ℝ β (e : Plane)).coprod ((fderiv ℝ f 0).comp K.toContinuousLinearMap)) (axis e) := by
  have hfst := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt (x := axis e)
  have hsnd := K.hasFDerivAt.comp (axis e) (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt
  have hβe := (hβ.differentiable (by simp) (e : Plane)).hasFDerivAt
  have hfp : HasFDerivAt f (fderiv ℝ f 0) ((K ∘ Prod.snd) (axis e)) := by
    simpa [axis] using (hf.differentiable (by simp) 0).hasFDerivAt
  convert ((hβe.comp (axis e) hfst).add (hfp.comp (axis e) hsnd)).sub_const (β (e : Plane)) using 1
  · rfl
  · ext p <;> simp

theorem tangentInclusion_eq_surface_derivative {F : FourSpace → FourSpace} {β : Plane → FourSpace}
    (hF : ContDiff ℝ ∞ F)
    (hbase : ∀ z : Plane,F (z,0)=β z) (e : ℝ)
    (E : FourSpace ≃L[ℝ] FourSpace) (hE : fderiv ℝ F (axis e)=E.toContinuousLinearMap) :
    tangentInclusion E=fderiv ℝ β (e : Plane) := by
  have hpoint : HasFDerivAt F (fderiv ℝ F (axis e))
      ((ContinuousLinearMap.inl ℝ Plane Plane) (e : Plane)) := by
    simpa [axis] using (hF.differentiable (by simp) (axis e)).hasFDerivAt
  have hh := hpoint.comp (e : Plane) (ContinuousLinearMap.inl ℝ Plane Plane).hasFDerivAt
  have hm : HasFDerivAt β (tangentInclusion E) (e : Plane) := by
    convert hh using 1
    · funext z; exact (hbase z).symm
    · rw [hE]; rfl
  exact hm.fderiv.symm

/-- A genuine nonlinear starting-sheet germ can be imposed on an existing
whole-arc tube. No matching frame, matching chart or matching jet is input. -/
theorem exists_starting_sheet_patch {F₀ : FourSpace → FourSpace} {β f : Plane → FourSpace}
    (hF₀ : ContDiff ℝ ∞ F₀) (hβ : ContDiff ℝ ∞ β) (hf : ContDiff ℝ ∞ f)
    (hbase : ∀ z : Plane,F₀ (z,0)=β z)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ F₀ (axis t)))
    (e : ℝ) (heI : e∈Icc (0 : ℝ) 1) (he : f 0=β (e : Plane))
    (hfreg : Function.Injective (fderiv ℝ f 0))
    (htrans : Disjoint (LinearMap.range (fderiv ℝ β (e : Plane)).toLinearMap)
      (LinearMap.range (fderiv ℝ f 0).toLinearMap)) (d : ℝ) (hd : 0<d) :
    ∃ K : Plane ≃L[ℝ] Plane,∃ F : FourSpace → FourSpace,
      ContDiff ℝ ∞ F ∧ (∀ z : Plane,F (z,0)=β z) ∧
      (F=ᶠ[𝓝 (axis e)] startingMap β f e K) ∧
      (∀ p : FourSpace,d≤|p.1.re-e| → F p=F₀ p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F (axis t)) := by
  let D := fderiv ℝ F₀ (axis e)
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap (hreg e heI)).toContinuousLinearEquiv
  have hE : fderiv ℝ F₀ (axis e)=E.toContinuousLinearMap := rfl
  have htangent : tangentInclusion E=fderiv ℝ β (e : Plane) :=
    tangentInclusion_eq_surface_derivative hF₀ hbase e E hE
  let B := fderiv ℝ f 0
  have ht : Disjoint (LinearMap.range (tangentInclusion E).toLinearMap) (LinearMap.range B.toLinearMap) := by
    simpa only [htangent] using htrans
  let Q := (normalProjection E).comp B
  have hQ : Function.Injective Q := normalProjection_sheet_injective E B hfreg ht
  let Qe := (LinearEquiv.ofInjectiveEndo Q.toLinearMap hQ).toContinuousLinearEquiv
  let K := Qe.symm
  let T := (ContinuousLinearMap.fst ℝ Plane Plane).comp
    (E.symm.toContinuousLinearMap.comp (B.comp K.toContinuousLinearMap))
  have hcolumns (z : Plane) : E (T z,z)=B (K z) := by
    have hz : (E.symm (B (K z))).2=z := Qe.apply_symm_apply z
    have hp : ((E.symm (B (K z))).1,z)=E.symm (B (K z)) := Prod.ext rfl hz.symm
    change E ((E.symm (B (K z))).1,z)=B (K z)
    rw [hp,E.apply_symm_apply]
  have hjet : fderiv ℝ (startingMap β f e K) (axis e)=
      E.toContinuousLinearMap.comp (tangentShear T 1).toContinuousLinearMap := by
    rw [(hasFDerivAt_startingMap hβ hf e K).fderiv]
    apply ContinuousLinearMap.ext
    intro p
    change fderiv ℝ β (e : Plane) p.1+B (K p.2)=E (tangentShear T 1 p)
    rw [← htangent,← hcolumns]
    change E (p.1,0)+E (T p.2,p.2)=E (tangentShear T 1 p)
    rw [← map_add,tangentShear_formula]
    simp
  have haxis (t : ℝ) : startingMap β f e K (axis t)=F₀ (axis t) := by
    dsimp only [axis]
    rw [startingMap_surface _ _ _ _ he,hbase]
  obtain ⟨F,hFs,hFa,hFb,hFg,hFfix,hFloc⟩ := exists_endpoint_germ_patch hF₀
    (contDiff_startingMap hβ hf e K) haxis hreg e E T hE hjet d hd
  refine ⟨K,F,hFs,?_,hFg,hFfix,hFloc⟩
  intro z
  rw [hFb (fun z => (startingMap_surface _ _ _ _ he z).trans (hbase z).symm),hbase]

end Poincare4D.CleanArcRealization
