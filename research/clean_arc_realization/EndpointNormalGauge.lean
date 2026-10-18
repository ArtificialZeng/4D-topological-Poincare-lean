import EndpointPairCharts

/-! A relative first-jet matching construction. A single constant complex
normal change of basis aligns the exit-sheet direction. The transverse
starting sheet is then genuinely reparametrized so that its normal quotient
is the identity. The remaining mismatch is an explicit tangent shear, whose
convex interpolation is invertible at every parameter. This does not yet
perform the nonlinear cutoff gluing of endpoint chart germs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CleanArcRealization
open Set Function
open scoped ContDiff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def tangentInclusion (E : FourSpace ≃L[ℝ] FourSpace) : Plane →L[ℝ] FourSpace :=
  E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Plane Plane)

def normalProjection (E : FourSpace ≃L[ℝ] FourSpace) : FourSpace →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ Plane Plane).comp E.symm.toContinuousLinearMap

theorem normalProjection_zero_iff (E : FourSpace ≃L[ℝ] FourSpace) (x : FourSpace) :
    normalProjection E x=0 ↔ x∈LinearMap.range (tangentInclusion E).toLinearMap := by
  constructor
  · intro h
    refine ⟨(E.symm x).1,?_⟩
    change E ((E.symm x).1,0)=x
    have hz : ((E.symm x).1,0)=E.symm x := Prod.ext rfl h.symm
    rw [hz,E.apply_symm_apply]
  · rintro ⟨z,rfl⟩
    simp [normalProjection,tangentInclusion]

theorem normalProjection_sheet_injective (E : FourSpace ≃L[ℝ] FourSpace)
    (B : Plane →L[ℝ] FourSpace) (hB : Function.Injective B)
    (ht : Disjoint (LinearMap.range (tangentInclusion E).toLinearMap)
      (LinearMap.range B.toLinearMap)) :
    Function.Injective ((normalProjection E).comp B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hzT : B z∈LinearMap.range (tangentInclusion E).toLinearMap :=
    (normalProjection_zero_iff E (B z)).mp hz
  have hz0 : B z=0 := Submodule.disjoint_def.mp ht _ hzT ⟨z,rfl⟩
  exact hB (by simpa using hz0)

def complexScale (q : Plane) (hq : q≠0) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo (NormalSectionLocalIndices.complexMul q).toLinearMap
    (fun _ _ h => mul_left_cancel₀ hq h)).toContinuousLinearEquiv

theorem complexScale_apply (q : Plane) (hq : q≠0) (z : Plane) :
    complexScale q hq z=q*z := rfl

def normalGauge (q : Plane) (hq : q≠0) : FourSpace ≃L[ℝ] FourSpace :=
  (ContinuousLinearEquiv.refl ℝ Plane).prodCongr (complexScale q hq)

def gaugedFrame (E : FourSpace ≃L[ℝ] FourSpace) (q : Plane) (hq : q≠0) :
    FourSpace ≃L[ℝ] FourSpace := (normalGauge q hq).trans E

theorem gaugedFrame_apply (E : FourSpace ≃L[ℝ] FourSpace) (q : Plane) (hq : q≠0)
    (z w : Plane) : gaugedFrame E q hq (z,w)=E (z,q*w) := rfl

theorem tangentInclusion_gaugedFrame (E : FourSpace ≃L[ℝ] FourSpace)
    (q : Plane) (hq : q≠0) : tangentInclusion (gaugedFrame E q hq)=tangentInclusion E := by
  ext z <;> simp [tangentInclusion,gaugedFrame,normalGauge,complexScale_apply]

theorem normalProjection_gauge_direction (E : FourSpace ≃L[ℝ] FourSpace)
    (v : FourSpace) (hv : normalProjection E v≠0) :
    normalProjection (gaugedFrame E (normalProjection E v) hv) v=1 := by
  let q := normalProjection E v
  have hs : (complexScale q hv).symm q=1 := by
    apply (complexScale q hv).injective
    simp [complexScale_apply]
  exact hs

/-- The endpoint constraints are solved, not postulated. `B` is the actual
starting transverse derivative, and `v` the actual exit-sheet transverse
vector. The resulting whole normal gauge is one constant complex scaling. -/
theorem exists_endpoint_normal_gauge (E₀ E₁ : FourSpace ≃L[ℝ] FourSpace)
    (B : Plane →L[ℝ] FourSpace) (hB : Function.Injective B)
    (hstart : Disjoint (LinearMap.range (tangentInclusion E₀).toLinearMap)
      (LinearMap.range B.toLinearMap))
    (v : FourSpace) (hexit : v∉LinearMap.range (tangentInclusion E₁).toLinearMap) :
    ∃ q : Plane, ∃ hq : q≠0, ∃ K : Plane ≃L[ℝ] Plane,
      ∃ T : Plane →L[ℝ] Plane, ∃ a : Plane,
      (∀ z : Plane, gaugedFrame E₀ q hq (T z,z)=B (K z)) ∧
      gaugedFrame E₁ q hq (a,1)=v := by
  let q := normalProjection E₁ v
  have hq : q≠0 := fun h => hexit ((normalProjection_zero_iff E₁ v).mp h)
  let E₀' := gaugedFrame E₀ q hq
  let E₁' := gaugedFrame E₁ q hq
  have hstart' : Disjoint (LinearMap.range (tangentInclusion E₀').toLinearMap)
      (LinearMap.range B.toLinearMap) := by
    simpa only [E₀',tangentInclusion_gaugedFrame] using hstart
  let Q := (normalProjection E₀').comp B
  have hQ : Function.Injective Q := normalProjection_sheet_injective E₀' B hB hstart'
  let Qe := (LinearEquiv.ofInjectiveEndo Q.toLinearMap hQ).toContinuousLinearEquiv
  let K := Qe.symm
  let T := (ContinuousLinearMap.fst ℝ Plane Plane).comp
    (E₀'.symm.toContinuousLinearMap.comp (B.comp K.toContinuousLinearMap))
  refine ⟨q,hq,K,T,(E₁'.symm v).1,?_,?_⟩
  · intro z
    change E₀' ((E₀'.symm (B (K z))).1,z)=B (K z)
    have hz : (E₀'.symm (B (K z))).2=z := Qe.apply_symm_apply z
    have hp : ((E₀'.symm (B (K z))).1,z)=E₀'.symm (B (K z)) := Prod.ext rfl hz.symm
    rw [hp,E₀'.apply_symm_apply]
  · change E₁' ((E₁'.symm v).1,1)=v
    have hz : (E₁'.symm v).2=1 := normalProjection_gauge_direction E₁ v hq
    rw [← hz,E₁'.apply_symm_apply]

/-- The exact remaining first-jet mismatch is a tangent shear. Its entire
interpolation is a genuine linear equivalence, rather than an unjustified
convex combination of arbitrary frames. -/
def tangentShear (T : Plane →L[ℝ] Plane) (c : ℝ) : FourSpace ≃L[ℝ] FourSpace :=
  (ContinuousLinearEquiv.prodComm ℝ Plane Plane).trans
    (((ContinuousLinearEquiv.refl ℝ Plane).skewProd (ContinuousLinearEquiv.refl ℝ Plane) (c • T)).trans
      (ContinuousLinearEquiv.prodComm ℝ Plane Plane))

theorem tangentShear_formula (T : Plane →L[ℝ] Plane) (c : ℝ) (p : FourSpace) :
    tangentShear T c p=(p.1+c • T p.2,p.2) := by
  simp [tangentShear]

theorem convex_tangent_frames_injective (E : FourSpace ≃L[ℝ] FourSpace)
    (T : Plane →L[ℝ] Plane) (c : ℝ) :
    Function.Injective (fun p : FourSpace => (1-c) • E p+c • E (tangentShear T 1 p)) := by
  have he : (fun p : FourSpace => (1-c) • E p+c • E (tangentShear T 1 p)) =
      E ∘ tangentShear T c := by
    funext p
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    rw [tangentShear_formula,tangentShear_formula]
    apply Prod.ext
    · change (1-c) • p.1+c • (p.1+1 • T p.2)=p.1+c • T p.2
      module
    · change (1-c) • p.2+c • p.2=p.2
      module
  rw [he]
  exact E.injective.comp (tangentShear T c).injective

end Poincare4D.CleanArcRealization
