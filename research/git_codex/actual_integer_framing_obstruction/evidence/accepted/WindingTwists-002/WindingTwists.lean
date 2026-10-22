import PuncturedWinding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualIntegerFramingObstruction
local instance : Fact ((0 : ℝ)<1) := ⟨one_pos⟩

/-- Genuine FREE homotopy invariance. The lifted basepoint is allowed to move;
covering uniqueness keeps the real endpoint-difference function constant. -/
theorem turnWinding_homotopy {g h : C(Turns,Turns)} (hh : g.Homotopic h) :
    turnWinding g=turnWinding h := by
  obtain ⟨H⟩ := hh
  let F : C(I×I,Turns) := ⟨fun p=>H (p.1,((p.2 : ℝ) : Turns)),
    H.continuous.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hF0 (t : I) : F (0,t)=((turnLift g t : ℝ) : Turns) :=
    (H.apply_zero _).trans (turnLift_lifts g t).symm
  let L := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy F (turnLift g) hF0
  have hL (s t : I) : ((L (s,t) : ℝ) : Turns)=H (s,((t : ℝ) : Turns)) :=
    congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts F (turnLift g) hF0) (s,t)
  let D : I→ℝ := fun s=>L (s,1)-L (s,0)
  have hD : Continuous D :=
    (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hDq (s : I) : ((D s : ℝ) : Turns)=0 := by
    dsimp [D]
    rw [hL,hL,turns_I1,turns_I0,sub_self]
  have he : ((↑) : ℝ→Turns) ∘ D=((↑) : ℝ→Turns) ∘ (fun _ : I=>D 0) := by
    funext s
    exact (hDq s).trans (hDq 0).symm
  have hc := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hD continuous_const he (0 : I) rfl
  let f1 : C(I,ℝ) := ⟨fun t=>L (1,t),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf1 (t : I) : ((f1 t : ℝ) : Turns)=h ((t : ℝ) : Turns) :=
    (hL 1 t).trans (H.apply_one _)
  have hzero (t : I) : L (0,t)=turnLift g t :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_zero F (turnLift g) hF0 t
  apply Int.cast_injective (α:=ℝ)
  rw [←turnWinding_endpoint,←turnWinding_endpoint]
  calc
    turnLift g 1-turnLift g 0=D 0 := by dsimp [D];rw [hzero,hzero]
    _=D 1 := (congrFun hc (1 : I)).symm
    _=f1 1-f1 0 := rfl
    _=turnLift h 1-turnLift h 0 := turnLift_independent h f1 hf1

theorem integerWinding_homotopy {c c' : C(Circle,Punctured)} (hh : c.Homotopic c') :
    integerWinding c=integerWinding c' := by
  have h1 := (ContinuousMap.Homotopic.refl phase).comp hh
  have h2 := h1.comp (ContinuousMap.Homotopic.refl circleParameterMap)
  exact turnWinding_homotopy ((ContinuousMap.Homotopic.refl circleParameterInverse).comp h2)

/-- Standard COORDINATE twist loop. This is not a geometric boundary-twist producer. -/
def standardTwist (n : ℤ) : C(Circle,Punctured) :=
  phaseInclusion.comp ⟨fun z=>z^n,continuous_zpow n⟩

theorem phaseTurns_standardTwist (n : ℤ) (θ : Turns) :
    phaseTurns (standardTwist n) θ=n • θ := by
  apply circleParameter.injective
  change circleParameter (circleParameter.symm (phase (phaseInclusion ((circleParameter θ)^n))))=
    circleParameter (n • θ)
  rw [Homeomorph.apply_symm_apply,phase_phaseInclusion]
  simp only [circleParameter,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul]

/-- Evaluation from the explicit real lift n*t, for every positive or negative integer. -/
theorem integerWinding_standardTwist (n : ℤ) : integerWinding (standardTwist n)=n := by
  let f : C(I,ℝ) := ⟨fun t=>(n : ℝ)*(t : ℝ),continuous_const.mul continuous_subtype_val⟩
  have hf (t : I) : ((f t : ℝ) : Turns)=phaseTurns (standardTwist n) ((t : ℝ) : Turns) := by
    rw [phaseTurns_standardTwist]
    change (((n : ℝ)*(t : ℝ) : ℝ) : Turns)=n • ((t : ℝ) : Turns)
    rw [←zsmul_eq_mul,AddCircle.coe_zsmul]
  apply Int.cast_injective (α:=ℝ)
  change (turnWinding (phaseTurns (standardTwist n)) : ℝ)=(n : ℝ)
  rw [←turnWinding_endpoint]
  exact (turnLift_independent (phaseTurns (standardTwist n)) f hf).symm.trans (by simp [f])

theorem positive_standard_twist : integerWinding (standardTwist 1)=1 := integerWinding_standardTwist 1
theorem negative_standard_twist : integerWinding (standardTwist (-1))= -1 := integerWinding_standardTwist (-1)

theorem standardTwist_null_iff (n : ℤ) : (standardTwist n).Nullhomotopic ↔ n=0 := by
  rw [integerWinding_null_iff,integerWinding_standardTwist]

end Poincare4D.ActualIntegerFramingObstruction
