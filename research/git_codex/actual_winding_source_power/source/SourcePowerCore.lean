import WholeRealLift
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualWindingSourcePower
open ActualIntegerFramingObstruction
local instance : Fact ((0:ℝ)<1) := ⟨one_pos⟩

theorem shifted_integer_value (f : ℝ→ℝ) (n : ℝ)
    (hf : ∀ t:ℝ,f (t+1)=f t+n) (m : ℤ) : f (m:ℝ)-f 0=(m:ℝ)*n := by
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h := hf (i:ℝ)
    push_cast at *
    nlinarith
  | pred i ih =>
    have h := hf (-(i:ℝ)-1)
    have he : -(i:ℝ)-1+1=-(i:ℝ) := by ring
    rw [he] at h
    push_cast at *
    nlinarith

def turnsMultiple (m : ℤ) : C(Turns,Turns) :=
  ⟨fun t=>m • t,continuous_id.zsmul m⟩

theorem turnWinding_comp_multiple (g : C(Turns,Turns)) (m : ℤ) :
    turnWinding (g.comp (turnsMultiple m))=m*turnWinding g := by
  obtain ⟨f,hf,hs⟩ := exists_whole_lift g
  let fm : C(I,ℝ) := ⟨fun t=>f ((m:ℝ)*(t:ℝ)),
    f.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hm (t:I) : ((fm t:ℝ):Turns)=(g.comp (turnsMultiple m)) ((t:ℝ):Turns) := by
    change ((f ((m:ℝ)*(t:ℝ)):ℝ):Turns)=g (m • ((t:ℝ):Turns))
    rw [hf,←zsmul_eq_mul,AddCircle.coe_zsmul]
  have hd := (turnLift_independent (g.comp (turnsMultiple m)) fm hm).trans
    (turnWinding_endpoint (g.comp (turnsMultiple m)))
  have hz := shifted_integer_value f (turnWinding g:ℝ) hs m
  apply Int.cast_injective (α:=ℝ)
  push_cast
  dsimp [fm] at hd
  simp only [mul_one,mul_zero] at hd
  exact hd.symm.trans hz

 theorem phaseTurns_sourcePower (c : C(Circle,Punctured)) (m : ℤ) :
    phaseTurns (c.comp (sourcePower m))=(phaseTurns c).comp (turnsMultiple m) := by
  ext t
  simp only [phaseTurns,ContinuousMap.comp_apply,sourcePower,ContinuousMap.coe_mk,
    turnsMultiple,circleParameterMap,circleParameterInverse]
  congr 3
  change (circleParameter t)^m=circleParameter (m • t)
  simp only [circleParameter,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zsmul]

theorem sourcePowerTarget_holds : sourcePowerTarget := by
  intro c m
  change turnWinding (phaseTurns (c.comp (sourcePower m)))=m*turnWinding (phaseTurns c)
  rw [phaseTurns_sourcePower]
  exact turnWinding_comp_multiple (phaseTurns c) m

#print axioms sourcePowerTarget_holds
end Poincare4D.ActualWindingSourcePower
