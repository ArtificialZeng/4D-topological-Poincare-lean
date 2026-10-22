import SourcePowerCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualWindingSourcePower
open ActualIntegerFramingObstruction
local instance : Fact ((0:ℝ)<1) := ⟨one_pos⟩

theorem shifted_integer_at (f : ℝ→ℝ) (n : ℝ)
    (hf : ∀ t:ℝ,f (t+1)=f t+n) (m : ℤ) (t:ℝ) :
    f (t+(m:ℝ))-f t=(m:ℝ)*n := by
  have hh := shifted_integer_value (fun s=>f (t+s)) n
    (fun s=>by simpa only [←add_assoc] using hf (t+s)) m
  simpa only [add_zero] using hh

theorem turnWinding_comp (g h : C(Turns,Turns)) :
    turnWinding (g.comp h)=turnWinding g*turnWinding h := by
  obtain ⟨fg,hg,sg⟩ := exists_whole_lift g
  obtain ⟨fh,hh,sh⟩ := exists_whole_lift h
  let f : C(I,ℝ) := ⟨fun t=>fg (fh (t:ℝ)),
    fg.continuous.comp (fh.continuous.comp continuous_subtype_val)⟩
  have hf (t:I) : ((f t:ℝ):Turns)=(g.comp h) ((t:ℝ):Turns) := by
    change ((fg (fh (t:ℝ)):ℝ):Turns)=g (h ((t:ℝ):Turns))
    rw [hg,hh]
  have hd := (turnLift_independent (g.comp h) f hf).trans (turnWinding_endpoint (g.comp h))
  have he : fh 1=fh 0+(turnWinding h:ℝ) := by simpa only [zero_add] using sh 0
  have hv := shifted_integer_at fg (turnWinding g:ℝ) sg (turnWinding h) (fh 0)
  apply Int.cast_injective (α:=ℝ)
  dsimp [f] at hd
  rw [he] at hd
  rw [←hd,hv]
  push_cast
  ring

def circleTurns (h : C(Circle,Circle)) : C(Turns,Turns) :=
  circleParameterInverse.comp (h.comp circleParameterMap)

theorem phaseTurns_comp (c : C(Circle,Punctured)) (h : C(Circle,Circle)) :
    phaseTurns (c.comp h)=(phaseTurns c).comp (circleTurns h) := by
  ext t
  simp [phaseTurns,circleTurns,circleParameterInverse,circleParameterMap]

theorem circleTurns_phaseInclusion (h : C(Circle,Circle)) :
    circleTurns h=phaseTurns (phaseInclusion.comp h) := by
  ext t
  simp [circleTurns,phaseTurns,circleParameterInverse,circleParameterMap,phase_phaseInclusion]

/-- Actual degree multiplication, with the source circle map measured by the
same original punctured winding definition. -/
theorem integerWinding_comp (c : C(Circle,Punctured)) (h : C(Circle,Circle)) :
    integerWinding (c.comp h)=integerWinding c*integerWinding (phaseInclusion.comp h) := by
  unfold integerWinding
  rw [phaseTurns_comp,turnWinding_comp,circleTurns_phaseInclusion]

#print axioms integerWinding_comp
end Poincare4D.ActualWindingSourcePower
