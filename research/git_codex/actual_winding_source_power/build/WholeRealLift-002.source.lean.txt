import SourcePowerTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualWindingSourcePower
open ActualIntegerFramingObstruction
local instance : Fact ((0:ℝ)<1) := ⟨one_pos⟩

theorem exists_whole_lift (g : C(Turns,Turns)) :
    ∃ f : C(ℝ,ℝ), (∀ t:ℝ,((f t:ℝ):Turns)=g (t:Turns)) ∧
      (∀ t:ℝ,f (t+1)=f t+(turnWinding g:ℝ)) := by
  let g0 : C(ℝ,Turns) := ⟨fun t=>g (t:Turns),
    g.continuous.comp (AddCircle.continuous_mk' (1:ℝ))⟩
  obtain ⟨f,⟨hf0,hf⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    g0 0 (initialTurn g) (by simpa [g0] using initialTurn_spec g)
  have hfl (t:ℝ) : ((f t:ℝ):Turns)=g (t:Turns) := congrFun hf t
  let fI : C(I,ℝ) := ⟨fun t=>f (t:ℝ),f.continuous.comp continuous_subtype_val⟩
  have hn : f 1-f 0=(turnWinding g:ℝ) :=
    (turnLift_independent g fI (fun t=>hfl t)).trans (turnWinding_endpoint g)
  have hcast : (((turnWinding g:ℤ):ℝ):Turns)=0 := by simp
  have he : ((↑):ℝ→Turns) ∘ (fun t=>f (t+1)) =
      ((↑):ℝ→Turns) ∘ (fun t=>f t+(turnWinding g:ℝ)) := by
    funext t
    change ((f (t+1):ℝ):Turns)=((f t+(turnWinding g:ℝ):ℝ):Turns)
    rw [AddCircle.coe_add,hcast,add_zero,hfl,hfl]
    simp
  have hc := (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
    (f.continuous.comp (continuous_id.add continuous_const))
    (f.continuous.add continuous_const) he 0 (by change f (0+1)=f 0+(turnWinding g:ℝ); rw [zero_add]; linarith)
  exact ⟨f,hfl,fun t=>congrFun hc t⟩

#print axioms exists_whole_lift
end Poincare4D.ActualWindingSourcePower
