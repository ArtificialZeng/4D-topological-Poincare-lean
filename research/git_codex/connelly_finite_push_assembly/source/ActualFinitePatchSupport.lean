import ActualFinitePatchSteps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellyFinitePushAssembly
open DifferentialGeometry.Topology ConnellyExpandedRegions ConnellyFiniteCoverLowering
  ConnellyFiberPush ConnellySinglePatchExtension ConnellyLocalAdjoinedCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
variable (e : C(B,X)) (he : IsClosedEmbedding e) {n : ℕ}
variable (K : Fin n→Set B) (hK : ∀i,IsClosed (K i))
variable (h : ∀i,C(K i×I,X)) (hzero : ∀i (b : K i),h i (b,0)=e b.val)
variable (hh : ∀i,IsClosedEmbedding (h i))
variable (hboundary : ∀i (q : K i×I),h i q∈range e ↔q.2=0)
variable (U : Fin n→Set B) (hU : ∀i,IsOpen (U i)) (hUK : ∀i,U i⊆K i)
variable (hopen : ∀i,IsOpen (h i '' {q : K i×I | q.1.val∈U i ∧ (q.2:ℝ)<1}))
variable (l : Fin n→C(B,ℝ)) (hl : ∀i b,l i b∈Icc (0:ℝ) 1)
variable (hsupport : ∀i b,b∉U i→l i b=0)

/-- The actual entire adjoined H range is over the common original support O.
The negative half is included: its retract is the original base e(b), which
equals h(b,0) and hence also belongs to O. -/
theorem adjoined_range_retract_mem (O : Set X)
    (hO : ∀i (q : K i×I),h i q∈O) (i : Fin n)
    (w : MappingCylinder e) (hw : w∈range (adjoinedCollar e (h i) (hzero i))) :
    mappingCylinderRetract e w∈O := by
  have hb (b : K i) : e b.val∈O := by
    rw [←hzero i b]
    exact hO i (b,0)
  have hm (q : K i×I) : h i q∈O ↔ e q.1.val∈O := ⟨fun _=>hb q.1,fun _=>hO i q⟩
  obtain ⟨q,rfl⟩ := hw
  exact (marker_adjoinedCollar e (h i) (hzero i) O hm q).mpr (hb q.1)

theorem oneStepAt_fixed_outside (O : Set X)
    (hO : ∀i (q : K i×I),h i q∈O) (i : Fin n) (z : Stage e l i.val)
    (hz : mappingCylinderRetract e z∉O) :
    (oneStepAt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport i z :
      MappingCylinder e)=z := by
  rw [oneStepAt_coe]
  apply singlePatchHomeomorph_outside
  intro hw
  exact hz (adjoined_range_retract_mem e K h hzero O hO i z hw)

theorem actualStep_fixed_outside (O : Set X)
    (hO : ∀i (q : K i×I),h i q∈O) (k : ℕ) (z : Stage e l k)
    (hz : mappingCylinderRetract e z∉O) :
    (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k z :
      MappingCylinder e)=z := by
  by_cases hk : k<n
  · rw [actualStep_of_lt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k hk]
    exact oneStepAt_fixed_outside e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport
      O hO ⟨k,hk⟩ z hz
  · exact actualStep_of_ge e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport
      k (Nat.le_of_not_gt hk) z

end Poincare4D.ConnellyFinitePushAssembly
