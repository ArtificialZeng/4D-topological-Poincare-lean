import ActualFinitePatchSupport
import ConnellyPatchGraphAndMarkers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellyFinitePushAssembly
open DifferentialGeometry.Topology ConnellyExpandedRegions ConnellyFiniteCoverLowering
  ConnellyFiberPush ConnellySinglePatchExtension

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

theorem oneStepAt_graph (i : Fin n) (b : B) :
    oneStepAt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport i
      (stageGraph e l hl i.val b)=stageGraph e l hl (i.val+1) b := by
  apply Subtype.ext
  rw [oneStepAt_coe]
  have hg := singlePatchHomeomorph_graphPoint e (h i) (hzero i) he (hK i) (hh i) (hboundary i)
    (stageDepth l hl i.val) (l i) (continuous_stageDepth l hl i.val) (l i).continuous
    (stageDepth_mem l hl i.val) (hl i) (U i) (hU i) (hUK i) (hopen i) (hsupport i) b
  refine hg.trans ?_
  apply congrArg (mappingCylinderProduct e)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change -lowered (stageDepth l hl i.val b) (l i b)= -finiteDepth l (i.val+1) b
    exact congrArg Neg.neg (finiteDepth_succ_of_lt l i.val i.isLt b).symm

theorem actualStep_graph (k : ℕ) (b : B) :
    actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k
      (stageGraph e l hl k b)=stageGraph e l hl (k+1) b := by
  apply Subtype.ext
  by_cases hk : k<n
  · rw [actualStep_of_lt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k hk]
    exact congrArg Subtype.val
      (oneStepAt_graph e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport ⟨k,hk⟩ b)
  · rw [actualStep_of_ge e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport
      k (Nat.le_of_not_gt hk)]
    apply congrArg (mappingCylinderProduct e)
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact congrArg Neg.neg (finiteDepth_succ_of_ge l k (Nat.le_of_not_gt hk) b).symm

theorem oneStepAt_marked_iff (E : Set X)
    (hE : ∀i (q : K i×I),h i q∈E ↔ e q.1.val∈E)
    (i : Fin n) (z : Stage e l i.val) :
    mappingCylinderRetract e
      (oneStepAt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport i z)∈E ↔
      mappingCylinderRetract e z∈E := by
  rw [oneStepAt_coe]
  exact singlePatchHomeomorph_marked_iff e (h i) (hzero i) he (hK i) (hh i) (hboundary i)
    (stageDepth l hl i.val) (l i) (continuous_stageDepth l hl i.val) (l i).continuous
    (stageDepth_mem l hl i.val) (hl i) (U i) (hU i) (hUK i) (hopen i) (hsupport i) E (hE i) z

theorem actualStep_marked_iff (E : Set X)
    (hE : ∀i (q : K i×I),h i q∈E ↔ e q.1.val∈E)
    (k : ℕ) (z : Stage e l k) :
    mappingCylinderRetract e
      (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k z)∈E ↔
      mappingCylinderRetract e z∈E := by
  by_cases hk : k<n
  · rw [actualStep_of_lt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k hk]
    exact oneStepAt_marked_iff e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport
      E hE ⟨k,hk⟩ z
  · rw [actualStep_of_ge e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport
      k (Nat.le_of_not_gt hk)]

/-- The actual finite Connelly homeomorphism. Every step is constructed from
the given genuine local collar patches by singlePatchHomeomorph. The source
is literally X; the target is the SAME MappingCylinder e. Its terminal depth
is proved from the supplied actual peak cutoffs, not assumed as an extra input. -/
def finitePushHomeomorph (hpeak : ∀b,∃i,l i b=1) : X ≃ₜ MappingCylinder e :=
  ((initialRegionHomeomorph e l).trans
    (composePrefix e l
      (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport) n)).trans
    (terminalRegionHomeomorph e l hpeak)

theorem finitePushHomeomorph_graph (hpeak : ∀b,∃i,l i b=1) (b : B) :
    finitePushHomeomorph e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport hpeak (e b)=
      mappingCylinderProduct e (b,1) := by
  change terminalRegionHomeomorph e l hpeak
    (composePrefix e l
      (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport) n
      (initialRegionHomeomorph e l (e b)))=_
  rw [initialRegionHomeomorph_graph e l hl b]
  rw [prefix_graph e l hl _
    (actualStep_graph e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport)]
  exact terminalRegionHomeomorph_graph e l hl hpeak b

theorem finitePushHomeomorph_fixed_outside (hpeak : ∀b,∃i,l i b=1)
    (O : Set X) (hO : ∀i (q : K i×I),h i q∈O) (x : X) (hx : x∉O) :
    finitePushHomeomorph e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport hpeak x=
      mappingCylinderOriginal e x := by
  change (composePrefix e l
    (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport) n
    (initialRegionHomeomorph e l x) : MappingCylinder e)=_
  exact (prefix_fixed_outside e l _ O
    (actualStep_fixed_outside e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport O hO)
    n (initialRegionHomeomorph e l x) hx).trans (initialRegionHomeomorph_coe e l x)

theorem finitePushHomeomorph_marked_iff (hpeak : ∀b,∃i,l i b=1)
    (E : Set X) (hE : ∀i (q : K i×I),h i q∈E ↔ e q.1.val∈E) (x : X) :
    mappingCylinderRetract e
      (finitePushHomeomorph e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport hpeak x)∈E ↔
      x∈E := by
  change mappingCylinderRetract e
    (composePrefix e l
      (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport) n
      (initialRegionHomeomorph e l x))∈E ↔ x∈E
  exact prefix_marked_iff e l _ E
    (actualStep_marked_iff e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport E hE)
    n (initialRegionHomeomorph e l x)

end Poincare4D.ConnellyFinitePushAssembly
