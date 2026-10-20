import FiniteExpandedComposition
import ConnellySinglePatchExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellyFinitePushAssembly
open DifferentialGeometry.Topology ConnellyExpandedRegions ConnellyFiniteCoverLowering
  ConnellyFiberPush ConnellySinglePatchExtension

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- No new height sequence: take precisely the real value of the existing
interval-valued finiteBoundedDepth used by the expanded-region induction. -/
def stageDepth {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) : B→ℝ :=
  fun b=>(finiteBoundedDepth l hl k b : ℝ)

theorem continuous_stageDepth {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) : Continuous (stageDepth l hl k) :=
  continuous_subtype_val.comp (finiteBoundedDepth l hl k).continuous

theorem stageDepth_mem {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) :
    stageDepth l hl k b∈Icc (-1:ℝ) 0 := (finiteBoundedDepth l hl k b).property

theorem Stage_eq_boundedDepth (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) :
    (Stage e l k : Set (MappingCylinder e))=expandedRegion e (stageDepth l hl k) := rfl

variable (e : C(B,X)) (he : IsClosedEmbedding e) {n : ℕ}
variable (K : Fin n→Set B) (hK : ∀i,IsClosed (K i))
variable (h : ∀i,C(K i×I,X)) (hzero : ∀i (b : K i),h i (b,0)=e b.val)
variable (hh : ∀i,IsClosedEmbedding (h i))
variable (hboundary : ∀i (q : K i×I),h i q∈range e ↔q.2=0)
variable (U : Fin n→Set B) (hU : ∀i,IsOpen (U i)) (hUK : ∀i,U i⊆K i)
variable (hopen : ∀i,IsOpen (h i '' {q : K i×I | q.1.val∈U i ∧ (q.2:ℝ)<1}))
variable (l : Fin n→C(B,ℝ)) (hl : ∀i b,l i b∈Icc (0:ℝ) 1)
variable (hsupport : ∀i b,b∉U i→l i b=0)

/-- One actual finite-indexed step is the existing genuine singlePatchHomeomorph,
followed only by the identity-valued equality of its target with the SAME next
recursive expanded region. No map, graph law, or seam condition is assumed. -/
def oneStepAt (i : Fin n) : Stage e l i.val ≃ₜ Stage e l (i.val+1) := by
  let H := singlePatchHomeomorph e (h i) (hzero i) he (hK i) (hh i) (hboundary i)
    (U i) (hU i) (hUK i) (hopen i)
    (stageDepth l hl i.val) (l i) (continuous_stageDepth l hl i.val) (l i).continuous
    (stageDepth_mem l hl i.val) (hl i) (hsupport i)
  have hd : (fun b=>lowered (stageDepth l hl i.val b) (l i b))=
      (finiteDepth l (i.val+1) : B→ℝ) := by
    funext b
    exact (finiteDepth_succ_of_lt l i.val i.isLt b).symm
  exact H.trans (Homeomorph.setCongr (congrArg (expandedRegion e) hd))

theorem oneStepAt_coe (i : Fin n) (z : Stage e l i.val) :
    (oneStepAt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport i z :
      MappingCylinder e)=
    (singlePatchHomeomorph e (h i) (hzero i) he (hK i) (hh i) (hboundary i)
      (U i) (hU i) (hUK i) (hopen i)
      (stageDepth l hl i.val) (l i) (continuous_stageDepth l hl i.val) (l i).continuous
      (stageDepth_mem l hl i.val) (hl i) (hsupport i) z : MappingCylinder e) := rfl

/-- A total family for the dependent Nat.rec composition. Only indices below n
perform a patch push; after n, the ORIGINAL zero-extended cutoff sequence is
constant and the actual stage equality supplies a literal identity map. -/
def actualStep (k : ℕ) : Stage e l k ≃ₜ Stage e l (k+1) :=
  if hk : k<n then oneStepAt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport ⟨k,hk⟩
  else Homeomorph.setCongr (congrArg (expandedRegion e) (funext fun b=>
    (finiteDepth_succ_of_ge l k (Nat.le_of_not_gt hk) b).symm))

theorem actualStep_of_lt (k : ℕ) (hk : k<n) (z : Stage e l k) :
    (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k z : MappingCylinder e)=
      (oneStepAt e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport ⟨k,hk⟩ z : MappingCylinder e) := by
  rw [actualStep,dite_eq_left hk]

theorem actualStep_of_ge (k : ℕ) (hk : n≤k) (z : Stage e l k) :
    (actualStep e he K hK h hzero hh hboundary U hU hUK hopen l hl hsupport k z : MappingCylinder e)=z := by
  rw [actualStep,dite_eq_right (not_lt.mpr hk)]
  rfl

end Poincare4D.ConnellyFinitePushAssembly
