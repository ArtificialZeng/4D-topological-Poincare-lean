import ConnellyExpandedRegions
import ConnellyFiniteLowering

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace Poincare4D.ConnellyFinitePushAssembly
open DifferentialGeometry.Topology ConnellyExpandedRegions ConnellyFiniteCoverLowering

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]

/-- The actual expanded regions for the previously proved recursive finite depth. -/
abbrev Stage (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ)) (k : ℕ) :=
  expandedRegion e (finiteDepth l k)

def stageGraph (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (k : ℕ) (b : B) : Stage e l k :=
  ⟨graphPoint e (finiteDepth l k) (finiteDepth_mem l hl k) b,
    graphPoint_mem e _ (finiteDepth_mem l hl k) b⟩

/-- A dependent composition of genuine homeomorphisms of the actual regions.
This intermediate lemma accepts step maps; the final packet constructs them
from actual local collar data via singlePatchHomeomorph. -/
def composePrefix (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (step : ∀k,Stage e l k ≃ₜ Stage e l (k+1)) : ∀k,Stage e l 0 ≃ₜ Stage e l k :=
  Nat.rec (motive:=fun k=>Stage e l 0 ≃ₜ Stage e l k)
    (Homeomorph.refl _) (fun k previous=>previous.trans (step k))

@[simp] theorem prefix_zero (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (step : ∀k,Stage e l k ≃ₜ Stage e l (k+1)) (z : Stage e l 0) :
    composePrefix e l step 0 z=z := rfl

theorem prefix_succ (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (step : ∀k,Stage e l k ≃ₜ Stage e l (k+1)) (k : ℕ) (z : Stage e l 0) :
    composePrefix e l step (k+1) z=step k (composePrefix e l step k z) := rfl

theorem prefix_graph (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (hl : ∀i b,l i b∈Icc (0:ℝ) 1)
    (step : ∀k,Stage e l k ≃ₜ Stage e l (k+1))
    (hg : ∀k b,step k (stageGraph e l hl k b)=stageGraph e l hl (k+1) b)
    (k : ℕ) (b : B) :
    composePrefix e l step k (stageGraph e l hl 0 b)=stageGraph e l hl k b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prefix_succ,ih,hg]

theorem prefix_marked_iff (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (step : ∀k,Stage e l k ≃ₜ Stage e l (k+1)) (E : Set X)
    (hm : ∀k (z : Stage e l k),
      mappingCylinderRetract e (step k z)∈E ↔ mappingCylinderRetract e z∈E)
    (k : ℕ) (z : Stage e l 0) :
    mappingCylinderRetract e (composePrefix e l step k z)∈E ↔ mappingCylinderRetract e z∈E := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefix_succ]
    exact (hm k _).trans ih

theorem prefix_fixed_outside (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ))
    (step : ∀k,Stage e l k ≃ₜ Stage e l (k+1)) (O : Set X)
    (hf : ∀k (z : Stage e l k), mappingCylinderRetract e z∉O →
      (step k z : MappingCylinder e)=z)
    (k : ℕ) (z : Stage e l 0) (hz : mappingCylinderRetract e z∉O) :
    (composePrefix e l step k z : MappingCylinder e)=z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefix_succ]
    exact (hf k _ (by simpa only [ih] using hz)).trans ih

/-- The initial region is the literal original X, not a hypothetical new source. -/
def initialRegionHomeomorph (e : C(B,X)) {n : ℕ} (l : Fin n→C(B,ℝ)) :
    X ≃ₜ Stage e l 0 :=
  (isClosedEmbedding_mappingCylinderOriginal e).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (expandedRegion_zero e).symm)

@[simp] theorem initialRegionHomeomorph_coe (e : C(B,X)) {n : ℕ}
    (l : Fin n→C(B,ℝ)) (x : X) :
    (initialRegionHomeomorph e l x : MappingCylinder e)=mappingCylinderOriginal e x := rfl

theorem initialRegionHomeomorph_graph (e : C(B,X)) {n : ℕ}
    (l : Fin n→C(B,ℝ)) (hl : ∀i b,l i b∈Icc (0:ℝ) 1) (b : B) :
    initialRegionHomeomorph e l (e b)=stageGraph e l hl 0 b := by
  apply Subtype.ext
  exact (graphPoint_zero e b).symm

/-- The actual supplied peak cover and proved recursive termination imply
that the LAST literal expanded region is the whole SAME mapping cylinder. -/
theorem terminalStage_eq_univ (e : C(B,X)) {n : ℕ}
    (l : Fin n→C(B,ℝ)) (hp : ∀b,∃i,l i b=1) :
    (Stage e l n : Set (MappingCylinder e))=univ := by
  have hfun : (finiteDepth l n : B→ℝ)=(fun _=>-1) :=
    funext (finiteDepth_terminal l hp)
  change expandedRegion e (finiteDepth l n)=univ
  rw [hfun,expandedRegion_neg_one]

def terminalRegionHomeomorph (e : C(B,X)) {n : ℕ}
    (l : Fin n→C(B,ℝ)) (hp : ∀b,∃i,l i b=1) : Stage e l n ≃ₜ MappingCylinder e :=
  (Homeomorph.setCongr (terminalStage_eq_univ e l hp)).trans (Homeomorph.Set.univ _)

@[simp] theorem terminalRegionHomeomorph_coe (e : C(B,X)) {n : ℕ}
    (l : Fin n→C(B,ℝ)) (hp : ∀b,∃i,l i b=1) (z : Stage e l n) :
    terminalRegionHomeomorph e l hp z=(z:MappingCylinder e) := rfl

theorem terminalRegionHomeomorph_graph (e : C(B,X)) {n : ℕ}
    (l : Fin n→C(B,ℝ)) (hl : ∀i b,l i b∈Icc (0:ℝ) 1)
    (hp : ∀b,∃i,l i b=1) (b : B) :
    terminalRegionHomeomorph e l hp (stageGraph e l hl n b)=mappingCylinderProduct e (b,1) := by
  apply congrArg (mappingCylinderProduct e)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change -finiteDepth l n b=1
    rw [finiteDepth_terminal l hp]
    norm_num

end Poincare4D.ConnellyFinitePushAssembly
