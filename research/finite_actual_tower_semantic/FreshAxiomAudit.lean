import Poincare4D.DoubleCylinderHomotopyEquiv
import DifferentialGeometry.Topology.Collar.Attachment
import DifferentialGeometry.Topology.Attachment.Reparametrization

/-! Generic ordinary-adjunction homotopy equivalence from an actual
product collar. The positive marking is the literal child inclusion.
This research file is checked with the official Lean 4.35.0 environment;
it is deliberately outside the frozen Poincare4D source collection. -/

noncomputable section
set_option synthInstance.maxSize 1024

namespace Poincare4D.FiniteActualTower.CollaredPushout

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

def markedTransport {A B B' X : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace X] (i : A → B) (j : A → B') (f : A → X)
    (h : B ≃ₜ B') (hmark : ∀ a, h (i a) = j a) :
    AdjunctionSpace i f ≃ₜ AdjunctionSpace j f := by
  have he : h ∘ i = j := funext hmark
  subst j
  exact adjunctionHomeomorphOfCellEquiv i f h

theorem markedTransport_cell {A B B' X : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [TopologicalSpace X] (i : A → B) (j : A → B') (f : A → X)
    (h : B ≃ₜ B') (hmark : ∀ a, h (i a) = j a) (b : B) :
    markedTransport i j f h hmark (adjunctionCell i f b) = adjunctionCell j f (h b) := by
  have he : h ∘ i = j := funext hmark
  subst j
  rfl

variable {A B X : Type*} [TopologicalSpace A] [CompactSpace A]
  [TopologicalSpace B] [T2Space B] [TopologicalSpace X]
  (i : C(A, B)) (c : C(A × I, B)) (hc : IsEmbedding c)
  (hzero : ∀ a, c (a, 0) = i a)
  (hopen : IsOpen (c '' {p | (p.2 : ℝ) < 1}))

include c hc hzero hopen in
theorem exists_absorption :
    ∃ h : MappingCylinder i ≃ₜ B,
      ∀ a, h (MappingCylinderHomotopy.freeEnd i a) = i a := by
  obtain ⟨h, _, hp⟩ := Collar.exists_attachment_homeomorph i
    (ε := 1) (δ := 1) (a := 1 / 4) (by norm_num) (by norm_num) le_rfl c hc hzero hopen
  refine ⟨h, fun a => ?_⟩
  change h (mappingCylinderProduct i (a, 1)) = i a
  rw [hp]
  convert hzero a using 1
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    norm_num

def absorption : MappingCylinder i ≃ₜ B :=
  (exists_absorption i c hc hzero hopen).choose

theorem absorption_freeEnd (a : A) :
    absorption i c hc hzero hopen (MappingCylinderHomotopy.freeEnd i a) = i a :=
  (exists_absorption i c hc hzero hopen).choose_spec a

def childMap (f : C(A, X)) : C(B, AdjunctionSpace i f) :=
  ⟨adjunctionCell i f, continuous_adjunctionCell i f⟩

def comparison (f : C(A, X)) :
    DoubleCylinderHomotopyEquiv.Span i f ≃ₜ AdjunctionSpace i f :=
  markedTransport
    (MappingCylinderHomotopy.freeEnd i) i f (absorption i c hc hzero hopen)
      (absorption_freeEnd i c hc hzero hopen)

theorem comparison_cell (f : C(A, X)) (q : MappingCylinder i) :
    comparison i c hc hzero hopen f (DoubleCylinderHomotopyEquiv.cell i f q) =
      childMap i f (absorption i c hc hzero hopen q) :=
  markedTransport_cell _ _ _ _ _ q

def rescalingEquiv : B ≃ₕ B :=
  (MappingCylinderHomotopy.originalEquiv i).symm.trans
    (absorption i c hc hzero hopen).toHomotopyEquiv

def throughCylinder (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    B ≃ₕ AdjunctionSpace i e.toFun :=
  (DoubleCylinderHomotopyEquiv.childEquiv i e hf).trans
    (comparison i c hc hzero hopen e.toFun).toHomotopyEquiv

theorem throughCylinder_apply (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (b : B) :
    throughCylinder i c hc hzero hopen e hf b =
      childMap i e.toFun (rescalingEquiv i c hc hzero hopen b) :=
  comparison_cell i c hc hzero hopen e.toFun (mappingCylinderOriginal i b)

def candidate (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    B ≃ₕ AdjunctionSpace i e.toFun :=
  (rescalingEquiv i c hc hzero hopen).symm.trans
    (throughCylinder i c hc hzero hopen e hf)

theorem candidate_homotopic_child (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    (candidate i c hc hzero hopen e hf).toFun.Homotopic (childMap i e.toFun) := by
  let a := rescalingEquiv i c hc hzero hopen
  let f := childMap i e.toFun
  have he : (candidate i c hc hzero hopen e hf).toFun = f.comp (a.toFun.comp a.invFun) := by
    ext b
    exact throughCylinder_apply i c hc hzero hopen e hf (a.invFun b)
  rw [he]
  simpa only [ContinuousMap.comp_id] using (Homotopic.refl f).comp a.right_inv

/-- An actual product collar and an actual closed embedded equivalence on
the other leg suffice. Its forward map is the literal ordinary child map. -/
def childEquiv (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    B ≃ₕ AdjunctionSpace i e.toFun := by
  let d := candidate i c hc hzero hopen e hf
  have h := (candidate_homotopic_child i c hc hzero hopen e hf).symm
  exact {
    toFun := childMap i e.toFun
    invFun := d.invFun
    left_inv := ((Homotopic.refl d.invFun).comp h).trans d.left_inv
    right_inv := (h.comp (Homotopic.refl d.invFun)).trans d.right_inv }

theorem childEquiv_apply (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (b : B) :
    childEquiv i c hc hzero hopen e hf b = adjunctionCell i e.toFun b := rfl

end Poincare4D.FiniteActualTower.CollaredPushout

#print axioms Poincare4D.FiniteActualTower.CollaredPushout.markedTransport
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.markedTransport_cell
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.exists_absorption
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.absorption_freeEnd
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.comparison
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.comparison_cell
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.rescalingEquiv
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.throughCylinder_apply
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.candidate_homotopic_child
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.childEquiv
#print axioms Poincare4D.FiniteActualTower.CollaredPushout.childEquiv_apply
