import R4DStatements

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology
namespace Poincare4D.B7A
open FiniteBranchingPlumbingTower
open Row4Design

abbrev Fiber (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :=
  {v : Vertex Q (d+1) // rootPortOf Q d v = a}

instance fiberFintype (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :
    Fintype (Fiber Q a d) := by classical exact inferInstance

def fiberZero (Q : LevelTree) (a : PortIndex Q 0) : Fiber Q a 0 :=
  ⟨(Q.children 0).symm a, (Q.children 0).apply_symm_apply a⟩

theorem fiberZero_unique (Q : LevelTree) (a : PortIndex Q 0) (v : Fiber Q a 0) :
    v = fiberZero Q a := by
  apply Subtype.ext
  exact (Q.children 0).injective (v.property.trans ((Q.children 0).apply_symm_apply a).symm)

def fiberZeroEquiv (Q : LevelTree) (a : PortIndex Q 0) : Fiber Q a 0 ≃ Unit where
  toFun _ := ()
  invFun _ := fiberZero Q a
  left_inv v := (fiberZero_unique Q a v).symm
  right_inv _ := rfl

abbrev FiberPorts (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :=
  Σ v : Fiber Q a d, Fin (Q.kinkCount (d+1) v.val)

def fiberChildren (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :
    Fiber Q a (d+1) ≃ FiberPorts Q a d where
  toFun v := ⟨⟨(Q.children (d+1) v.val).1, v.property⟩,
    (Q.children (d+1) v.val).2⟩
  invFun p := ⟨(Q.children (d+1)).symm ⟨p.1.val,p.2⟩, by
    change rootPortOf Q d (Q.children (d+1) ((Q.children (d+1)).symm ⟨p.1.val,p.2⟩)).1 = a
    rw [(Q.children (d+1)).apply_symm_apply]
    exact p.1.property⟩
  left_inv v := by apply Subtype.ext; exact (Q.children (d+1)).symm_apply_apply v.val
  right_inv p := by
    apply Sigma.ext
    · apply Subtype.ext; exact congrArg Sigma.fst ((Q.children (d+1)).apply_symm_apply ⟨p.1.val,p.2⟩)
    · have h := (Q.children (d+1)).apply_symm_apply ⟨p.1.val,p.2⟩
      exact (Sigma.mk.inj h).2

def vertexEquiv (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :
    Fin (Fintype.card (Fiber Q a d)) ≃ Fiber Q a d := (Fintype.equivFin _).symm

def tree (Q : LevelTree) (a : PortIndex Q 0) : LevelTree where
  width d := Fintype.card (Fiber Q a d)
  width_zero := by simpa using Fintype.card_congr (fiberZeroEquiv Q a)
  kinkCount d v := Q.kinkCount (d+1) (vertexEquiv Q a d v).val
  sign d v := Q.sign (d+1) (vertexEquiv Q a d v).val
  children d := ((vertexEquiv Q a (d+1)).trans (fiberChildren Q a d)).trans
    (Equiv.sigmaCongr (vertexEquiv Q a d) (fun _ => Equiv.refl _)).symm

abbrev vertex (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) d) : Vertex Q (d+1) := (vertexEquiv Q a d v).val

theorem vertex_mem (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) d) : rootPortOf Q d (vertex Q a d v) = a :=
  (vertexEquiv Q a d v).property

theorem vertex_injective (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :
    Function.Injective (vertex Q a d) :=
  Subtype.val_injective.comp (vertexEquiv Q a d).injective

def portEquiv (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ) :
    PortIndex (tree Q a) d ≃ FiberPorts Q a d :=
  Equiv.sigmaCongr (vertexEquiv Q a d) (fun _ => Equiv.refl _)

@[simp] theorem kinkCount_eq (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) d) :
    (tree Q a).kinkCount d v = Q.kinkCount (d+1) (vertex Q a d v) := rfl

@[simp] theorem sign_eq (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) d) :
    (tree Q a).sign d v = Q.sign (d+1) (vertex Q a d v) := rfl

@[simp] theorem children_parent (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) (d+1)) :
    vertex Q a d ((tree Q a).children d v).1 = (Q.children (d+1) (vertex Q a (d+1) v)).1 := by
  exact congrArg Subtype.val (congrArg Sigma.fst
    ((portEquiv Q a d).apply_symm_apply (fiberChildren Q a d (vertexEquiv Q a (d+1) v))))

@[simp] theorem root_vertex (Q : LevelTree) (a : PortIndex Q 0) :
    vertex Q a 0 (rootVertex (tree Q a)) = (Q.children 0).symm a :=
  congrArg Subtype.val (fiberZero_unique Q a _)

/-- The original port of a restricted port. -/
def port (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (p : PortIndex (tree Q a) d) : PortIndex Q (d+1) :=
  ⟨vertex Q a d p.1,p.2⟩

@[simp] theorem children_comm (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex (tree Q a) (d+1)) :
    port Q a d ((tree Q a).children d v) = Q.children (d+1) (vertex Q a (d+1) v) := by
  exact congrArg (fun p : FiberPorts Q a d => (⟨p.1.val,p.2⟩ : PortIndex Q (d+1)))
    ((portEquiv Q a d).apply_symm_apply (fiberChildren Q a d (vertexEquiv Q a (d+1) v)))

@[simp] theorem child_vertex (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (p : PortIndex (tree Q a) d) :
    vertex Q a (d+1) (((tree Q a).children d).symm p) =
      (Q.children (d+1)).symm (port Q a d p) := by
  apply (Q.children (d+1)).injective
  rw [Equiv.apply_symm_apply, ← children_comm, Equiv.apply_symm_apply]

@[simp] theorem childCount_eq (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (p : PortIndex (tree Q a) d) :
    childCount (tree Q a) d p = childCount Q (d+1) (port Q a d p) := by
  unfold childCount
  rw [kinkCount_eq, child_vertex]

end Poincare4D.B7A
