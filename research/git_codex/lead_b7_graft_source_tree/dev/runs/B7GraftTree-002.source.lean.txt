import B7ATree

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)

/-- At positive depth `d+1`, a vertex is a depth-`d` vertex of its indexed child. -/
abbrev RawVertex (d : ℕ) := Σ a : PortIndex Q 0, Vertex (T a) d

def vertexEquiv (d : ℕ) : Fin (Fintype.card (RawVertex Q T d)) ≃ RawVertex Q T d :=
  (Fintype.equivFin _).symm

def width : ℕ → ℕ
  | 0 => Q.width 0
  | d+1 => Fintype.card (RawVertex Q T d)

def kinkCount : (d : ℕ) → Fin (width Q T d) → ℕ
  | 0, v => Q.kinkCount 0 v
  | d+1, v =>
    let w := vertexEquiv Q T d v
    (T w.1).kinkCount d w.2

def sign : (d : ℕ) → (v : Fin (width Q T d)) → Fin (kinkCount Q T d v) → Bool
  | 0, v => Q.sign 0 v
  | d+1, v =>
    let w := vertexEquiv Q T d v
    (T w.1).sign d w.2

/-- Every original root port receives exactly its own child's unique root. -/
def rootChildren : RawVertex Q T 0 ≃ PortIndex Q 0 where
  toFun w := w.1
  invFun a := ⟨a, rootVertex (T a)⟩
  left_inv := by
    rintro ⟨a,v⟩
    rw [rootVertex_unique (T a) v]
  right_inv _ := rfl

def positivePorts (d : ℕ) :
    (Σ v : Fin (width Q T (d+1)), Fin (kinkCount Q T (d+1) v)) ≃
      (Σ a : PortIndex Q 0, PortIndex (T a) d) :=
  (Equiv.sigmaCongr (vertexEquiv Q T d) (fun _ => Equiv.refl _)).trans
    (Equiv.sigmaAssoc (fun a v => Fin ((T a).kinkCount d v)))

def tree : LevelTree where
  width := width Q T
  width_zero := Q.width_zero
  kinkCount := kinkCount Q T
  sign := sign Q T
  children
    | 0 => (vertexEquiv Q T 0).trans (rootChildren Q T)
    | d+1 => ((vertexEquiv Q T (d+1)).trans
        (Equiv.sigmaCongrRight (fun a => (T a).children d))).trans (positivePorts Q T d).symm

/-- The depth-zero ports, with the original vertex and kink indices. -/
def rootPortEquiv : PortIndex Q 0 ≃ PortIndex (tree Q T) 0 :=
  Equiv.refl _

theorem rootVertex_eq : rootVertex (tree Q T) = rootVertex Q := by
  apply Fin.ext
  rfl

theorem rootKinks_eq : CoreCassonTarget.rootKinks (tree Q T) = CoreCassonTarget.rootKinks Q :=
  congrArg (Q.kinkCount 0) (rootVertex_eq Q T)

/-- Embed a child vertex into the next depth of the graft. -/
def vertex (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d) :
    Vertex (tree Q T) (d+1) :=
  (vertexEquiv Q T d).symm ⟨a,v⟩

@[simp] theorem vertexEquiv_vertex (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d) :
    vertexEquiv Q T d (vertex Q T a d v) = ⟨a,v⟩ :=
  (vertexEquiv Q T d).apply_symm_apply _

@[simp] theorem kinkCount_vertex (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d) :
    (tree Q T).kinkCount (d+1) (vertex Q T a d v) = (T a).kinkCount d v :=
  congrArg (fun w : RawVertex Q T d => (T w.1).kinkCount d w.2) (vertexEquiv_vertex Q T a d v)

/-- The full block signature, retaining the dependence of signs on the count. -/
abbrev Signature := Σ n : ℕ, Fin n → Bool

def signature (S : LevelTree) (d : ℕ) (v : Vertex S d) : Signature :=
  ⟨S.kinkCount d v, S.sign d v⟩

@[simp] theorem signature_vertex (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d) :
    signature (tree Q T) (d+1) (vertex Q T a d v) = signature (T a) d v :=
  congrArg (fun w : RawVertex Q T d => signature (T w.1) d w.2)
    (vertexEquiv_vertex Q T a d v)

private theorem signature_sign {s t : Signature} (h : s = t) (k : Fin t.1) :
    s.2 (Fin.cast (congrArg Sigma.fst h).symm k) = t.2 k := by
  cases h
  rfl

@[simp] theorem sign_vertex (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d)
    (k : Fin ((T a).kinkCount d v)) :
    (tree Q T).sign (d+1) (vertex Q T a d v)
      (Fin.cast (kinkCount_vertex Q T a d v).symm k) = (T a).sign d v k :=
  signature_sign (signature_vertex Q T a d v) k

def port (a : PortIndex Q 0) (d : ℕ) (p : PortIndex (T a) d) :
    PortIndex (tree Q T) (d+1) :=
  (positivePorts Q T d).symm ⟨a,p⟩

@[simp] theorem positivePorts_port (a : PortIndex Q 0) (d : ℕ) (p : PortIndex (T a) d) :
    positivePorts Q T d (port Q T a d p) = ⟨a,p⟩ :=
  (positivePorts Q T d).apply_symm_apply _

@[simp] theorem port_parent (a : PortIndex Q 0) (d : ℕ) (p : PortIndex (T a) d) :
    (port Q T a d p).1 = vertex Q T a d p.1 := rfl

theorem port_index_val (a : PortIndex Q 0) (d : ℕ) (p : PortIndex (T a) d) :
    (port Q T a d p).2.val = p.2.val :=
  congrArg (fun w : Σ b : PortIndex Q 0, PortIndex (T b) d => w.2.2.val)
    (positivePorts_port Q T a d p)

@[simp] theorem children_root (a : PortIndex Q 0) (v : Vertex (T a) 0) :
    (tree Q T).children 0 (vertex Q T a 0 v) = rootPortEquiv Q T a :=
  congrArg Sigma.fst (vertexEquiv_vertex Q T a 0 v)

@[simp] theorem children_comm (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) (d+1)) :
    (tree Q T).children (d+1) (vertex Q T a (d+1) v) =
      port Q T a d ((T a).children d v) := by
  change (positivePorts Q T d).symm
      ((Equiv.sigmaCongrRight (fun b => (T b).children d))
        (vertexEquiv Q T (d+1) (vertex Q T a (d+1) v))) = _
  rw [vertexEquiv_vertex]
  rfl

@[simp] theorem children_parent (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) (d+1)) :
    ((tree Q T).children (d+1) (vertex Q T a (d+1) v)).1 =
      vertex Q T a d ((T a).children d v).1 :=
  congrArg Sigma.fst (children_comm Q T a d v)

@[simp] theorem child_vertex (a : PortIndex Q 0) (d : ℕ) (p : PortIndex (T a) d) :
    ((tree Q T).children (d+1)).symm (port Q T a d p) =
      vertex Q T a (d+1) (((T a).children d).symm p) := by
  apply ((tree Q T).children (d+1)).injective
  rw [Equiv.apply_symm_apply, children_comm, Equiv.apply_symm_apply]

@[simp] theorem childCount_port (a : PortIndex Q 0) (d : ℕ) (p : PortIndex (T a) d) :
    childCount (tree Q T) (d+1) (port Q T a d p) = childCount (T a) d p := by
  unfold childCount
  rw [child_vertex, kinkCount_vertex]

@[simp] theorem entrance_vertex (a : PortIndex Q 0) :
    ((tree Q T).children 0).symm (rootPortEquiv Q T a) =
      vertex Q T a 0 (rootVertex (T a)) :=
  rfl

@[simp] theorem entrance_childCount (a : PortIndex Q 0) :
    childCount (tree Q T) 0 (rootPortEquiv Q T a) = CoreCassonTarget.rootKinks (T a) :=
  kinkCount_vertex Q T a 0 (rootVertex (T a))

theorem rootPortOf_vertex (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d) :
    Row4Design.rootPortOf (tree Q T) d (vertex Q T a d v) = rootPortEquiv Q T a := by
  induction d with
  | zero => exact children_root Q T a v
  | succ d ih =>
    change Row4Design.rootPortOf (tree Q T) d
      ((tree Q T).children (d+1) (vertex Q T a (d+1) v)).1 = _
    rw [children_parent, ih]

end Poincare4D.B7GraftSource
