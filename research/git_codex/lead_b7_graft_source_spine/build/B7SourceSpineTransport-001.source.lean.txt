import B7SourceSpineTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount)
open PlacementContractR3
open FiniteKinkCore (SourceDisk coreDisk)

abbrev CylinderParameter (q : ℕ) :=
  sphere (0 : ℂ) (FiniteKinkPorts.outerRadius q) × unitInterval

/-- Only the count changes in the type of the disk parameter. -/
def coreParameterCast {r s : ℕ} (h : r = s) (x : SourceDisk r) : SourceDisk s :=
  h ▸ x

/-- Transport of the generator sphere radius with the same cylinder height. -/
def cylinderParameterCast {r s : ℕ} (h : r = s) (z : CylinderParameter r) :
    CylinderParameter s :=
  h ▸ z

theorem coreParameterCast_val {r s : ℕ} (h : r = s) (x : SourceDisk r) :
    (coreParameterCast h x).val = x.val := by
  cases h
  rfl

theorem cylinderParameterCast_coordinates {r s : ℕ} (h : r = s) (z : CylinderParameter r) :
    ((cylinderParameterCast h z).1.val, (cylinderParameterCast h z).2) = (z.1.val, z.2) := by
  cases h
  rfl

theorem coreDisk_cast {s t : Signature} (h : s = t) (x : SourceDisk s.1) :
    blockCast h (coreDisk s.2 x) =
      coreDisk t.2 (coreParameterCast (congrArg Sigma.fst h) x) := by
  cases h
  rfl

/-- The actual local cylinder, including its explicit marking and collapse, is
unchanged after transporting the signature, generator index and sphere radius. -/
theorem localConnecting_cast {s t : Signature} (h : s = t) {k : Fin s.1} {l : Fin t.1}
    (hk : k.val = l.val) {r u : ℕ} (hr : r = u) (z : CylinderParameter r) :
    blockCast h (B7A.localConnecting s.2 k r z) =
      B7A.localConnecting t.2 l u (cylinderParameterCast hr z) := by
  cases h
  cases hr
  have hl : k = l := Fin.ext hk
  subst l
  rfl

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)

theorem into_coreDisk (a : PortIndex Q 0) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex (T a) d) (x : SourceDisk ((T a).kinkCount d v)) :
    into Q T a n (blockIn (T a) n d hd v (coreDisk ((T a).sign d v) x)) =
      blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (vertex Q T a d v)
        (coreDisk ((tree Q T).sign (d+1) (vertex Q T a d v))
          (coreParameterCast (kinkCount_vertex Q T a d v).symm x)) := by
  rw [into_block]
  exact congrArg (blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (vertex Q T a d v))
    (coreDisk_cast (signature_vertex Q T a d v).symm x)

theorem into_localConnecting (a : PortIndex Q 0) (n d : ℕ) (hd : d ≤ n)
    (p : PortIndex (T a) d) (z : CylinderParameter (childCount (T a) d p)) :
    into Q T a n (blockIn (T a) n d hd p.1 (B7A.localConnecting ((T a).sign d p.1)
      p.2 (childCount (T a) d p) z)) =
      blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (port Q T a d p).1
        (B7A.localConnecting ((tree Q T).sign (d+1) (port Q T a d p).1)
          (port Q T a d p).2 (childCount (tree Q T) (d+1) (port Q T a d p))
          (cylinderParameterCast (childCount_port Q T a d p).symm z)) := by
  rw [into_block]
  exact congrArg (blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (port Q T a d p).1)
    (localConnecting_cast (signature_vertex Q T a d p.1).symm
      (port_index_val Q T a d p).symm (childCount_port Q T a d p).symm z)

private theorem coreParameterCast_range {r s : ℕ} {X : Type} (h : r = s) (f : SourceDisk s → X) :
    range (fun x => f (coreParameterCast h x)) = range f := by
  cases h
  rfl

theorem cylinderParameterCast_range {r s : ℕ} {X : Type} (h : r = s) (f : CylinderParameter s → X) :
    range (fun z => f (cylinderParameterCast h z)) = range f := by
  cases h
  rfl

theorem image_coreRange (a : PortIndex Q 0) (n d : ℕ) (hd : d ≤ n) (v : Vertex (T a) d) :
    into Q T a n '' B7A.coreRange (T a) n d hd v =
      B7A.coreRange (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (vertex Q T a d v) := by
  unfold B7A.coreRange
  rw [← range_comp']
  simp only [ContinuousMap.comp_apply, into_coreDisk]
  exact coreParameterCast_range (kinkCount_vertex Q T a d v).symm
    ((blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (vertex Q T a d v)).comp
      (coreDisk ((tree Q T).sign (d+1) (vertex Q T a d v))))

theorem image_cylinderRange (a : PortIndex Q 0) (n d : ℕ) (hd : d ≤ n) (p : PortIndex (T a) d) :
    into Q T a n '' B7A.cylinderRange (T a) n d hd p =
      B7A.cylinderRange (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (port Q T a d p) := by
  unfold B7A.cylinderRange
  rw [← range_comp']
  simp only [ContinuousMap.comp_apply, into_localConnecting]
  exact cylinderParameterCast_range (childCount_port Q T a d p).symm
    ((blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd) (port Q T a d p).1).comp
      (B7A.localConnecting ((tree Q T).sign (d+1) (port Q T a d p).1)
        (port Q T a d p).2 (childCount (tree Q T) (d+1) (port Q T a d p))))

end Poincare4D.B7GraftSource
