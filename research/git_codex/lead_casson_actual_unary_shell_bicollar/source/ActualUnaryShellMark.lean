import ActualUnaryShellDeformationBasic

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function
open scoped unitInterval ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase)

def unaryShellEarlierIncl (T : LevelTree) (b : End T) (d e : ℕ) :
    C(signedFiniteShell T b d e,signedFiniteShell T b d (e+1)) :=
  ContinuousMap.inclusion (fun _ h => (signedFiniteShell_succ T b d e).symm ▸ Or.inl h)

def unaryShellLaterIncl (T : LevelTree) (b : End T) (d e : ℕ) :
    C(signedClosedShell T b (d+e+1),signedFiniteShell T b d (e+1)) :=
  ContinuousMap.inclusion (fun _ h => (signedFiniteShell_succ T b d e).symm ▸ Or.inr h)

private theorem shellLast_subset_prefix (T : LevelTree) (b : End T) (d e : ℕ) :
    signedClosedShell T b (d+e) ⊆ signedFiniteShell T b d e := by
  intro x hx
  rw [signedFiniteShell_eq_union]
  exact mem_iUnion.mpr ⟨Fin.last e,hx⟩

/-- The physical point of the same marked shared torus on both shells. -/
def unaryShellPhysicalMark (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(InnerBoundaryParameters,Parameters) :=
  ⟨fun p => (signedClosedShellInnerMark T b (d+e) W.unary p).val,
    continuous_subtype_val.comp (signedClosedShellInnerMark T b (d+e) W.unary).continuous⟩

theorem unaryShellPhysicalMark_in_earlier (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (p : InnerBoundaryParameters) :
    unaryShellPhysicalMark T b d e W p ∈ signedFiniteShell T b d e :=
  shellLast_subset_prefix T b d e (signedClosedShellInnerMark T b (d+e) W.unary p).property

theorem unaryShellPhysicalMark_in_later (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (p : InnerBoundaryParameters) :
    unaryShellPhysicalMark T b d e W p ∈ signedClosedShell T b (d+e+1) :=
  (adjacentSignedShellOuterMark T b (d+e) W.unary p).property

/-- The exact pointwise shared marking in the actual finite shell union. -/
def unaryShellMarkedTotal (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(InnerBoundaryParameters,signedFiniteShell T b d (e+1)) :=
  ⟨fun p => ⟨unaryShellPhysicalMark T b d e W p,
    (signedFiniteShell_succ T b d e).symm ▸ Or.inl (unaryShellPhysicalMark_in_earlier T b d e W p)⟩,
    (unaryShellPhysicalMark T b d e W).continuous.subtype_mk _⟩

theorem unaryShellMarkedTotal_in_overlap (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) (p : InnerBoundaryParameters) :
    unaryShellMarkedTotal T b d e W p ∈
      unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W := by
  let x := unaryShellMarkedTotal T b d e W p
  have hL : x.val ∈ signedFiniteShell T b d e := unaryShellPhysicalMark_in_earlier T b d e W p
  have hR : x.val ∈ signedClosedShell T b (d+e+1) := unaryShellPhysicalMark_in_later T b d e W p
  exact ⟨earlierShell_mem_unaryShellCoverLeft T b d e W (x := x) hL,
    laterShell_mem_unaryShellCoverRight T b d e W (x := x) hR⟩

def unaryShellMarkIntoOverlap (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    C(InnerBoundaryParameters,↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _)) :=
  ⟨fun p => ⟨unaryShellMarkedTotal T b d e W p,unaryShellMarkedTotal_in_overlap T b d e W p⟩,
    (unaryShellMarkedTotal T b d e W).continuous.subtype_mk _⟩

end Poincare4D.ActualFrontier
