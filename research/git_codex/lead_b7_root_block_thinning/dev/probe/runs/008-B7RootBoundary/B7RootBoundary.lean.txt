import B7CylinderMotion
import B7AdjustedChildFamily

/-! The simultaneous angular motion on the actual positive root face. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7Thinning
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex rootVertex_unique)
open PlacementContractR3 (Stage blockIn rootMark)
open PlacementContract (Block negativeFace positiveFace PositiveBoundary)
open SmoothStageLead SeamCompression B7BBranch

abbrev RootSign (Q : LevelTree) := Q.sign 0 (rootVertex Q)
abbrev RootBlock (Q : LevelTree) := Block (RootSign Q)
abbrev RootBoundary (Q : LevelTree) := FiniteKinkBoundary.boundarySet (RootSign Q)
abbrev RootPositive (Q : LevelTree) := PositiveBoundary (RootSign Q)
abbrev RootPort (Q : LevelTree) := Fin (Q.kinkCount 0 (rootVertex Q))

def rootPort (Q : LevelTree) (k : RootPort Q) : PortIndex Q 0 := ⟨rootVertex Q, k⟩

theorem rootPort_surjective (Q : LevelTree) : Function.Surjective (rootPort Q) := by
  rintro ⟨v,k⟩
  have hv := rootVertex_unique Q v
  subst v
  exact ⟨k,rfl⟩

def rootIn (Q : LevelTree) : C(RootBlock Q, Stage Q 3) :=
  blockIn Q 3 0 (Nat.zero_le 3) (rootVertex Q)

def rootBoundaryIn (Q : LevelTree) : C(RootBoundary Q, Stage Q 3) :=
  ⟨fun x => rootIn Q x.val, (rootIn Q).continuous.comp continuous_subtype_val⟩

def rootAttach (Q : LevelTree) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) : RootPositive Q :=
  ⟨CoreFramedTubeBridge.explicitAttachMap (RootSign Q)
    (fun j => childCount Q 0 (rootPort Q j)) k p,
    B7A.explicit_positive (RootSign Q) (fun j => childCount Q 0 (rootPort Q j)) k p⟩

theorem positive_subset_boundary (Q : LevelTree) :
    positiveFace (RootSign Q) ⊆ RootBoundary Q :=
  closure_minimal sdiff_subset (FiniteKinkBoundary.isClosed_boundarySet _)

def positiveIn (Q : LevelTree) : C(RootPositive Q, RootBoundary Q) :=
  ⟨fun x => ⟨x.val, positive_subset_boundary Q x.property⟩, continuous_subtype_val.subtype_mk _⟩

private def portBoundaryTransport {Q : LevelTree} (a b : PortIndex Q 0) (h : a = b) :
    (FiniteKinkBoundary.boundarySet (Q.sign 0 a.1)) ≃ₜ
    (FiniteKinkBoundary.boundarySet (Q.sign 0 b.1)) := by
  subst b
  exact Homeomorph.refl _

private def portAttach {Q : LevelTree} (a : PortIndex Q 0) {n : ℕ}
    (p : FiniteKinkPorts.OuterTorus n) : FiniteKinkBoundary.boundarySet (Q.sign 0 a.1) :=
  ⟨CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1) (fun _ => n) a.2 p,
    ExplicitFiniteGeneratorTubes.tube_mem_boundary (Q.sign 0 a.1) a.2 _⟩

private theorem portBoundaryTransport_attach {Q : LevelTree} (a b : PortIndex Q 0) (h : a = b)
    {n : ℕ} (p : FiniteKinkPorts.OuterTorus n) :
    portBoundaryTransport a b h (portAttach a p) = portAttach b p := by
  subst b
  rfl

private theorem portBoundaryTransport_stage {Q : LevelTree} (a b : PortIndex Q 0) (h : a = b)
    (p : FiniteKinkBoundary.boundarySet (Q.sign 0 a.1)) :
    blockIn Q 3 0 (Nat.zero_le 3) b.1 (portBoundaryTransport a b h p).val =
      blockIn Q 3 0 (Nat.zero_le 3) a.1 p.val := by
  subst b
  rfl

abbrev rootSeam (Q : LevelTree) (k : RootPort Q) : SeamIndex Q 3 := theorem42RootSeam Q (rootPort Q k)

def seamToRoot (Q : LevelTree) (k : RootPort Q) :
    B7Parent.ParentBoundary (rootSeam Q k) ≃ₜ RootBoundary Q :=
  portBoundaryTransport _ _ ((Q.children 0).apply_symm_apply (rootPort Q k))

def seamAttach {Q : LevelTree} (s : SeamIndex Q 3) (p : FiniteKinkPorts.OuterTorus s.count) :
    B7Parent.ParentBoundary s := ⟨B7Parent.attach s p, B7Parent.attach_mem_boundary s p⟩

theorem seamToRoot_attach (Q : LevelTree) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    seamToRoot Q k (seamAttach (rootSeam Q k) p) = positiveIn Q (rootAttach Q k p) := by
  let a := rootPort Q k
  let b := Q.children 0 ((Q.children 0).symm a)
  have e : b = a := (Q.children 0).apply_symm_apply a
  change portBoundaryTransport b a e (portAttach b p) = portAttach a p
  exact portBoundaryTransport_attach b a e p

theorem seamToRoot_stage (Q : LevelTree) (k : RootPort Q)
    (p : B7Parent.ParentBoundary (rootSeam Q k)) :
    rootBoundaryIn Q (seamToRoot Q k p) = B7Parent.boundaryIn (rootSeam Q k) p := by
  let a := rootPort Q k
  let b := Q.children 0 ((Q.children 0).symm a)
  have e : b = a := (Q.children 0).apply_symm_apply a
  exact portBoundaryTransport_stage b a e p

theorem rootAttach_stage (Q : LevelTree) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    rootIn Q (rootAttach Q k p).val = (rootSeam Q k).childMark p := by
  have h := seamToRoot_stage Q k (seamAttach (rootSeam Q k) p)
  rw [seamToRoot_attach Q k p] at h
  exact h.trans (B7Parent.parentIn_attach (rootSeam Q k) p)

theorem attach_mem_closedPatch {Q : LevelTree} {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) {r : ℝ} (hr : s.delta ≤ r) (p : FiniteKinkPorts.OuterTorus s.count) :
    seamAttach s p ∈ B7Parent.closedPatch C r := by
  obtain ⟨t, _, hn, he⟩ := B7Parent.exists_zeroRead_mark C p
  exact ⟨_, hn.trans hr, he.trans (B7Parent.parentIn_attach s p).symm⟩

theorem radial_fixes_attach_zero {Q : LevelTree} {B : StageBase Q 3} {s : SeamIndex Q 3}
    (C : SeamCollar B s) {r lam : ℝ} (hr : s.delta < r) (hrε : r < s.delta + C.ε)
    (hp : 0 < lam) (hl : lam < 1) (p : FiniteKinkPorts.OuterTorus s.count)
    (hz : (p.2 : ℂ) = 0) (u : unitInterval) :
    B7Parent.radialIsotopy C hr hrε hp hl (u, seamAttach s p) =
      (u, seamAttach s p) := by
  obtain ⟨t, _, _, he⟩ := B7Parent.exists_zeroRead_mark C p
  rw [hz, smul_zero] at he
  let z : B7Parent.NormalDisk r := ⟨0, mem_closedBall_self (lt_trans (lt_trans C.ε_pos C.ε_lt) hr).le⟩
  have hb : (B7Parent.patchCoordinates C hrε ((t : DifferentialGeometry.Topology.loopCircle), z)).val =
      seamAttach s p := by
    apply (B7Parent.isEmbedding_boundaryIn s).injective
    rw [B7Parent.boundaryIn_patchCoordinates]
    exact he.trans (B7Parent.parentIn_attach s p).symm
  rw [← hb]
  exact B7Parent.radialIsotopy_normal_zero C hr hrε hp hl u
    (t : DifferentialGeometry.Topology.loopCircle)

end Poincare4D.B7Thinning
