import StageRetainedBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageRetainedBoundary
open Set Metric Topology Function GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge
open ActualCorrectedAttachmentBoundary
variable {m : ℕ}

theorem corrected_mem_boundary (sign : Fin m → Bool) (a : FiniteKinkPorts.OuterTorus m) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ FiniteKinkBoundary.boundarySet sign := by
  exact childMark_mem_boundary (fun _ : Fin 1 => m) (fun _ => sign) ⟨0,a⟩

theorem incoming_eq_preimage (sign : Fin m → Bool) :
    incomingKept sign = (fun p : FiniteKinkPlumbing.Space sign =>
      (⟨(0 : Fin 1),p⟩ : Children (fun _ => m) (fun _ => sign))) ⁻¹'
        keptChildren (fun _ : Fin 1 => m) (fun _ => sign) := by
  ext p
  change (p ∈ FiniteKinkBoundary.boundarySet sign ∧
    ¬ ∃ a, ‖(a.2 : Plane)‖ < normalRadius ∧ FiniteCorrectedOuterMark.correctedMark sign a = p) ↔
    (p ∈ FiniteKinkBoundary.boundarySet sign ∧
      ¬ ∃ a : Trace (fun _ : Fin 1 => m), a ∈ traceInterior (fun _ => m) ∧
        correctedChildMark (fun _ => sign) a = ⟨0,p⟩)
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨0,a⟩,ha,congrArg (Sigma.mk (0 : Fin 1)) h⟩
  · rintro ⟨⟨k,a⟩,ha,h⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact ⟨a,ha,eq_of_heq (Sigma.mk.inj h).2⟩

theorem isClosed_incomingKept (sign : Fin m → Bool) : IsClosed (incomingKept sign) := by
  rw [incoming_eq_preimage]
  exact (isClosed_keptChildren (fun _ : Fin 1 => false) (fun _ => m) (fun _ => sign)).preimage
    (continuous_sigmaMk (σ := fun _ : Fin 1 => FiniteKinkPlumbing.Space sign) (i := 0))

theorem corrected_mem_incoming_iff (sign : Fin m → Bool) (a : FiniteKinkPorts.OuterTorus m) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ incomingKept sign ↔
      ‖(a.2 : Plane)‖ = normalRadius := by
  rw [incoming_eq_preimage]
  exact childMark_mem_kept_iff (fun _ : Fin 1 => m) (fun _ => sign) ⟨0,a⟩

theorem explicit_ne_corrected (sign : Fin m → Bool) (count : Fin m → ℕ) (k : Fin m)
    (a : FiniteKinkPorts.OuterTorus (count k)) (b : FiniteKinkPorts.OuterTorus m) :
    explicitAttachMap sign count k a ≠ FiniteCorrectedOuterMark.correctedMark sign b := by
  intro h
  apply ExplicitFiniteGeneratorTubes.tube_avoids_outerCollar sign k
    (FiniteOuterCoordinates.torusCoordinates (count k) (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) a)
  refine ⟨(FiniteCorrectedOuterMark.markingTwist sign b,0),?_⟩
  exact (FiniteChildOuterCollar.collar_zero sign _).trans h.symm

theorem explicit_mem_incoming (sign : Fin m → Bool) (count : Fin m → ℕ) (k : Fin m)
    (a : FiniteKinkPorts.OuterTorus (count k)) :
    explicitAttachMap sign count k a ∈ incomingKept sign := by
  refine ⟨explicitAttachMap_mem_boundary sign count k a,?_⟩
  rintro ⟨b,_,hb⟩
  exact explicit_ne_corrected sign count k a b hb.symm

theorem corrected_mem_keptParent (sign : Fin m → Bool) (count : Fin m → ℕ)
    (a : FiniteKinkPorts.OuterTorus m) :
    FiniteCorrectedOuterMark.correctedMark sign a ∈ keptParent sign count := by
  refine ⟨corrected_mem_boundary sign a,?_⟩
  rintro ⟨⟨k,b⟩,_,hb⟩
  exact explicit_ne_corrected sign count k b a hb

theorem explicit_mem_keptParent_iff (sign : Fin m → Bool) (count : Fin m → ℕ) (k : Fin m)
    (a : FiniteKinkPorts.OuterTorus (count k)) :
    explicitAttachMap sign count k a ∈ keptParent sign count ↔
      ‖(a.2 : Plane)‖ = normalRadius :=
  parentMark_mem_kept_iff sign count ⟨k,a⟩

set_option maxHeartbeats 600000 in
/-- Changing the child's longitude radius does not change the actual parent
tube interior or rim. Both maps use the original explicit tube. -/
theorem explicit_mem_keptParent_other_count_iff (sign : Fin m → Bool)
    (count : Fin m → ℕ) (k : Fin m) (r : ℕ) (a : FiniteKinkPorts.OuterTorus r) :
    explicitAttachMap sign (fun _ => r) k a ∈ keptParent sign count ↔
      ‖(a.2 : Plane)‖ = normalRadius := by
  let δ := ExplicitFiniteGeneratorTubes.radius sign k
  let hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  let A := FiniteOuterCoordinates.torusCoordinates (count k) δ hδ
  let B := FiniteOuterCoordinates.torusCoordinates r δ hδ
  let b := A.symm (B a)
  have hab : A b = B a := A.apply_symm_apply _
  have he : explicitAttachMap sign count k b = explicitAttachMap sign (fun _ => r) k a :=
    congrArg (ExplicitFiniteGeneratorTubes.tube sign k) hab
  have hs : ‖(b.2 : Plane)‖ < normalRadius ↔ ‖(a.2 : Plane)‖ < normalRadius := by
    rw [←ActualParentPortCollar.torus_normal_strict_iff (count k) δ hδ b,
      ←ActualParentPortCollar.torus_normal_strict_iff r δ hδ a]
    change ‖((A b).2 : Plane)‖ < δ ↔ ‖((B a).2 : Plane)‖ < δ
    rw [hab]
  have rim (r : ℕ) (z : FiniteKinkPorts.OuterTorus r) :
      ¬ ‖(z.2 : Plane)‖ < normalRadius ↔ ‖(z.2 : Plane)‖ = normalRadius := by
    constructor
    · intro h
      exact le_antisymm (mem_closedBall_zero_iff.mp z.2.2) (le_of_not_gt h)
    · intro h
      rw [h]
      exact lt_irrefl _
  rw [←he,explicit_mem_keptParent_iff,←rim (count k) b,←rim r a]
  exact not_congr hs

set_option maxHeartbeats 600000 in
theorem isClosed_keptBlock (T : LevelTree) (N d : ℕ) (v : Vertex T d) :
    IsClosed (keptBlock T N d v) := by
  have he : keptBlock T N d v =
      FiniteKinkBoundary.boundarySet (T.sign d v) ∩
      (if d = 0 then univ else incomingKept (T.sign d v)) ∩
      (if d < N then keptParent (T.sign d v) (childCounts T d v) else univ) := by
    ext p
    by_cases h0 : d = 0 <;> by_cases hN : d < N <;>
      simp [keptBlock,h0,hN,and_assoc]
    exact fun h _ _ => h
  rw [he]
  apply IsClosed.inter
  · apply (FiniteKinkBoundary.isClosed_boundarySet _).inter
    split_ifs
    · exact isClosed_univ
    · exact isClosed_incomingKept _
  · split_ifs
    · exact isClosed_keptParent _ _
    · exact isClosed_univ

set_option maxHeartbeats 600000 in
theorem incoming_seam_kept_iff (T : LevelTree) (N d : ℕ) (w : Vertex T (d+1))
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)) :
    FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a ∈ keptBlock T N (d+1) w ↔
      ‖(a.2 : Plane)‖ = normalRadius := by
  constructor
  · intro h
    exact (corrected_mem_incoming_iff _ a).mp (h.2.1 (by omega))
  · intro h
    exact ⟨corrected_mem_boundary _ a,fun _ => (corrected_mem_incoming_iff _ a).mpr h,
      fun _ => corrected_mem_keptParent _ _ a⟩

set_option maxHeartbeats 600000 in
theorem outgoing_seam_kept_iff (T : LevelTree) (N d : ℕ) (hd : d < N)
    (w : Vertex T (d+1)) (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)) :
    explicitAttachMap (T.sign d (T.children d w).1)
      (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a ∈
        keptBlock T N d (T.children d w).1 ↔ ‖(a.2 : Plane)‖ = normalRadius := by
  constructor
  · intro h
    exact (explicit_mem_keptParent_other_count_iff (T.sign d (T.children d w).1)
      (childCounts T d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w) a).mp (h.2.2 hd)
  · intro h
    exact ⟨explicitAttachMap_mem_boundary (T.sign d (T.children d w).1)
        (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a,
      fun _ => explicit_mem_incoming (T.sign d (T.children d w).1)
        (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a,
      fun _ => (explicit_mem_keptParent_other_count_iff (T.sign d (T.children d w).1)
        (childCounts T d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w) a).mpr h⟩

end Poincare4D.ActualStageRetainedBoundary
