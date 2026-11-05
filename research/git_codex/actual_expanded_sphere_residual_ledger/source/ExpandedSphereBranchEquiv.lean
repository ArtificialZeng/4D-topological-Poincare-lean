import ExpandedSphereCapValues

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.ActualExpandedSphereResidualLedger
open DifferentialGeometry.Topology (CellBoundary)
open ActualSameGMixedHitContinuation ActualOriginalFiniteMixedPlumbing
open ActualCompressionCapPairing ActualCapCoordHemisphereIdentification

/-- Actual ordered source pairs on a closed spherical branch, not its range. -/
abbrev branchSphereHits {X : Type} (S : CellBoundary 3 → X) (g : ℂ → X)
    (R : ℝ) (D : Set (CellBoundary 3)) :=
  {p : CellBoundary 3 × closedBall (0:ℂ) R // p.1∈D ∧ S p.1=g (p.2:ℂ)}

/-- Complete branch recognition from the true cap-coordinate chart, an
already-proved expanded cap-hit equivalence, and the actual deep source feet.
In particular the reverse direction uses source uniqueness, not image equality. -/
def branchHitEquiv {X I : Type}
    (S : CellBoundary 3 → X) (f g : ℂ → X) (R : ℝ)
    (D : Set (CellBoundary 3))
    (hD : ∀ q∈D,CompressionSphere.capCoord q∈sourceDisk)
    (hcoord : InjOn CompressionSphere.capCoord D)
    (hcap : ∀ q∈D,S q=f (CompressionSphere.capCoord q))
    (e : I ≃ MixedPairs f g sourceDisk (closedBall (0:ℂ) R))
    (q : I → CellBoundary 3) (hq : ∀ i,q i∈D)
    (hfoot : ∀ i,CompressionSphere.capCoord (q i)=(e i).val.1) :
    I ≃ branchSphereHits S g R D := by
  let F : I → branchSphereHits S g R D := fun i=>
    ⟨(q i,⟨(e i).val.2,(e i).property.2.1⟩),hq i,
      (hcap (q i) (hq i)).trans (by rw [hfoot];exact (e i).property.2.2)⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j he
    have hqeq : q i=q j := congrArg (fun p=>p.val.1) he
    have hyeq : (e i).val.2=(e j).val.2 :=
      congrArg (fun p : branchSphereHits S g R D=>(p.val.2:ℂ)) he
    apply e.injective
    apply Subtype.ext
    exact Prod.ext ((hfoot i).symm.trans ((congrArg CompressionSphere.capCoord hqeq).trans (hfoot j))) hyeq
  · rintro ⟨⟨p,y⟩,hp,hpy⟩
    let k : MixedPairs f g sourceDisk (closedBall (0:ℂ) R) :=
      ⟨(CompressionSphere.capCoord p,(y:ℂ)),hD p hp,y.property,(hcap p hp).symm.trans hpy⟩
    let i : I := e.symm k
    have hi : (e i).val=k.val := congrArg Subtype.val (e.apply_symm_apply k)
    have hxi : CompressionSphere.capCoord (q i)=CompressionSphere.capCoord p :=
      (hfoot i).trans (congrArg Prod.fst hi)
    have hqi : q i=p := hcoord (hq i) hp hxi
    refine ⟨i,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hqi
    · apply Subtype.ext
      exact congrArg Prod.snd hi

theorem closed_lower_core_coordinate {κ : ℝ} (hκ : 0<κ) :
    (∀ q∈lowerCore κ,CompressionSphere.capCoord q∈sourceDisk) ∧
      InjOn CompressionSphere.capCoord (lowerCore κ) := by
  constructor
  · intro q hq
    exact mem_closedBall_zero_iff.mpr (by linarith [hq.2])
  · intro p hp q hq he
    have hpL : p∈lowerCap := by
      change CompressionSphere.sh p≤-(1/2:ℝ)
      linarith [hp.1]
    have hqL : q∈lowerCap := by
      change CompressionSphere.sh q≤-(1/2:ℝ)
      linarith [hq.1]
    exact congrArg Subtype.val (lower_capCoord_injective
      (a₁ := (⟨p,hpL⟩ : lowerCap)) (a₂ := (⟨q,hqL⟩ : lowerCap)) he)

theorem closed_upper_core_coordinate {κ : ℝ} (hκ : 0<κ) :
    (∀ q∈upperCore κ,CompressionSphere.capCoord q∈sourceDisk) ∧
      InjOn CompressionSphere.capCoord (upperCore κ) := by
  constructor
  · intro q hq
    exact mem_closedBall_zero_iff.mpr (by linarith [hq.2])
  · intro p hp q hq he
    let pp : upperCap := ⟨p,hp.1⟩
    let qq : upperCap := ⟨q,hq.1⟩
    have he' : upperHomeomorph pp=upperHomeomorph qq := by
      apply Subtype.ext
      exact (upperHomeomorph_forward pp).trans (he.trans (upperHomeomorph_forward qq).symm)
    exact congrArg Subtype.val (upperHomeomorph.injective he')

end Poincare4D.ActualExpandedSphereResidualLedger
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.branchHitEquiv
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.closed_lower_core_coordinate
#print axioms Poincare4D.ActualExpandedSphereResidualLedger.closed_upper_core_coordinate
