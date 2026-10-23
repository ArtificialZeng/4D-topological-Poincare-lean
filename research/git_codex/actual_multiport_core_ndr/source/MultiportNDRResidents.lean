import MultiportNDRMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse

theorem allOriginalCores_iff {n : ℕ} (sign : Fin n → Bool) (b : PositiveBoundary sign) :
    b ∈ allOriginalCores sign ↔ ∃ k, b.val ∈ range (ExplicitFiniteGeneratorTubes.coreCircle sign k) := by
  exact exists_congr (fun k => originalCore_iff sign k b)

theorem allOriginalCores_zero (sign : Fin 0 → Bool) : allOriginalCores sign = ∅ := by
  ext b
  simp [allOriginalCores]

/-- Literal zero-port resident, with distance exactly one and motion identity. -/
def zeroPortNDR (sign : Fin 0 → Bool) :
    NDRData (PositiveBoundary sign) (allOriginalCores sign) where
  distance := ContinuousMap.const _ 1
  motion := ⟨Prod.snd,continuous_snd⟩
  zero_iff := by intro b; simp [allOriginalCores]
  start := fun _ => rfl
  fixed := fun _ _ _ => rfl
  finish := by intro b hb; exact False.elim ((lt_irrefl (1 : ℝ)) hb)

theorem zeroPortNDR_distance (sign : Fin 0 → Bool) (b : PositiveBoundary sign) :
    (zeroPortNDR sign).distance b = 1 := rfl

theorem zeroPortNDR_motion (sign : Fin 0 → Bool) (t : I) (b : PositiveBoundary sign) :
    (zeroPortNDR sign).motion (t,b) = b := rfl

theorem multiport_fixed_negative_collar {n : ℕ} (sign : Fin n → Bool) :
    ∃ D : NDRData (PositiveBoundary sign) (allOriginalCores sign),
      (∀ k t z w, D.motion (t,originalPositiveTube sign k (z,w)) =
        originalPositiveTube sign k
          (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) t w)) ∧
      (∀ t b, b.val ∈ range (FiniteChildOuterCollar.collar sign) → D.motion (t,b) = b) := by
  obtain ⟨D,hm,_,K,_,hK,hfar⟩ := actualMultiportCoreNDRTarget_holds n sign
  refine ⟨D,hm,?_⟩
  intro t b hb
  exact hfar t b (fun hk => disjoint_left.mp hK hk hb)

theorem one_kink_resident :
    ∃ D : NDRData (PositiveBoundary (fun _ : Fin 1 => false))
      (allOriginalCores (fun _ : Fin 1 => false)),
      (∀ z : loopCircle, D.distance
        (originalPositiveTube (fun _ : Fin 1 => false) 0
          (z,ExplicitFiniteGeneratorTubes.center _ 0)) = 0) ∧
      (∀ t z w, D.motion (t,originalPositiveTube (fun _ : Fin 1 => false) 0 (z,w)) =
        originalPositiveTube (fun _ : Fin 1 => false) 0
          (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius _ 0) t w)) := by
  obtain ⟨D,hm,_,_⟩ := actualMultiportCoreNDRTarget_holds 1 (fun _ => false)
  refine ⟨D,?_,hm 0⟩
  intro z
  exact (D.zero_iff _).mpr ⟨0,z,rfl⟩

#print axioms one_kink_resident
end Poincare4D.ActualMultiportCoreNDR
