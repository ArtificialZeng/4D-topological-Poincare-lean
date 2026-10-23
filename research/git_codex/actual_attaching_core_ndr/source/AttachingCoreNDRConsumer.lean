import AttachingCoreNDRMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAttachingCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing ActualStageSpineRelativeCollapse
open ActualReembeddingContract ActualKinkyBlockCorner RelativeMappingCylinderCollapse
variable {n : ℕ}

/-- The specified fixed set is the literal original generator-circle image. -/
theorem originalCore_iff (sign : Fin n → Bool) (k : Fin n) (b : PositiveBoundary sign) :
    b ∈ originalCore sign k ↔ b.val ∈ range (ExplicitFiniteGeneratorTubes.coreCircle sign k) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,Subtype.ext hz⟩

/-- The entire old negative collar is fixed by the same global NDR witness. -/
theorem exists_actual_ndr_fixing_negative_collar (sign : Fin n → Bool) (k : Fin n) :
    ∃ D : NDRData (PositiveBoundary sign) (originalCore sign k),
      (∀ (t : I) (z : loopCircle)
        (w : closedBall (0 : Plane) (ExplicitFiniteGeneratorTubes.radius sign k)),
        D.motion (t,originalPositiveTube sign k (z,w)) =
          originalPositiveTube sign k (z,radialClosedDisk (ExplicitFiniteGeneratorTubes.radius sign k) t w)) ∧
      (∀ t b, b.val ∈ range (FiniteChildOuterCollar.collar sign) → D.motion (t,b) = b) ∧
      (∀ t b, b.val ∈ negativeFace sign → D.motion (t,b) = b) := by
  obtain ⟨D,hm,_,K,_,hdis,hsupport⟩ := actualAttachingCoreNDRTarget_holds n sign k
  have hc : ∀ t b, b.val ∈ range (FiniteChildOuterCollar.collar sign) → D.motion (t,b) = b := by
    intro t b hb
    exact hsupport t b (fun hK => disjoint_left.mp hdis hK hb)
  refine ⟨D,hm,hc,?_⟩
  intro t b hb
  rw [negativeFace_eq_raw] at hb
  obtain ⟨a,ha⟩ := hb
  exact hc t b ⟨(a,0),(FiniteChildOuterCollar.collar_zero sign a).trans ha⟩

/-- A nonempty genuine one-kink circle point is a zero of the same NDR distance. -/
theorem one_kink_ndr_resident :
    ∃ D : NDRData (PositiveBoundary (fun _ : Fin 1 => false))
        (originalCore (fun _ : Fin 1 => false) 0),
      D.distance (originalPositiveTube (fun _ : Fin 1 => false) 0
        (0,ExplicitFiniteGeneratorTubes.center (fun _ : Fin 1 => false) 0)) = 0 ∧
      (∀ t b, b.val ∈ negativeFace (fun _ : Fin 1 => false) → D.motion (t,b) = b) := by
  obtain ⟨D,_,_,hf⟩ := exists_actual_ndr_fixing_negative_collar (fun _ : Fin 1 => false) 0
  exact ⟨D,(D.zero_iff _).mpr ⟨0,rfl⟩,hf⟩

end Poincare4D.ActualAttachingCoreNDR
