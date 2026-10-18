import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideKeptRegion

/-! An exact homeomorphism of the ACTUAL outside kept piece with a
large closed disk minus the interior of the actual filled ribbon disk. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorOutsideKeptHomeomorph
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorOutsideCutQuad GeneratorOutsideFilledBand GeneratorHoleSquare
open GeneratorOutsideKeptRegion GeneratorOutsideCutSource
variable {r : ℝ}

theorem range_holeMap (b : Bool) : range (fun d : GeneratorRadiusChange.HandleDisk=>holeMap (b,d))=
    closedBall (GlobalSelfPlumbing.center b) portRadius := by
  ext z
  constructor
  · rintro ⟨d,rfl⟩
    exact mem_closedBall.mpr (norm_holeMap (b,d))
  · intro hz
    have hR : 0<portRadius := by norm_num [portRadius]
    let d : GeneratorRadiusChange.HandleDisk := ⟨portRadius⁻¹ • (z-GlobalSelfPlumbing.center b),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      have hz' : ‖z-GlobalSelfPlumbing.center b‖≤portRadius := by simpa only [mem_closedBall,dist_eq_norm] using hz
      calc
        portRadius⁻¹*‖z-GlobalSelfPlumbing.center b‖≤portRadius⁻¹*portRadius := mul_le_mul_of_nonneg_left hz' (inv_nonneg.mpr hR.le)
        _=1 := inv_mul_cancel₀ hR.ne'⟩
    refine ⟨d,?_⟩
    change GlobalSelfPlumbing.center b+portRadius • (portRadius⁻¹ • (z-GlobalSelfPlumbing.center b))=z
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    abel

theorem hole_ball_subset_interior (hstrip : r≤GeneratorOutsideRibbon.radius) (b : Bool) :
    ball (GlobalSelfPlumbing.center b) portRadius⊆interior (filledBand hstrip) := by
  apply interior_maximal _ isOpen_ball
  intro z hz
  obtain ⟨d,hd⟩ := (range_holeMap b).symm ▸ (ball_subset_closedBall hz)
  exact Or.inr ⟨(b,d),hd⟩

theorem outsideBase_of_not_interior (hstrip : r≤GeneratorOutsideRibbon.radius)
    {z : Plane} (hz : z∈closedBall (0:Plane) 3) (hn : z∉interior (filledBand hstrip)) : z∈outsideBase := by
  refine ⟨hz,?_⟩
  rintro (hf|ht)
  · exact hn (hole_ball_subset_interior hstrip false hf)
  · exact hn (hole_ball_subset_interior hstrip true ht)

def keptPlane (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    C(outsideKeptSet negative hr,Plane) :=
  ⟨fun z=>(z.val:Plane),continuous_subtype_val.comp continuous_subtype_val⟩

theorem isClosedEmbedding_keptPlane (negative : Bool) (hr : r<ExplicitProtectedTube.radius negative) :
    IsClosedEmbedding (keptPlane negative hr) := by
  apply (keptPlane negative hr).continuous.isClosedEmbedding
  intro p q he
  exact Subtype.ext (Subtype.ext he)

theorem range_keptPlane (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    range (keptPlane negative hr)=closedBall (0:Plane) 3\interior (filledBand hstrip) := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨p.val.property.1,?_⟩
    intro hint
    have he := (interior_filledBand_on_outside_iff hr0 hrpi hstrip p.val).mp hint
    exact (mem_outsideKept_iff negative hr hstrip p.val).mp p.property he
  · rintro ⟨hz,hn⟩
    let p : outsideBase := ⟨z,outsideBase_of_not_interior hstrip hz hn⟩
    have hp : p∈outsideKeptSet negative hr := by
      apply (mem_outsideKept_iff negative hr hstrip p).mpr
      intro he
      exact hn ((interior_filledBand_on_outside_iff hr0 hrpi hstrip p).mpr he)
    exact ⟨⟨p,hp⟩,rfl⟩

/-- The set in the codomain is DERIVED from the original full tube and
surface. Neither annulus structure nor disk recognition is assumed. -/
def outsideKeptHomeomorph (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    outsideKeptSet negative hr≃ₜ↥(closedBall (0:Plane) 3\interior (filledBand hstrip)) :=
  (isClosedEmbedding_keptPlane negative hr).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_keptPlane negative hr0 hrpi hr hstrip))

theorem outsideKeptHomeomorph_value (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : outsideKeptSet negative hr) :
    (outsideKeptHomeomorph negative hr0 hrpi hr hstrip p:Plane)=(p.val:Plane) := rfl
end Poincare4D.CoreFramedTubeBridge.GeneratorOutsideKeptHomeomorph
