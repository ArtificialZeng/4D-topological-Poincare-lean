import Poincare4D.WholeChartStraightening
import Poincare4D.DumbbellWholeChart

/-!
The actual original dumbbell in the same S3 has a constructed complementary
three-cell and an ambient homeomorphism preserving every original closed-ball
parameter.  The feet and tube formulas retain their original parameters inside
the standard hemisphere; they do not identify a separately prescribed Kirby
feet-and-tube configuration or its framing.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.DumbbellAmbientStraightening
open Set Metric Topology
open DifferentialGeometry.Topology ActualParentKirbyBridge WholeChartStraightening

/-- The complement of the actual open dumbbell is a genuine closed three-cell,
with the complete original boundary as its boundary image. -/
theorem exists_complementary_ball (negative : Bool) :
    ∃ e : Disk 3 → S3, IsClosedEmbedding e ∧
      range e = (interior (range (CutDumbbell.sphereBall negative)))ᶜ ∧
      e '' diskSphere 3 = range (CutDumbbell.sphereBoundary negative) := by
  obtain ⟨e, he, hr, hb⟩ := WholeChartStraightening.exists_complementary_disk
    (DumbbellWholeChart.isOpenEmbedding_wholeChart negative)
  refine ⟨e, he, ?_, ?_⟩
  · simpa only [DumbbellWholeChart.image_closedBall] using hr
  · simpa only [DumbbellWholeChart.image_sphere] using hb

/-- No ambient comparison is assumed: Brown's complementary cell and the
parameter-preserving two-cell theorem construct this same-S3 homeomorphism. -/
theorem exists_ambient_homeomorph (negative : Bool) :
    ∃ H : S3 ≃ₜ S3, ∀ d : Disk 3,
      H (CutDumbbell.sphereBall negative d) = lowerHemisphere 2 d := by
  obtain ⟨H, hH⟩ := WholeChartStraightening.exists_chart_straightening
    (DumbbellWholeChart.isOpenEmbedding_wholeChart negative)
  refine ⟨H, ?_⟩
  intro d
  rw [← DumbbellWholeChart.wholeChart_closedBall negative d]
  exact hH d

/-- A choice only after the complete actual ambient existence theorem. -/
def ambientHomeomorph (negative : Bool) : S3 ≃ₜ S3 :=
  Classical.choose (exists_ambient_homeomorph negative)

/-- The same selected homeomorphism retains the entire original ball marking. -/
theorem ambientHomeomorph_ball (negative : Bool) (d : Disk 3) :
    ambientHomeomorph negative (CutDumbbell.sphereBall negative d) =
      lowerHemisphere 2 d :=
  Classical.choose_spec (exists_ambient_homeomorph negative) d

/-- The inverse also retains every closed-ball parameter. -/
theorem ambientHomeomorph_symm_lower (negative : Bool) (d : Disk 3) :
    (ambientHomeomorph negative).symm (lowerHemisphere 2 d) =
      CutDumbbell.sphereBall negative d := by
  apply (ambientHomeomorph negative).injective
  rw [Homeomorph.apply_symm_apply, ambientHomeomorph_ball]

/-- The original complete S2 marking is retained by that same ambient map. -/
theorem ambientHomeomorph_boundary (negative : Bool) (x : sphere (0 : E3) 1) :
    ambientHomeomorph negative (CutDumbbell.sphereBoundary negative x) =
      lowerHemisphere 2 ⟨x.val, sphere_subset_closedBall x.property⟩ :=
  ambientHomeomorph_ball negative ⟨x.val, sphere_subset_closedBall x.property⟩

/-- Every whole-tube parameter is transported through the original ball's
explicit parameterization, with no change to the transverse disk. -/
theorem ambientHomeomorph_tube (negative : Bool) (p : CutDumbbell.Cylinder negative) :
    ambientHomeomorph negative (CutTubeBoundary.sphereTube negative p) =
      lowerHemisphere 2 (CutDumbbell.ballHomeomorph negative
        (adjunctionCell (CutDumbbell.endInclusion negative)
          (CutDumbbell.footAttachment negative) p)) := by
  rw [← CutDumbbell.sphereBall_tube negative p, ambientHomeomorph_ball]

/-- Both entire feet retain the actual original co-core parameters. -/
theorem ambientHomeomorph_feet (negative b : Bool) (p : Cocore) :
    ambientHomeomorph negative (CutParentCocore.sphereCocore negative b p) =
      lowerHemisphere 2 (CutDumbbell.ballHomeomorph negative
        (adjunctionLower (i := CutDumbbell.endInclusion negative)
          (CutDumbbell.footAttachment negative) (b,p))) := by
  rw [← CutDumbbell.sphereBall_feet negative b p, ambientHomeomorph_ball]

/-- Exact whole-ball image for the same pointwise marked ambient map. -/
theorem image_sphereBall (negative : Bool) :
    ambientHomeomorph negative '' range (CutDumbbell.sphereBall negative) =
      lowerClosedHemisphere 2 := by
  rw [← range_lowerHemisphere_eq 2]
  ext z
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨d, (ambientHomeomorph_ball negative d).symm⟩
  · rintro ⟨d, rfl⟩
    exact ⟨CutDumbbell.sphereBall negative d, mem_range_self d,
      ambientHomeomorph_ball negative d⟩

/-- Exact complete marked-boundary image for that same map. -/
theorem image_sphereBoundary (negative : Bool) :
    ambientHomeomorph negative '' range (CutDumbbell.sphereBoundary negative) =
      lowerHemisphere 2 '' diskSphere 3 := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨x.val, sphere_subset_closedBall x.property⟩, x.property,
      (ambientHomeomorph_boundary negative x).symm⟩
  · rintro ⟨d, hd, rfl⟩
    let x : sphere (0 : E3) 1 := ⟨d.val, hd⟩
    have hparam : (⟨x.val, sphere_subset_closedBall x.property⟩ : Disk 3) = d :=
      Subtype.ext rfl
    refine ⟨CutDumbbell.sphereBoundary negative x, ⟨x, rfl⟩, ?_⟩
    rw [← hparam]
    exact ambientHomeomorph_boundary negative x

end Poincare4D.DumbbellAmbientStraightening
