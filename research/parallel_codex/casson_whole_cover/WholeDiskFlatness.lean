import DiskRegionClassification
import PortCoverage

/-! Complete ambient local flatness of the SAME old finite spanning disk.
The actual quotient classification, closed tube/cap seams and all closed
port faces are consumed. No global normal product or unknotting is claimed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonWholeCover
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary Round7FiniteOuterDiskRead Round7PageChartFromCoordinates
open GeneratorAnnulusCut GeneratorCompressionDisk

/-- EVERY point of the original actual finite disk has a genuine open
ambient S3 chart testing membership in the ENTIRE disk as either a plane
or a boundary half-plane. There is no supplied cover or chart certificate. -/
theorem every_disk_point_flat (sign : Fin 1→Bool) (x : S3)
    (hx : x∈range (finiteSpanningDisk sign)) :
    ∃ e : OpenPartialHomeomorph S3 E3, x∈e.source ∧
      ((∀ y∈e.source, y∈range (finiteSpanningDisk sign) ↔ e y 2=0) ∨
       (∀ y∈e.source, y∈range (finiteSpanningDisk sign) ↔ e y 2=0 ∧ 0≤e y 1)) := by
  rcases finite_disk_representatives sign x hx with
    ⟨a,rfl⟩|⟨p,hu,rfl⟩|⟨z,hu,rfl⟩|⟨a,rfl⟩
  · obtain ⟨e,he,hflat⟩ := Round6AmbientCapCharts.originalCap_local_flat sign a
    exact ⟨e,he,Or.inl hflat⟩
  · rcases local_parameter_regions p.val with hstrict|⟨b,hb⟩
    · obtain ⟨e,he,hflat⟩ := Round7LocalInteriorCharts.local_interior_local_flat sign p.val hstrict hu
      exact ⟨e,he,Or.inl hflat⟩
    · obtain ⟨z,hz,hpoint⟩ := local_port_is_outside_port (sign 0) b p.val.2
      have heq : annulusInclusion (sign 0) p.val=GeneratorOutsideSurface.outsideSurface (sign 0) z := by
        rw [show p.val=(portSigma b,p.val.2) from Prod.ext hb rfl]
        exact hpoint
      have huz : GeneratorOutsideSurface.outsideSurface (sign 0) z∈uncutSet (sign 0) (radius_protected sign) :=
        heq ▸ hu
      obtain ⟨e,he,hflat⟩ := CassonPortAmbient.outside_port_local_flat sign b z hz huz
      refine ⟨e,?_,Or.inl hflat⟩
      have hsub : (⟨annulusInclusion (sign 0) p.val,hu⟩ : Uncut (sign 0) (radius_protected sign))=
          ⟨GeneratorOutsideSurface.outsideSurface (sign 0) z,huz⟩ := Subtype.ext heq
      rwa [hsub]
  · rcases outside_base_regions z.val with houter|hpos|hneg|hstrict
    · obtain ⟨c,hc⟩ := outside_outer_eq_annulus (sign 0) z.val houter
      have heq : sphereParent (sign 0) (radius_protected sign) (radius_pos sign)
          ⟨GeneratorOutsideSurface.outsideSurface (sign 0) z.val,hu⟩=
          Round7OuterRimCharts.oldOuterPoint sign (c,1) := by
        apply Subtype.ext
        change (cancellationBall (sign 0) (radius_pos sign) (radius_protected sign)
          (adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
            (GeneratorOutsideSurface.outsideSurface (sign 0) z.val).val):StandardKirbyReference.E4)=
          (cancellationBall (sign 0) (radius_pos sign) (radius_protected sign)
          (adjunctionLower (i:=handleAttach (radius sign)) (restrictedTube (sign 0) (radius_protected sign))
            (GeneratorSeifertSurface.outerAnnulus (sign 0) (c,1)).val):StandardKirbyReference.E4)
        rw [hc]
      rw [heq]
      obtain ⟨e,he,hflat⟩ := Round7OuterRimCharts.every_outer_annulus_flat sign (c,1)
      refine ⟨e,he,Or.inl ?_⟩
      intro y hy
      simpa using hflat y hy
    · obtain ⟨e,he,hflat⟩ := CassonPortAmbient.outside_port_local_flat sign false z.val
        (by simpa [GlobalSelfPlumbing.center] using hpos) hu
      exact ⟨e,he,Or.inl hflat⟩
    · obtain ⟨e,he,hflat⟩ := CassonPortAmbient.outside_port_local_flat sign true z.val
        (by simpa [GlobalSelfPlumbing.center] using hneg) hu
      exact ⟨e,he,Or.inl hflat⟩
    · obtain ⟨e,he,hflat⟩ := Round7OutsideInteriorCharts.outside_interior_local_flat sign z.val
        hstrict.1 hstrict.2.1 hstrict.2.2 hu
      exact ⟨e,he,Or.inl hflat⟩
  · obtain ⟨e,he,hflat⟩ := Round7OuterRimCharts.every_outer_annulus_flat sign a
    refine ⟨e,he,?_⟩
    by_cases ht : a.2=0
    · exact Or.inr (fun y hy => by simpa only [ht,↓reduceIte] using hflat y hy)
    · exact Or.inl (fun y hy => by simpa only [ht,↓reduceIte,and_true] using hflat y hy)

end Poincare4D.CassonWholeCover
