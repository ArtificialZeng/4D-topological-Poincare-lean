import ClaspShearBands
import Poincare4D.CapDomeChart
import DifferentialGeometry.Topology.Homeomorph.ConjugateFamily
import DifferentialGeometry.Topology.Homeomorph.SphereExtension

/-! The supported shear is extended across the entire actual cut ball.
Boundary, complete feet, and generator restrictions remain literal maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspBandShear
open Set Metric Topology Filter ContinuousMap
open IndependentSignedClasp ClaspRelativeCut DifferentialGeometry.Topology
open StandardCapAttachment

abbrev RBody := StandardDottedComplement.radialBody (1/2)
abbrev Dome := domeDomain (1/2)
abbrev Sphere := sphere (0:CocoreBall.E3) 1

def supportDisk : Set ℂ := closedBall (1/2) (1/3)

theorem supportDisk_dome : supportDisk ⊆ Dome := by
  intro w hw
  have hw' : ‖w-1/2‖≤1/3 := by simpa only [supportDisk,mem_closedBall,dist_eq_norm] using hw
  have hn : ‖w‖≤‖w-1/2‖+1/2 := by
    have h:=norm_add_le (w-1/2) (1/2:ℂ)
    norm_num at h
    exact h
  change (1/2:ℝ)^2+‖w‖^2<1
  nlinarith [norm_nonneg w]

theorem plane_support (b : Bool) (t : unitInterval) :
    EqOn (plane b t) id supportDiskᶜ ∧ EqOn (plane b t).symm id supportDiskᶜ := by
  constructor
  · intro w hw
    exact plane_fixed b t (le_of_lt (lt_of_not_ge (show ¬‖w-1/2‖≤1/3 from by simpa only [supportDisk,mem_compl_iff,mem_closedBall,dist_eq_norm] using hw)))
  · intro w hw
    exact plane_symm_fixed b t (le_of_lt (lt_of_not_ge (show ¬‖w-1/2‖≤1/3 from by simpa only [supportDisk,mem_compl_iff,mem_closedBall,dist_eq_norm] using hw)))

theorem supported_preserves_dome (g : ℂ ≃ₜ ℂ) (hg : EqOn g id supportDiskᶜ) : MapsTo g Dome Dome := by
  intro w hw
  by_contra hh
  have houtside : g w∉supportDisk := fun hi => hh (supportDisk_dome hi)
  have he : g w=w := g.injective (hg houtside)
  exact hh (he.symm ▸ hw)

def domePlane (b : Bool) (t : unitInterval) (w : Dome) : Dome :=
  ⟨plane b t w,supported_preserves_dome _ (plane_support b t).1 w.property⟩

def capChart : OpenPartialHomeomorph ℂ Sphere :=
  complexChart (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)

theorem capChart_source : capChart.source=Dome :=
  complexChart_source (by norm_num) (by norm_num)

def sphereMap (b : Bool) (t : unitInterval) : Sphere ≃ₜ Sphere :=
  capChart.symm.conjugateHomeomorph (plane b t) (isCompact_closedBall (1/2:ℂ) (1/3))
    (by rw [OpenPartialHomeomorph.symm_target,capChart_source]; exact supportDisk_dome)
    (plane_support b t).1

theorem continuous_sphereMap (b : Bool) : Continuous (fun q : unitInterval × Sphere => sphereMap b q.1 q.2) := by
  apply capChart.symm.continuous_conjugateMap_family (continuous_plane b)
  · intro t
    change MapsTo (plane b t) capChart.source capChart.source
    rw [capChart_source]
    exact supported_preserves_dome _ (plane_support b t).1
  · exact isCompact_closedBall (1/2:ℂ) (1/3)
  · change supportDisk⊆capChart.source
    rw [capChart_source]
    exact supportDisk_dome
  · exact fun t => (plane_support b t).1

theorem continuous_sphereMap_symm (b : Bool) : Continuous (fun q : unitInterval × Sphere => (sphereMap b q.1).symm q.2) := by
  apply capChart.symm.continuous_conjugateMap_family (continuous_plane_symm b)
  · intro t
    change MapsTo (plane b t).symm capChart.source capChart.source
    rw [capChart_source]
    exact supported_preserves_dome _ (plane_support b t).2
  · exact isCompact_closedBall (1/2:ℂ) (1/3)
  · change supportDisk⊆capChart.source
    rw [capChart_source]
    exact supportDisk_dome
  · exact fun t => (plane_support b t).2

theorem sphereMap_dome (b : Bool) (t : unitInterval) (w : Dome) :
    sphereMap b t (domeSphere (by norm_num : (0:ℝ)<1/2) (by norm_num) w)=
      domeSphere (by norm_num : (0:ℝ)<1/2) (by norm_num) (domePlane b t w) := by
  have hw : (w:ℂ)∈capChart.source := by rw [capChart_source]; exact w.property
  have hc : capChart (w:ℂ)=domeSphere (by norm_num : (0:ℝ)<1/2) (by norm_num) w :=
    complexChart_apply (by norm_num) (by norm_num) w
  rw [←hc]
  change capChart.symm.conjugateMap (plane b t) (capChart w)=_
  rw [capChart.symm.conjugateMap_of_mem (plane b t) (capChart.map_source hw),
    OpenPartialHomeomorph.symm_symm,capChart.left_inv hw]
  exact complexChart_apply (by norm_num) (by norm_num) (domePlane b t w)

/-- Joint radial extension of this actual sphere family, including its origin.
This is used only to extend the constructed supported shear over complete feet. -/
theorem continuous_radial_family (f : unitInterval → Sphere ≃ₜ Sphere)
    (hf : Continuous (fun q : unitInterval × Sphere => f q.1 q.2)) :
    Continuous (fun q : unitInterval × CocoreBall.E3 => sphereRadialHomeomorph (f q.1) q.2) := by
  let U : Set (unitInterval × CocoreBall.E3) := {q | q.2≠0}
  have hu : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have hc : Continuous (fun q : U => sphereRadialHomeomorph (f q.val.1) q.val.2) := by
    have he : (fun q : U => sphereRadialHomeomorph (f q.val.1) q.val.2)=
        fun q : U => ‖q.val.2‖ • (f q.val.1
          ((homeomorphUnitSphereProd CocoreBall.E3) ⟨q.val.2,q.property⟩).1:CocoreBall.E3) := by
      funext q
      exact DifferentialGeometry.LocalDegree.sphereRadialExtension_apply_of_ne_zero _ q.property
    rw [he]
    apply (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).smul
    apply continuous_subtype_val.comp
    have hd : Continuous (fun q : U =>
        ((homeomorphUnitSphereProd CocoreBall.E3) ⟨q.val.2,q.property⟩).1) :=
      continuous_fst.comp ((homeomorphUnitSphereProd CocoreBall.E3).continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    exact hf.comp ((continuous_fst.comp continuous_subtype_val).prodMk hd)
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q.2=0
  · rw [ContinuousAt,hq,sphereRadialHomeomorph_zero,tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt,norm_sphereRadialHomeomorph,hq,norm_zero] using
      (continuous_snd.norm.continuousAt (x:=q))
  · have hon : ContinuousOn (fun q : unitInterval × CocoreBall.E3 =>
        sphereRadialHomeomorph (f q.1) q.2) U :=
      continuousOn_iff_continuous_domRestrict.mpr hc
    exact hon.continuousAt (hu.mem_nhds hq)

def bodyMap (b : Bool) (t : unitInterval) : RBody ≃ₜ RBody :=
  ((StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num)).trans
    (closedBallHomeomorphExtension (sphereMap b t))).trans
      (StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num)).symm

theorem continuous_ball_family (f : unitInterval → Sphere ≃ₜ Sphere)
    (hf : Continuous (fun q : unitInterval × Sphere => f q.1 q.2)) :
    Continuous (fun q : unitInterval × closedBall (0:CocoreBall.E3) 1 =>
      closedBallHomeomorphExtension (f q.1) q.2) := by
  have hc := continuous_radial_family f hf
  apply Continuous.subtype_mk
  exact hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem continuous_bodyMap (b : Bool) : Continuous (fun q : unitInterval × RBody => bodyMap b q.1 q.2) := by
  let R := StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hc := continuous_ball_family (sphereMap b) (continuous_sphereMap b)
  have hi : Continuous (fun q : unitInterval × RBody => (q.1,R q.2)) :=
    continuous_fst.prodMk (R.continuous.comp continuous_snd)
  have ho := R.symm.continuous.comp (hc.comp hi)
  exact ho

theorem continuous_bodyMap_symm (b : Bool) : Continuous (fun q : unitInterval × RBody => (bodyMap b q.1).symm q.2) := by
  let R := StandardDottedComplement.radialBodyBall (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hc := continuous_ball_family (fun t => (sphereMap b t).symm) (continuous_sphereMap_symm b)
  have hi : Continuous (fun q : unitInterval × RBody => (q.1,R q.2)) :=
    continuous_fst.prodMk (R.continuous.comp continuous_snd)
  have ho := R.symm.continuous.comp (hc.comp hi)
  exact ho

/-- An ACTUAL homeomorphism of the complete original target cut ball.
Its inverse and joint continuity are proved, not supplied as a certificate. -/
def cutHomeomorph (b : Bool) : StandardSliceCut.CutSpace (1/2) ≃ₜ StandardSliceCut.CutSpace (1/2) where
  toFun q := (q.1,bodyMap b q.1 q.2)
  invFun q := (q.1,(bodyMap b q.1).symm q.2)
  left_inv q := Prod.ext rfl ((bodyMap b q.1).symm_apply_apply q.2)
  right_inv q := Prod.ext rfl ((bodyMap b q.1).apply_symm_apply q.2)
  continuous_toFun := continuous_fst.prodMk (continuous_bodyMap b)
  continuous_invFun := continuous_fst.prodMk (continuous_bodyMap_symm b)

/-- Both COMPLETE feet are mapped with their actual, separately tracked maps.
Equality of the two foot maps is NOT asserted. -/
theorem cutHomeomorph_feet (b side : Bool) (p : RBody) :
    cutHomeomorph b (StandardSliceCut.feet (1/2) side p)=
      StandardSliceCut.feet (1/2) side (bodyMap b (if side then 1 else 0) p) := rfl

end Poincare4D.ClaspBandShear
