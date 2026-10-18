import ReverseClaspTubeHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspSpanning ClaspHomology DifferentialGeometry.Topology

def smallDomainMap (b : Bool) (k : Fin 4) (r : ℝ)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) :
    C(ball (0:ℂ) r,domainPoint b k) :=
  ⟨fun z => ⟨(root k:ℂ)+(z:ℂ),hs z⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

def smallLongitude (b : Bool) (k : Fin 4) (r : ℝ)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) : C(ball (0:ℂ) r,Circle) :=
  ContinuousMap.fst.comp ((domainParameters b k).comp (smallDomainMap b k r hs))

def smallSphereMap (b : Bool) (k : Fin 4) (r : ℝ)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) :
    C(ball (0:ℂ) r,ClaspSpanning.SphereThree) :=
  (reverseDisk b).comp ((localInclusion k).comp (smallToLocal b k r hs))

theorem smallSphereMap_pair (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) :
    MapsTo (smallSphereMap b k r hs) (ballPuncture r hr) (coreComplementSet b) :=
by
  intro z hz
  exact reverseDisk_mapsTo b (smallToLocal_pair b k r hr hs hz)

theorem smallNormal_bound (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k)
    (h : C(ball (0:ℂ) r,ℂ))
    (he : ∀ z, h z=normalCoordinate b k ((root k:ℂ)+(z:ℂ))) :
    ∀ z : ballPuncture r hr, ‖h z.val‖≤1/100 := by
  intro z
  rw [he]
  exact (hs z.val).2.2.2.le

/-- Literal equality of the actual punctured disk map and the actual reflected
radial tube, with every coordinate taken from the frozen original formulas. -/
theorem small_punctured_factorization (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k)
    (h : C(ball (0:ℂ) r,ℂ))
    (he : ∀ z, h z=normalCoordinate b k ((root k:ℂ)+(z:ℂ)))
    (hp : MapsTo h (ballPuncture r hr) puncturedPlane) :
    singularPairRestriction (smallSphereMap b k r hs) (smallSphereMap_pair b k r hr hs)=
      (radialTube b).comp (tubeCoordinates (ballPuncture r hr) (smallLongitude b k r hs)
        h hp (smallNormal_bound b k r hr hs h he)) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  apply Subtype.ext
  let p := smallDomainMap b k r hs z.val
  have hf := domain_factorization b k p
  have hd : radialDisk
      (tubeCoordinates (ballPuncture r hr) (smallLongitude b k r hs) h hp
        (smallNormal_bound b k r hr hs h he) z).1
      (tubeCoordinates (ballPuncture r hr) (smallLongitude b k r hs) h hp
        (smallNormal_bound b k r hr hs h he) z).2.2=(domainParameters b k p).2 := by
    apply Subtype.ext
    rw [tubeCoordinates_normal,he]
    rfl
  change (reverseDisk b (domainDiskPoint b k p)).val=
    (orientedTube b ((domainParameters b k p).1,_)).val
  rw [hd]
  exact hf

/-- The shrinking inclusion commutes with pushing by the actual sphere disk
and with the actual relative connecting homomorphism. -/
theorem small_contribution_natural (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k)
    (a : integralRelativeHomology 2 (ballPuncture r hr)) :
    localContribution b k
      (integralRelativeHomologyMap 2 (smallToLocal b k r hs) (smallToLocal_pair b k r hr hs) a)=
    Hmap (singularPairRestriction (smallSphereMap b k r hs) (smallSphereMap_pair b k r hr hs))
      (integralRelativeConnecting 1 (ballPuncture r hr) a) := by
  have hcomp :
      (integralRelativeHomologyMap 2 (reverseDisk b) (reverseDisk_mapsTo b)).comp
        ((localRelativeInclusion k).comp
          (integralRelativeHomologyMap 2 (smallToLocal b k r hs) (smallToLocal_pair b k r hr hs)))=
      integralRelativeHomologyMap 2 (smallSphereMap b k r hs) (smallSphereMap_pair b k r hr hs) := by
    unfold localRelativeInclusion
    rw [←integralRelativeHomologyMap_comp,←integralRelativeHomologyMap_comp]
    rfl
  have hn := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1 (smallSphereMap b k r hs) (smallSphereMap_pair b k r hr hs)) a
  change Hmap (singularPairRestriction (smallSphereMap b k r hs) (smallSphereMap_pair b k r hr hs))
    (integralRelativeConnecting 1 (ballPuncture r hr) a)=integralRelativeConnecting 1 (coreComplementSet b)
    (integralRelativeHomologyMap 2 (smallSphereMap b k r hs) (smallSphereMap_pair b k r hr hs) a) at hn
  exact (congrArg (integralRelativeConnecting 1 (coreComplementSet b))
    (LinearMap.congr_fun hcomp a)).trans hn.symm

/-- The requested local equation for the SAME frozen disk, core, parallel,
and outward-oriented reflected tube. No homology-value premise is supplied. -/
theorem actual_local_contribution (b : Bool) (k : Fin 4) (c : H1 Circle) :
    localContribution b k (localDiskClass c k)=
      localSign b k • Hmap (normalMeridian b) c := by
  obtain ⟨r,hr,hs,h,he,hp,hdegree⟩ := actual_normal_local_homology b k
  change MapsTo h (ballPuncture r hr) puncturedPlane at hp
  have hd : integralRelativeHomologyMap 2 h hp (smallDiskClass r hr c)=
      localSign b k • originDiskClass c := by
    exact LinearMap.congr_fun hdegree (originDiskClass c)
  have ht := tubeCoordinates_boundary b (ballPuncture r hr) (smallLongitude b k r hs)
    h hp (smallNormal_bound b k r hr hs h he) (smallDiskClass r hr c)
  rw [hd,map_zsmul,map_zsmul,map_zsmul,phase_origin_boundary] at ht
  have hf := congrArg
    (fun f : C(ballPuncture r hr,CurveComplement b) =>
      Hmap f (integralRelativeConnecting 1 (ballPuncture r hr) (smallDiskClass r hr c)))
    (small_punctured_factorization b k r hr hs h he hp)
  rw [←localDiskClass_from_small b k r hr hs c,small_contribution_natural]
  exact hf.trans ht

/-- Original intrinsic zero framing, for BOTH signs and arbitrary integral
circle classes, in the complement of the unchanged original sphere curve. -/
theorem frozen_zeroFraming (b : Bool) : ClaspSpanning.ZeroFraming b := by
  intro c
  change Hmap (parallelInComplement b) c=0
  rw [frozen_parallel_homology_sum]
  simp_rw [actual_local_contribution]
  cases b <;> simp [Fin.sum_univ_succ,localSign,two_smul]

end Poincare4D.ReverseClasp
