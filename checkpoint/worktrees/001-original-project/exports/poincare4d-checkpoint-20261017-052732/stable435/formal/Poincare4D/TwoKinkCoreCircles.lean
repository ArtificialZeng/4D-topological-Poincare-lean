import Poincare4D.TwoKinkCoreFibers
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop

/-! Two actual disjoint embedded circles obtained from the two disjoint
real source segments. Injectivity is proved from the complete two-pair
core fiber relation, without a one-pair model or a generation premise. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkCoreCircles
open Set Metric Topology ContinuousMap unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open TwoKinkCore

def connector (k : Bool) : Path (sourceCenter (k,false)) (sourceCenter (k,true)) where
  toFun t := ⟨Path.segment (sourceCenter (k,false):Plane) (sourceCenter (k,true):Plane) t,
    (convex_closedBall (0:Plane) 3).segment_subset (sourceCenter (k,false)).2 (sourceCenter (k,true)).2
      ((Path.range_segment _ _).le ⟨t,rfl⟩)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := by apply Subtype.ext; exact (Path.segment _ _).source
  target' := by apply Subtype.ext; exact (Path.segment _ _).target

theorem connector_injective (k : Bool) : Injective (connector k) := by
  intro s t h
  apply Path.segment_injective_of_ne (a:=(sourceCenter (k,false):Plane)) (b:=(sourceCenter (k,true):Plane))
    (fun he=>Bool.false_ne_true (congrArg Prod.snd (injective_sourceCenter (Subtype.ext he))))
  exact congrArg (fun x : SourceDisk=>(x:Plane)) h

/-- The exact Cartesian source parameterization is a real unit-length segment. -/
theorem connector_coe (k : Bool) (t : I) :
    (connector k t:Plane)=(((if k then 1 else -1)-1/2+(t:ℝ):ℝ):Plane) := by
  change AffineMap.lineMap (TwoKinkPorts.center (k,false)) (TwoKinkPorts.center (k,true)) (t:ℝ)=_
  apply Complex.ext
  · cases k <;> simp [AffineMap.lineMap_apply_module,TwoKinkPorts.center] <;> ring
  · cases k <;> simp [AffineMap.lineMap_apply_module,TwoKinkPorts.center]

theorem connector_real (k : Bool) (t : I) :
    (connector k t:Plane).re=(if k then 1 else -1)-1/2+(t:ℝ) := by
  rw [connector_coe]
  rfl

/-- The two whole source segments cannot intersect. -/
theorem connector_eq_imp_index (k j : Bool) (s t : I) (h : connector k s=connector j t) : k=j := by
  have he := congrArg (fun x : SourceDisk=>(x:Plane).re) h
  rw [connector_real,connector_real] at he
  cases k <;> cases j
  · rfl
  · norm_num at he
    linarith [s.2.2,t.2.1]
  · norm_num at he
    linarith [s.2.1,t.2.2]
  · rfl

theorem connector_center_imp_index (k j b : Bool) (t : I)
    (h : connector k t=sourceCenter (j,b)) : k=j := by
  cases b
  · exact connector_eq_imp_index k j t 0 (h.trans (connector j).source.symm)
  · exact connector_eq_imp_index k j t 1 (h.trans (connector j).target.symm)

def loopPath (sign : Bool→Bool) (k : Bool) : Path (doublePoint sign k) (doublePoint sign k) :=
  ((connector k).map (coreDisk sign).continuous).cast rfl (core_centers_eq sign k)

def circleMap (sign : Bool→Bool) (k : Bool) : C(loopCircle,TwoKinkPlumbing.Space sign) :=
  pathToCircle (loopPath sign k)

theorem circleMap_interval (sign : Bool→Bool) (k : Bool) (t : I) :
    circleMap sign k ((t:ℝ):loopCircle)=coreDisk sign (connector k t) :=
  pathToCircle_coe (loopPath sign k) t

theorem circleMap_zero (sign : Bool→Bool) (k : Bool) : circleMap sign k 0=doublePoint sign k := by
  have h := circleMap_interval sign k 0
  rw [(connector k).source] at h
  exact h

theorem circleMap_one (sign : Bool→Bool) (k : Bool) :
    circleMap sign k ((1:ℝ):loopCircle)=coreDisk sign (sourceCenter (k,true)) := by
  have h := circleMap_interval sign k 1
  rw [(connector k).target] at h
  exact h

/-- No extra identification on either segment is inherited from the other kink. -/
theorem injective_circleMap (sign : Bool→Bool) (k : Bool) : Injective (circleMap sign k) := by
  intro θ η h
  obtain ⟨s,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective η
  rw [circleMap_interval,circleMap_interval] at h
  rcases (core_eq_iff sign (connector k s) (connector k t)).mp h with he|⟨j,b,hs,ht⟩
  · exact congrArg (fun u : I=>((u:ℝ):loopCircle)) (connector_injective k he)
  · have hkj := connector_center_imp_index k j b s hs
    subst j
    cases b
    · have hs0 : s=0 := connector_injective k (hs.trans (connector k).source.symm)
      have ht1 : t=1 := connector_injective k (ht.trans (connector k).target.symm)
      rw [hs0,ht1]
      exact (AddCircle.coe_period (1:ℝ)).symm
    · have hs1 : s=1 := connector_injective k (hs.trans (connector k).target.symm)
      have ht0 : t=0 := connector_injective k (ht.trans (connector k).source.symm)
      rw [hs1,ht0]
      exact AddCircle.coe_period (1:ℝ)

theorem isClosedEmbedding_circleMap (sign : Bool→Bool) (k : Bool) :
    IsClosedEmbedding (circleMap sign k) :=
  (circleMap sign k).continuous.isClosedEmbedding (injective_circleMap sign k)

/-- The two actual core circles have disjoint entire images. -/
theorem disjoint_circle_images (sign : Bool→Bool) :
    Pairwise (fun k j=>Disjoint (range (circleMap sign k)) (range (circleMap sign j))) := by
  intro k j hkj
  rw [disjoint_left]
  rintro _ ⟨θ,rfl⟩ ⟨η,h⟩
  obtain ⟨s,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective η
  rw [circleMap_interval,circleMap_interval] at h
  rcases (core_eq_iff sign (connector j t) (connector k s)).mp h with he|⟨l,b,ht,hs⟩
  · exact hkj (connector_eq_imp_index j k t s he).symm
  · exact hkj ((connector_center_imp_index k l (!b) s hs).trans
      (connector_center_imp_index j l b t ht).symm)

theorem range_circle_subset_actualCore (sign : Bool→Bool) (k : Bool) :
    range (circleMap sign k)⊆range (coreDisk sign) := by
  rintro _ ⟨θ,rfl⟩
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [circleMap_interval]
  exact mem_range_self _
end Poincare4D.TwoKinkCoreCircles
