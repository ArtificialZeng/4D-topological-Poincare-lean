import Poincare4D.FiniteKinkCoreFibers
import DifferentialGeometry.Topology.LoopSpace.InjectiveLoop

/-! Arbitrary finitely many actual disjoint embedded circles obtained from pairwise disjoint
real source segments. Injectivity is proved from the complete finite-pair
core fiber relation, without a one-pair model or a generation premise. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteKinkCoreCircles
open Set Metric Topology ContinuousMap unitInterval Function
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane)
open FiniteKinkCore
variable {n:ℕ}

def connector (k : Fin n) : Path (sourceCenter (k,true)) (sourceCenter (k,false)) where
  toFun t := ⟨Path.segment (sourceCenter (k,true):Plane) (sourceCenter (k,false):Plane) t,
    (convex_closedBall (0:Plane) (FiniteKinkPorts.outerRadius n)).segment_subset (sourceCenter (k,true)).2 (sourceCenter (k,false)).2
      ((Path.range_segment _ _).le ⟨t,rfl⟩)⟩
  continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
  source' := by apply Subtype.ext; exact (Path.segment _ _).source
  target' := by apply Subtype.ext; exact (Path.segment _ _).target

theorem connector_injective (k : Fin n) : Injective (connector k) := by
  intro s t h
  apply Path.segment_injective_of_ne (a:=(sourceCenter (k,true):Plane)) (b:=(sourceCenter (k,false):Plane))
    (fun he=>Bool.false_ne_true (congrArg Prod.snd (injective_sourceCenter (Subtype.ext he))).symm)
  exact congrArg (fun x : SourceDisk n=>(x:Plane)) h

/-- The exact Cartesian source parameterization is an increasing real segment of length two. -/
theorem connector_coe (k : Fin n) (t : I) :
    (connector k t:Plane)=((4*(k:ℝ)-1+2*(t:ℝ):ℝ):Plane) := by
  change AffineMap.lineMap (FiniteKinkPorts.center (k,true)) (FiniteKinkPorts.center (k,false)) (t:ℝ)=_
  apply Complex.ext
  · simp [AffineMap.lineMap_apply_module,FiniteKinkPorts.center,FiniteKinkPorts.centerReal]
    ring
  · simp [AffineMap.lineMap_apply_module,FiniteKinkPorts.center,FiniteKinkPorts.centerReal]

theorem connector_real (k : Fin n) (t : I) :
    (connector k t:Plane).re=4*(k:ℝ)-1+2*(t:ℝ) := by
  rw [connector_coe]
  rfl

/-- Distinct whole source segments cannot intersect. -/
theorem connector_eq_imp_index (k j : Fin n) (s t : I) (h : connector k s=connector j t) : k=j := by
  have he := congrArg (fun x : SourceDisk n=>(x:Plane).re) h
  rw [connector_real,connector_real] at he
  by_contra hkj
  have hv:k.val≠j.val := fun hh=>hkj (Fin.ext hh)
  rcases lt_or_gt_of_ne hv with hlt|hgt
  · have hg : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [s.2.2,t.2.1]
  · have hg : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [s.2.1,t.2.2]

theorem connector_center_imp_index (k j : Fin n) (b:Bool) (t : I)
    (h : connector k t=sourceCenter (j,b)) : k=j := by
  cases b
  · exact connector_eq_imp_index k j t 1 (h.trans (connector j).target.symm)
  · exact connector_eq_imp_index k j t 0 (h.trans (connector j).source.symm)

def loopPath (sign : Fin n→Bool) (k : Fin n) : Path (doublePoint sign k) (doublePoint sign k) :=
  ((connector k).map (coreDisk sign).continuous).cast (core_centers_eq sign k) rfl

def circleMap (sign : Fin n→Bool) (k : Fin n) : C(loopCircle,FiniteKinkPlumbing.Space sign) :=
  pathToCircle (loopPath sign k)

theorem circleMap_interval (sign : Fin n→Bool) (k : Fin n) (t : I) :
    circleMap sign k ((t:ℝ):loopCircle)=coreDisk sign (connector k t) :=
  pathToCircle_coe (loopPath sign k) t

theorem circleMap_zero (sign : Fin n→Bool) (k : Fin n) : circleMap sign k 0=doublePoint sign k := by
  have h := circleMap_interval sign k 0
  rw [(connector k).source] at h
  exact h.trans (core_centers_eq sign k).symm

theorem circleMap_one (sign : Fin n→Bool) (k : Fin n) :
    circleMap sign k ((1:ℝ):loopCircle)=coreDisk sign (sourceCenter (k,false)) := by
  have h := circleMap_interval sign k 1
  rw [(connector k).target] at h
  exact h

/-- No extra identification on either segment is inherited from the other kink. -/
theorem injective_circleMap (sign : Fin n→Bool) (k : Fin n) : Injective (circleMap sign k) := by
  intro θ η h
  obtain ⟨s,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective η
  rw [circleMap_interval,circleMap_interval] at h
  rcases (core_eq_iff sign (connector k s) (connector k t)).mp h with he|⟨j,b,hs,ht⟩
  · exact congrArg (fun u : I=>((u:ℝ):loopCircle)) (connector_injective k he)
  · have hkj := connector_center_imp_index k j b s hs
    subst j
    cases b
    · have hs1 : s=1 := connector_injective k (hs.trans (connector k).target.symm)
      have ht0 : t=0 := connector_injective k (ht.trans (connector k).source.symm)
      rw [hs1,ht0]
      exact AddCircle.coe_period (1:ℝ)
    · have hs0 : s=0 := connector_injective k (hs.trans (connector k).source.symm)
      have ht1 : t=1 := connector_injective k (ht.trans (connector k).target.symm)
      rw [hs0,ht1]
      exact (AddCircle.coe_period (1:ℝ)).symm

theorem isClosedEmbedding_circleMap (sign : Fin n→Bool) (k : Fin n) :
    IsClosedEmbedding (circleMap sign k) :=
  (circleMap sign k).continuous.isClosedEmbedding (injective_circleMap sign k)

/-- The actual core circles have disjoint entire images. -/
theorem disjoint_circle_images (sign : Fin n→Bool) :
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

theorem range_circle_subset_actualCore (sign : Fin n→Bool) (k : Fin n) :
    range (circleMap sign k)⊆range (coreDisk sign) := by
  rintro _ ⟨θ,rfl⟩
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective θ
  rw [circleMap_interval]
  exact mem_range_self _
end Poincare4D.FiniteKinkCoreCircles
