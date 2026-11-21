import R3CB4Initial
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace Poincare4D.Row34R3
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (Plane)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open GlobalSelfPlumbing (portRadius)
open DifferentialGeometry.Topology (invariance_of_domain_open_map)

abbrev KinkOpenDisk := ball (0 : Plane) portRadius

def kinkDiskZero : KinkOpenDisk :=
  ⟨0,mem_ball_self (by norm_num [portRadius])⟩

private def inClosed (z : KinkOpenDisk) : GlobalPlumbingCore.SmallDisk :=
  ⟨z.val,ball_subset_closedBall z.property⟩

/-- The two actual axis disks inside a last-block kink in the corrected stage. -/
def initialKinkDisk (Q : LevelTree) (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) : C(KinkOpenDisk,Stage Q 2) := by
  let w := (Q.children 1).symm a
  let s := Q.sign 2 w
  exact ⟨fun z => blockIn Q 2 2 le_rfl w
    (FiniteKinkPlumbing.localInclusion s k (GlobalPlumbingCore.localAxis (s k) b (inClosed z))),
    (blockIn Q 2 2 le_rfl w).continuous.comp
      ((FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).continuous.comp
        ((GlobalPlumbingCore.continuous_localAxis (s k) b).comp
          (continuous_subtype_val.subtype_mk _)))⟩

theorem initialKinkDisk_injective (Q : LevelTree) (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) : Injective (initialKinkDisk Q a k b) := by
  intro u v h
  let w := (Q.children 1).symm a
  let s := Q.sign 2 w
  have h₁ := SmoothStageLead.blockIn_injective Q 2 2 le_rfl w h
  have h₂ := (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).injective h₁
  exact Subtype.ext (congrArg (fun z : GlobalPlumbingCore.SmallDisk => (z : Plane))
    (GlobalPlumbingCore.injective_localAxis (s k) b h₂))

theorem initialKinkDisk_cross (Q : LevelTree) (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (u v : KinkOpenDisk) :
    initialKinkDisk Q a k false u = initialKinkDisk Q a k true v ↔
      u = kinkDiskZero ∧ v = kinkDiskZero := by
  let w := (Q.children 1).symm a
  let s := Q.sign 2 w
  change blockIn Q 2 2 le_rfl w (FiniteKinkPlumbing.localInclusion s k
      (GlobalPlumbingCore.localAxis (s k) false (inClosed u))) =
    blockIn Q 2 2 le_rfl w (FiniteKinkPlumbing.localInclusion s k
      (GlobalPlumbingCore.localAxis (s k) true (inClosed v))) ↔ _
  rw [(SmoothStageLead.blockIn_injective Q 2 2 le_rfl w).eq_iff,
    (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s k).injective.eq_iff,
    GlobalPlumbingCore.localAxis_cross_iff]
  exact ⟨fun ⟨hu,hv⟩ => ⟨Subtype.ext hu,Subtype.ext hv⟩,
    fun ⟨hu,hv⟩ => ⟨congrArg Subtype.val hu,congrArg Subtype.val hv⟩⟩

theorem initialKinkDisk_subset_extendedCore (Q : LevelTree) (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) :
    range (initialKinkDisk Q a k b) ⊆ extendedCoreSet Q a := by
  rintro _ ⟨z,rfl⟩
  let w := (Q.children 1).symm a
  let s := Q.sign 2 w
  let x := GlobalPlumbingCore.localAxis (s k) b (inClosed z)
  have hm : FiniteKinkPlumbing.localInclusion s k x ∈ range (FiniteKinkCore.coreDisk s) := by
    rw [FiniteKinkRetraction.range_coreDisk]
    exact Or.inr ⟨⟨k,x⟩,(GlobalPlumbingCore.localAxes_iff (s k) x).mpr ⟨b,inClosed z,rfl⟩,rfl⟩
  obtain ⟨p,hp⟩ := hm
  have he : extDisk Q a p = initialKinkDisk Q a k b z :=
    congrArg (blockIn Q 2 2 le_rfl w) hp
  exact he ▸ extDisk_mem_extendedCoreSet Q a p

private theorem open_range_of_disk_injection (g : C(KinkOpenDisk,Plane)) (hg : Injective g) :
    IsOpen (range g) := by
  classical
  let f (z : Plane) := if hz : z ∈ KinkOpenDisk then g ⟨z,hz⟩ else 0
  have hf (z : KinkOpenDisk) : f z.val = g z := dite_eq_left z.property
  have hcont : ContinuousOn f KinkOpenDisk := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr (fun z => (hf z).symm)
  have hinj : InjOn f KinkOpenDisk := by
    intro x hx y hy he
    exact congrArg Subtype.val (hg ((hf ⟨x,hx⟩).symm.trans (he.trans (hf ⟨y,hy⟩))))
  have hrange : f '' KinkOpenDisk = range g := by
    apply Subset.antisymm
    · rintro y ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,(hf ⟨z,hz⟩).symm⟩
    · rintro y ⟨z,rfl⟩
      exact ⟨z.val,z.property,hf z⟩
  rw [← hrange]
  exact invariance_of_domain_open_map f KinkOpenDisk isOpen_ball hcont hinj

/-- Invariance of domain forces a self-incidence in any proper plane
whose image retains both actual axis disks of a prescribed kink. -/
theorem core_not_injective_of_retained_kink {Q : LevelTree} (c : C(Plane,Complement Q))
    (hc : IsProperMap c) (a : PortIndex Q 1) (k : Fin (childCount Q 1 a))
    (haxes : ∀ b, range (initialKinkDisk Q a k b) ⊆ Subtype.val '' range c) :
    ¬ Injective c := by
  intro hinj
  let f : Plane → Stage Q 2 := Subtype.val ∘ c
  have he : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (IsClosedEmbedding.of_continuous_injective_isClosedMap c.continuous hinj
      hc.isClosedMap).toIsEmbedding
  have frange : range f = Subtype.val '' range c := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨c z,mem_range_self z,rfl⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
  let h : Plane ≃ₜ ↥(range f) := he.toHomeomorph
  have hmem (b : Bool) (z : KinkOpenDisk) : initialKinkDisk Q a k b z ∈ range f := by
    rw [frange]
    exact haxes b (mem_range_self z)
  let lift (b : Bool) (z : KinkOpenDisk) : ↥(range f) := ⟨_,hmem b z⟩
  have hlift (b : Bool) : Continuous (lift b) :=
    (initialKinkDisk Q a k b).continuous.subtype_mk (hmem b)
  let g (b : Bool) : C(KinkOpenDisk,Plane) :=
    ⟨fun z => h.symm (lift b z),h.symm.continuous.comp (hlift b)⟩
  have hg (b : Bool) : Injective (g b) := fun _ _ heq =>
    initialKinkDisk_injective Q a k b (congrArg Subtype.val (h.symm.injective heq))
  have hr : range (g false) ∩ range (g true) = {g false kinkDiskZero} := by
    apply Subset.antisymm
    · rintro y ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      have heq := congrArg Subtype.val (h.symm.injective (hu.trans hv.symm))
      have hz := ((initialKinkDisk_cross Q a k u v).mp heq).1
      simpa only [mem_singleton_iff,hz] using hu.symm
    · rintro _ rfl
      have hz := (initialKinkDisk_cross Q a k kinkDiskZero kinkDiskZero).mpr ⟨rfl,rfl⟩
      exact ⟨mem_range_self _,⟨kinkDiskZero,congrArg h.symm (Subtype.ext hz.symm)⟩⟩
  exact not_isOpen_singleton _ (hr ▸ (open_range_of_disk_injection _ (hg false)).inter
    (open_range_of_disk_injection _ (hg true)))

theorem originalCore_not_injective {Q : LevelTree} (E : Row3Geometry Q)
    (a : PortIndex Q 1) (k : Fin (childCount Q 1 a)) : ¬ Injective (E.core a) :=
  core_not_injective_of_retained_kink (E.core a) (E.core_proper a) a k
    (fun b => E.core_image a ▸ initialKinkDisk_subset_extendedCore Q a k b)

theorem originalCore_crossing_count_positive {Q : LevelTree} (hQ : LowNonterminal Q 2)
    (E : Row3Geometry Q) (a : PortIndex Q 1) (N : NormalCrossings (E.core_immersion a)) :
    0 < N.count := by
  classical
  let k : Fin (childCount Q 1 a) := ⟨0,hQ 2 le_rfl ((Q.children 1).symm a)⟩
  by_contra h
  apply originalCore_not_injective E a k
  intro u v he
  by_contra huv
  obtain ⟨i,_⟩ := (N.complete u v huv).mp he
  exact h (Nat.zero_lt_of_lt i.isLt)

end Poincare4D.Row34R3
