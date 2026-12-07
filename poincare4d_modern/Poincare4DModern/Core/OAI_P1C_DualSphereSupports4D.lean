import Poincare4DModern.Core.OAI_P1C_SecondLayerProof4D
import Poincare4DModern.Core.OAIGeometricMeridianFilling4D

/-! Geometric meridian supports from actual transverse spheres. The
local meridian of a sphere transverse at one regular point is filled
in the punctured sphere, with no ambient filling assumption. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- The image of a single geometrically transverse sphere is a
meridian support, provided its only contact with the *whole* sheet
support is the designated transverse point and the sphere image has
an inessential neighborhood in the actual open model region.

The sphere is allowed to be immersed away from the transverse patch.
The meridian filling takes place in its own punctured image, not
in an unspecified ambient complement. -/
theorem meridianSupport_of_dualSphere_P1C
    {V W : Set complexTwoSpace} {x : complexTwoSpace}
    (s : C(SphereS2, complexTwoSpace)) (p : SphereS2)
    (hit : s p = x) (unique : ∀ u, s u ∈ W → u = p)
    (regular : RegularSheetPoint W x)
    (o : IsOpen V) (extOpen : IsOpen (V \ W))
    (iness : HasInessentialNeighborhood V (range s))
    {f : coordinatePlane → complexTwoSpace}
    (sq : TransverseSquare W x f)
    (patch : coordinatePlane → SphereS2)
    (patchCont : ContinuousOn patch centeredSquare)
    (patchEq : EqOn f (s ∘ patch) centeredSquare) :
    MeridianSupport V W x (range s) := by
  have hc : IsCompact (range s) := isCompact_range s.continuous
  have mapSq : MapsTo f centeredSquare (range s) := fun u hu =>
    ⟨patch u, (patchEq hu).symm⟩
  have perimeter := square_crossing.admissibleBoundary.compactOpenNhds
  let l : timeParameter → SphereS2 :=
    patch ∘ rectangleLoop halfInterval halfInterval
  have hlc : Continuous l :=
    (patchCont.mono sdiff_subset).comp_continuous perimeter.continuous perimeter.mapsInto
  have hlend : l 1 = l 0 := by simp [l]
  obtain ⟨gamma, hgamma, hfactor⟩ := exists_circle_factorization hlc hlend
  let g : C(BoundaryS1, SphereS2) := ⟨gamma, hgamma⟩
  have hmiss (z : BoundaryS1) : g z ≠ p := by
    obtain ⟨t, rfl⟩ := planeCircleParam_surj z
    change gamma (planeCircleParam t) ≠ p
    rw [← show l t = gamma (planeCircleParam t) from congrFun hfactor t]
    intro eq
    have hq := perimeter.mapsInto t
    exact sq.avoids hq (by
      rw [patchEq hq.1]
      change s (l t) ∈ W
      rw [eq, hit]
      exact regular.mem_support)
  obtain ⟨F, hb, hfmiss⟩ := exists_puncturedSphere_meridianFill p g hmiss
  let L := range s \ W
  let gl : BoundaryS1 → L := fun z =>
    ⟨s (g z), ⟨⟨_, rfl⟩, fun h => hmiss z (unique _ h)⟩⟩
  let Dl : ClosedD2 → L := fun u =>
    ⟨s (F u), ⟨⟨_, rfl⟩, fun h => hfmiss u (unique _ h)⟩⟩
  have hd : HasDiskExtension gl := by
    refine ⟨Dl, (s.continuous.comp F.continuous).subtype_mk _, ?_⟩
    funext z
    apply Subtype.ext
    exact congrArg s (hb z)
  apply sq.meridianSupport regular o extOpen mapSq hc iness
  · rintro y ⟨⟨u, rfl⟩, h⟩
    rw [unique u h, hit]
    exact ⟨0, zero_mem_square, sq.center_eq⟩
  · apply sq.finiteDisjointSupports_trivialTransport mapSq
    intro D _ H hH
    have hHL : IsPathTransport (univ : Set L) (fun q => H (Subtype.val ∘ q)) :=
      hH.pullback continuous_subtype_val.continuousOn (fun q _ => q.2)
    have he := hd.trivialForAllTransports _ hHL
    change H (Subtype.val ∘ (gl ∘ planeCircleParam)) = 1 at he
    have heq : Subtype.val ∘ (gl ∘ planeCircleParam) =
        f ∘ rectangleLoop halfInterval halfInterval := by
      funext t
      change s (gamma (planeCircleParam t)) = f (rectangleLoop halfInterval halfInterval t)
      rw [← show l t = gamma (planeCircleParam t) from congrFun hfactor t]
      exact (patchEq (perimeter.mapsInto t).1).symm
    rwa [heq] at he

/-- Use actual geometric root transverse points in a connected
regular root region, rather than requiring those points to lie
literally in the collar. This is the location relevant to the
V3 root normal patch. -/
theorem hasFiniteDisjointSupports_of_connectedSeeds_P1C
    {I : Type} [Finite I] {V W : Set complexTwoSpace}
    {G : TowerFamily I V} (propagates : G.CapCondition W)
    (openData : SupportConditions V W TowerFamily.emptyObstacles)
    (P : I → Set complexTwoSpace)
    (region : ∀ i, P i ⊆ regularLocus W ∧ IsPreconnected (P i) ∧
      (G i).collar.interiorSupport ⊆ P i)
    (seed : ∀ {J : Type} [Finite J], ∀ i : J → I,
      ∃ (x : J → complexTwoSpace) (K : J → Set complexTwoSpace),
        (∀ j, x j ∈ P (i j)) ∧
        (∀ j, MeridianSupport V W (x j) (K j)) ∧
        Pairwise (Disjoint on K)) :
    HasFiniteDisjointSupports V W TowerFamily.emptyObstacles (regularLocus W) := by
  apply propagates.supports_of_distinct_representatives openData
  intro J _ i
  obtain ⟨x, K, hx, hK, hw⟩ := seed i
  obtain ⟨hi, hs⟩ := TowerFamily.exists_injective_supported hK hw
    (show ∅ ∈ TowerFamily.emptyObstacles from rfl) (fun _ => disjoint_empty _)
  have inf (j : J) : ((G (i j)).collar.interiorSupport).Infinite :=
    (show RegularSheetGerm W (G (i j)).collar.interiorSupport from
      ⟨propagates.collar_subset_regularLocus _, propagates.area _⟩).infinite
      (((G (i j)).collar.outer 1).exists.imp fun _ h => h)
  obtain ⟨z, hz, hzn⟩ := exists_distinct_representatives (s := (univ : Set J))
    finite_univ (fun j _ => inf j) (finite_range x)
  have sep : Disjoint (x '' univ) (z '' univ) := by
    refine disjoint_right.mpr ?_
    rintro _ ⟨j, _, rfl⟩
    rw [image_univ]
    exact (hzn j trivial).2
  have hh : HasDisjointSupports V W TowerFamily.emptyObstacles (z '' univ ∪ ∅) := by
    apply HasDisjointSupports.image_union (x := x) (P := fun j => P (i j)) openData
      finite_univ
      (fun j _ => ⟨(region _).1, (region _).2.1, hx j, (region _).2.2 (hzn j trivial).1⟩)
      hi.injOn hz sep finite_empty (disjoint_empty _) (disjoint_empty _)
    simpa using hs
  refine ⟨z, injOn_univ.mp hz, fun j => (hzn j trivial).1, ?_⟩
  simpa using hh

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.meridianSupport_of_dualSphere_P1C
#print axioms Poincare4DModern.Core.hasFiniteDisjointSupports_of_connectedSeeds_P1C
