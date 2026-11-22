import R3CB4PlanarArc
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34
open Thm51Rows34.R2 (Plane)
open DifferentialGeometry.Topology

private abbrev RoundSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
  ⟨by simp⟩

private theorem sphere_infinite (v : RoundSphere) : Infinite RoundSphere := by
  let e := stereographic' 2 v
  have h : e.target = univ := stereographic'_target v
  exact Infinite.of_injective e.symm (by simpa [h] using e.symm.injOn)

/-- The same finite-avoidance construction on the cylindrical model of the
dual sphere. The pole is chosen away from both endpoints and protected points. -/
theorem exists_cylinderSphere_arc_avoiding_finite {x y : CylinderSphere}
    (hxy : x ≠ y) {F : Set CylinderSphere} (hF : F.Finite)
    (hx : x ∉ F) (hy : y ∉ F) :
    ∃ p : Path x y, Function.Injective p ∧ ∀ t, p t ∉ F := by
  let c : CylinderSphere ≃ₜ RoundSphere := cylinderSphereHomeomorph
  let : Infinite RoundSphere := sphere_infinite (c x)
  obtain ⟨v,hv⟩ := ((hF.insert y |>.insert x).image c).exists_notMem
  let e := stereographic' 2 v
  have ht : e.target = univ := stereographic'_target v
  have hs (z : CylinderSphere) (hz : z ∈ insert x (insert y F)) : c z ∈ e.source := by
    rw [show e.source = {v}ᶜ from stereographic'_source v]
    exact fun h => hv ⟨z,hz,h⟩
  have hxs := hs x (mem_insert _ _)
  have hys := hs y (mem_insert_of_mem _ (mem_insert _ _))
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  let read (z : CylinderSphere) : Plane := L (e (c z))
  have hread {z z' : CylinderSphere}
      (hz : c z ∈ e.source) (hz' : c z' ∈ e.source) (he : read z = read z') : z = z' :=
    c.injective (e.injOn hz hz' (L.injective he))
  have hxr : read x ∉ read '' F := by
    rintro ⟨z,hz,he⟩
    exact hx (hread (hs z (mem_insert_of_mem _ (mem_insert_of_mem _ hz))) hxs he ▸ hz)
  have hyr : read y ∉ read '' F := by
    rintro ⟨z,hz,he⟩
    exact hy (hread (hs z (mem_insert_of_mem _ (mem_insert_of_mem _ hz))) hys he ▸ hz)
  obtain ⟨p,hp,hpF⟩ := exists_planar_arc_avoiding_finite
    (fun he => hxy (hread hxs hys he)) (hF.image read) hxr hyr
  have hcont : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  let back : C(Plane,CylinderSphere) :=
    ⟨fun z => c.symm (e.symm (L.symm z)),c.symm.continuous.comp (hcont.comp L.symm.continuous)⟩
  have hback (z : CylinderSphere) (hz : c z ∈ e.source) : back (read z) = z := by
    change c.symm (e.symm (L.symm (L (e (c z))))) = z
    rw [L.symm_apply_apply,e.left_inv hz,c.symm_apply_apply]
  have hbackInj : Function.Injective back := by
    intro z z' he
    have hinj : Function.Injective e.symm := by simpa [ht] using e.symm.injOn
    exact L.symm.injective (hinj (c.symm.injective he))
  let P := (p.map back.continuous).cast (hback x hxs).symm (hback y hys).symm
  refine ⟨P,fun t u h => hp (hbackInj h),fun t h => hpF t ?_⟩
  exact ⟨P t,h,hbackInj (hback (P t) (hs _ (mem_insert_of_mem _ (mem_insert_of_mem _ h))))⟩

private theorem cast_preserves_path_homotopy {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    {p q : Path x y} (h : p.Homotopic q) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst x'
  subst y'
  exact h

namespace B4CancellingPair
variable {Q : LevelTree} {E : Row3Geometry Q} {S : B4Configuration E} (P : B4CancellingPair S)

abbrev dualJoinType :=
  Path (P.intersections.first P.positive) (P.intersections.first P.negative)

abbrev coreJoinType :=
  Path (P.intersections.second P.positive) (P.intersections.second P.negative)

/-- Replace the based access joins by paths selected on the actual two
source surfaces. The endpoint identifications are the recorded incidences. -/
def selectedLoop (α : P.dualJoinType) (β : P.coreJoinType) :
    Path (S.dual P.dualPort (P.intersections.first P.positive))
      (S.dual P.dualPort (P.intersections.first P.positive)) :=
  (α.map (S.dual P.dualPort).continuous).trans
    (((β.map (S.core P.corePort).continuous).cast P.positiveIncidence P.negativeIncidence).symm)

theorem selectedLoop_null (α : P.dualJoinType) (β : P.coreJoinType) :
    (P.selectedLoop α β).Homotopic (Path.refl _) := by
  let : SimplyConnectedSpace CylinderSphere :=
    cylinderSphereHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hα : (α.map (S.dual P.dualPort).continuous).Homotopic
      (sourceJoin (S.dual_based P.dualPort) _ _) :=
    (SimplyConnectedSpace.paths_homotopic α _).map (S.dual P.dualPort)
  have hβ : (β.map (S.core P.corePort).continuous).Homotopic
      (sourceJoin (S.core_based P.corePort) _ _) :=
    (SimplyConnectedSpace.paths_homotopic β _).map (S.core P.corePort)
  exact (hα.hcomp (cast_preserves_path_homotopy hβ
    P.positiveIncidence P.negativeIncidence).symm₂).trans P.loop_null

/-- Distinct source endpoints give embedded source arcs avoiding any finite
list of other parameters, with the same null loop in the complement. -/
theorem select_source_arcs {F : Set CylinderSphere} {G : Set Plane}
    (hF : F.Finite) (hG : G.Finite)
    (hα : P.intersections.first P.positive ≠ P.intersections.first P.negative)
    (hβ : P.intersections.second P.positive ≠ P.intersections.second P.negative)
    (hx : P.intersections.first P.positive ∉ F) (hx' : P.intersections.first P.negative ∉ F)
    (hy : P.intersections.second P.positive ∉ G) (hy' : P.intersections.second P.negative ∉ G) :
    ∃ (α : P.dualJoinType) (β : P.coreJoinType),
      Function.Injective α ∧ (∀ t, α t ∉ F) ∧ Function.Injective β ∧ (∀ t, β t ∉ G) ∧
        (P.selectedLoop α β).Homotopic (Path.refl _) := by
  obtain ⟨α,hi,havoid⟩ := exists_cylinderSphere_arc_avoiding_finite hα hF hx hx'
  obtain ⟨β,hj,havoid'⟩ := exists_planar_arc_avoiding_finite hβ hG hy hy'
  exact ⟨α,β,hi,havoid,hj,havoid',P.selectedLoop_null α β⟩

end B4CancellingPair
end Poincare4D.Row34R3
