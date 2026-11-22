import B7PositiveBoundaryAdjunction
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open Set Metric Topology
namespace Poincare4D.B7PositiveRoot

open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract (PositiveBoundary)
variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

def cylinderOverlap : Set (PositiveBoundary s) :=
  range (fun x : TorusCylinder => cellToPositive s ⟨k,x⟩) ∩ range (outsideToPositive s)

def overlapPoint (x : Bool × RimPort) : ↥(cylinderOverlap s k) :=
  ⟨outsideToPositive s (attachOutside ⟨(k,x.1),x.2⟩),
    ⟨⟨cylinderEnd (s k) x.1 x.2, boundary_coherence s ⟨(k,x.1),x.2⟩⟩, mem_range_self _⟩⟩

private theorem continuous_overlapPoint : Continuous (overlapPoint s k) := by
  have hport : Continuous (fun x : Bool × RimPort => traceIn (⟨(k,x.1),x.2⟩ : BoundaryTrace n)) := by
    apply continuous_prod_of_discrete_left.mpr
    intro e
    have he : Continuous (@Sigma.mk (FiniteKinkPorts.Label n)
        (fun _ => GlobalSelfPlumbing.Torus) (k,e)) := continuous_sigmaMk
    exact he.comp continuous_rimPortToTorus
  have hbase : Continuous (fun x : Bool × RimPort => (attachOutside
      (⟨(k,x.1),x.2⟩ : BoundaryTrace n)).1) := by
    change Continuous (fun x : Bool × RimPort =>
      (FiniteKinkPorts.outsidePort (traceIn (⟨(k,x.1),x.2⟩ : BoundaryTrace n))).1)
    have hf : Continuous (fun u : FiniteKinkPorts.Outside n => u.1) := continuous_fst
    exact hf.comp ((FiniteKinkPorts.continuous_outsidePort n).comp hport)
  exact ((continuous_outsideToPositive s).comp
    (hbase.prodMk (continuous_snd.comp continuous_snd))).subtype_mk _

private theorem injective_overlapPoint : Function.Injective (overlapPoint s k) := by
  intro x y h
  have ho := outsideToPositive_injective s (congrArg Subtype.val h)
  have ht := FiniteKinkPorts.injective_outsidePort n (congrArg outsideRimIn ho)
  refine Prod.ext (congrArg (fun a : FiniteKinkPorts.Trace n => a.1.2) ht) (Prod.ext ?_ ?_)
  · exact congrArg (fun a : FiniteKinkPorts.Trace n => a.2.1) ht
  · exact Subtype.ext (congrArg (fun a : FiniteKinkPorts.Trace n => a.2.2.val) ht)

private theorem surjective_overlapPoint : Function.Surjective (overlapPoint s k) := by
  rintro ⟨_,⟨⟨x,rfl⟩,⟨p,hp⟩⟩⟩
  obtain ⟨⟨⟨j,e⟩,q⟩,hc,ho⟩ := (cell_eq_outside_iff s ⟨k,x⟩ p).mp hp.symm
  have hj : j = k := congrArg Sigma.fst hc
  subst j
  exact ⟨(e,q), Subtype.ext ((congrArg (outsideToPositive s) ho).trans hp)⟩

/-- Each literal cylinder meets the outside piece in the two complete
port rims. The Boolean coordinate retains the original labels. -/
def cylinderOverlapHomeo : (Bool × RimPort) ≃ₜ ↥(cylinderOverlap s k) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (overlapPoint s k)
      ⟨injective_overlapPoint s k, surjective_overlapPoint s k⟩)
    (continuous_overlapPoint s k)

theorem cylinderOverlapHomeo_original (e : Bool) (p : RimPort) :
    (cylinderOverlapHomeo s k (e,p)).val.val =
      FiniteKinkPlumbing.outsideInclusion s
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus p⟩) := rfl

theorem rimPort_pathConnected : PathConnectedSpace RimPort := by
  have hd : 1 < Module.rank ℝ Plane := by rw [Complex.rank_real_complex]; norm_num
  let : PathConnectedSpace ↥(sphere (0 : Plane) portRadius) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hd _ (by norm_num [portRadius]))
  let : PathConnectedSpace ↥(sphere (0 : Plane) normalRadius) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hd _ (by norm_num [normalRadius]))
  infer_instance

def overlapLabel (x : ↥(cylinderOverlap s k)) : Bool :=
  ((cylinderOverlapHomeo s k).symm x).1

theorem overlapLabel_apply (e : Bool) (p : RimPort) :
    overlapLabel s k (cylinderOverlapHomeo s k (e,p)) = e := by
  unfold overlapLabel
  rw [Homeomorph.symm_apply_apply]

theorem overlap_pathComponent (e : Bool) (p : RimPort) :
    pathComponent (cylinderOverlapHomeo s k (e,p)) =
      range (fun q : RimPort => cylinderOverlapHomeo s k (e,q)) := by
  let S : Set ↥(cylinderOverlap s k) := (overlapLabel s k) ⁻¹' {e}
  have hS : IsClopen S := (isClopen_discrete {e}).preimage
    (continuous_fst.comp (cylinderOverlapHomeo s k).symm.continuous)
  have he : cylinderOverlapHomeo s k (e,p) ∈ S := by
    change overlapLabel s k (cylinderOverlapHomeo s k (e,p)) = e
    exact overlapLabel_apply s k e p
  apply subset_antisymm
  · intro y hy
    have hyn : y ∈ S := hS.connectedComponent_subset he (pathComponent_subset_component _ hy)
    obtain ⟨⟨d,q⟩,rfl⟩ := (cylinderOverlapHomeo s k).surjective y
    change overlapLabel s k (cylinderOverlapHomeo s k (d,q)) = e at hyn
    rw [overlapLabel_apply] at hyn
    subst d
    exact mem_range_self q
  · rintro _ ⟨q,rfl⟩
    let : PathConnectedSpace RimPort := rimPort_pathConnected
    exact (PathConnectedSpace.joined p q).map
      ((cylinderOverlapHomeo s k).continuous.comp (continuous_const.prodMk continuous_id))

end Poincare4D.B7PositiveRoot
