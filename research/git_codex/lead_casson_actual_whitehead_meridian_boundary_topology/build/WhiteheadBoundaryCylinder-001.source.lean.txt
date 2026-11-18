import WhiteheadBoundaryCollar

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Metric Real Topology
open ActualSignedRamifiedDesignBridge (Parameters)

abbrev Cylinder := ℝ × DiskEdge

def cylinderProjection : C(Cylinder, outerBoundary) :=
  ⟨fun x => outerProduct.symm ((x.1 : Real.Angle),x.2),
    outerProduct.symm.continuous.comp
      ((whiteheadAngleCover.continuous.comp continuous_fst).prodMk continuous_snd)⟩

theorem cylinderProjection_localHomeomorph : IsLocalHomeomorph cylinderProjection := by
  apply outerProduct.symm.isLocalHomeomorph.comp
  apply IsLocalHomeomorph.mk
  intro p
  obtain ⟨e,he,heq⟩ := whiteheadAngleCover.isLocalHomeomorph p.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl DiskEdge), ⟨he, mem_univ _⟩, ?_⟩
  intro x hx
  exact Prod.ext (congrFun heq x.1) rfl

structure EdgeCollarLift {d : C(Disk, Parameters)} (c : BoundaryBicollar d) where
  lift : C(DiskEdge × CollarTime,Cylinder)
  projects : ∀ q, cylinderProjection (lift q) = edgeCollar c q

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

theorem edgeCollarLift_exists : Nonempty (EdgeCollarLift c) := by
  let := disk_contractible
  let := time_contractible
  let : LocallyPathConnectedSpace Disk := (convex_closedBall _ _).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace CollarTime := (convex_Ioo _ _).locallyPathConnectedSpace
  let a : C(Disk × CollarTime, Real.Angle) :=
    ⟨fun q => (c.chart q).1,continuous_fst.comp c.openEmbedding.continuous⟩
  let q₀ := (boundaryPoint,middle)
  obtain ⟨r,hr⟩ := Quot.exists_rep (a q₀)
  obtain ⟨f,⟨_,hf⟩,_⟩ := whiteheadAngleCover.existsUnique_continuousMap_lifts a q₀ r hr
  let j : C(DiskEdge × CollarTime, Disk × CollarTime) :=
    ⟨fun q => (q.1.val,q.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  let F : C(DiskEdge × CollarTime,Cylinder) :=
    ⟨fun q => (f (j q),(outerProduct (edgeCollar c q)).2),
      (f.continuous.comp j.continuous).prodMk
        (continuous_snd.comp (outerProduct.continuous.comp (edgeCollar_isOpenEmbedding c).continuous))⟩
  refine ⟨⟨F,fun q => ?_⟩⟩
  apply outerProduct.injective
  change outerProduct (outerProduct.symm (((f (j q) : ℝ) : Real.Angle),
    (outerProduct (edgeCollar c q)).2)) = _
  rw [outerProduct.apply_symm_apply]
  exact Prod.ext (congrFun hf (j q)) rfl

variable {c} (a : EdgeCollarLift c)

theorem liftedEdgeCollar_isOpenEmbedding : IsOpenEmbedding a.lift := by
  apply cylinderProjection_localHomeomorph.isOpenEmbedding_of_comp _ a.lift.continuous
  have h : cylinderProjection ∘ a.lift = edgeCollar c := funext a.projects
  rw [h]
  exact edgeCollar_isOpenEmbedding c

def cylinderShift (n : ℤ) (q : Cylinder) : Cylinder := (q.1 + (n : ℝ) * (2 * π),q.2)

theorem cylinderProjection_shift (n : ℤ) (q : Cylinder) :
    cylinderProjection (cylinderShift n q) = cylinderProjection q := by
  apply congrArg outerProduct.symm
  refine Prod.ext ?_ rfl
  change ((q.1 + (n : ℝ) * (2 * π) : ℝ) : AddCircle (2 * π)) = (q.1 : AddCircle (2 * π))
  rw [AddCircle.coe_add, show (((n : ℝ) * (2 * π) : ℝ) : AddCircle (2 * π)) = 0 from
    (AddCircle.coe_eq_zero_iff (2 * π)).mpr ⟨n, by simp [zsmul_eq_mul]⟩,add_zero]

theorem cylinderProjection_eq_iff (x y : Cylinder) :
    cylinderProjection x = cylinderProjection y ↔ ∃ n : ℤ, x = cylinderShift n y := by
  constructor
  · intro he
    have hh := outerProduct.symm.injective he
    have h₁ : (x.1 : AddCircle (2 * π)) = (y.1 : AddCircle (2 * π)) := congrArg Prod.fst hh
    have h₂ : x.2 = y.2 := congrArg (Prod.snd : Real.Angle × DiskEdge → DiskEdge) hh
    have hz : ((x.1 - y.1 : ℝ) : AddCircle (2 * π)) = 0 := by
      rw [AddCircle.coe_sub,h₁,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (2 * π)).mp hz
    refine ⟨n,Prod.ext ?_ h₂⟩
    change x.1 = y.1 + (n : ℝ) * (2 * π)
    rw [zsmul_eq_mul] at hn
    linarith
  · rintro ⟨n,rfl⟩
    exact cylinderProjection_shift n y

def liftedCentre (z : DiskEdge) : Cylinder := a.lift (z,middle)

theorem cylinderProjection_centre (z : DiskEdge) :
    cylinderProjection (liftedCentre a z) = boundaryMap c z :=
  (a.projects _).trans (edgeCollar_center c z)

theorem boundaryMap_range :
    range (boundaryMap c) = (outerCut d)ᶜ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact fun h => h (mem_range_self z.val)
  · intro h
    obtain ⟨z,hz⟩ := not_not.mp h
    refine ⟨⟨z,?_⟩,Subtype.ext hz⟩
    exact (c.boundary z middle).1 (((c.center z).trans hz).symm ▸ x.property)

/-- The preimage of the actual boundary trace consists of the integer translates
of this one lifted centre circle. -/
theorem cylinder_trace (x : Cylinder) :
    cylinderProjection x ∉ outerCut d ↔
      ∃ n : ℤ, x ∈ range (cylinderShift n ∘ liftedCentre a) := by
  rw [← mem_compl_iff, ← boundaryMap_range (c := c)]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨n,hn⟩ := (cylinderProjection_eq_iff x (liftedCentre a z)).mp
      (hz.symm.trans (cylinderProjection_centre a z).symm)
    exact ⟨n,z,hn.symm⟩
  · rintro ⟨n,z,rfl⟩
    exact ⟨z,(cylinderProjection_centre a z).symm.trans
      (cylinderProjection_shift n (liftedCentre a z)).symm⟩

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
