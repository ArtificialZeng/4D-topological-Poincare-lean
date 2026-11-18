import WhiteheadBoundaryTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology Metric Real
open ActualSignedRamifiedDesignBridge (Parameters)

def edgeCircle : DiskEdge ≃ₜ Circle := by
  let f : DiskEdge → Circle := fun z => ⟨(z.val.val : ℂ) / 2,
    mem_sphere_zero_iff_norm.mpr (by
      have hz : ‖(z.val.val : ℂ)‖ = 2 := z.property
      rw [norm_div,hz,show ‖(2 : ℂ)‖ = 2 by norm_num]
      norm_num)⟩
  let g : Circle → DiskEdge := fun z =>
    have hz : ‖(2 : ℂ) * z.val‖ = 2 := by
      rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mem_sphere_zero_iff_norm.mp z.property, mul_one]
    ⟨⟨(2 : ℂ) * z.val, mem_closedBall_zero_iff.mpr hz.le⟩, hz⟩
  exact
    { toFun := f
      invFun := g
      left_inv := fun z => Subtype.ext (Subtype.ext (by change (2 : ℂ) * (z.val.val / 2) = _; ring))
      right_inv := fun z => Subtype.ext (by change (2 : ℂ) * z.val / 2 = _; ring)
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).div_const _).subtype_mk _
      continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _ |>.subtype_mk _ }

/-- The radius-two torus keeps its angular and transverse coordinates. -/
def outerProduct : outerBoundary ≃ₜ Real.Angle × DiskEdge where
  toFun x := (x.val.1,⟨x.val.2,x.property⟩)
  invFun x := ⟨(x.1,x.2.val),x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem outer_pathConnected : PathConnectedSpace outerBoundary := by
  let : PathConnectedSpace DiskEdge := edgeCircle.symm.pathConnectedSpace
  exact outerProduct.symm.pathConnectedSpace

theorem outer_locallyPathConnected : LocallyPathConnectedSpace outerBoundary := by
  let : LocallyPathConnectedSpace (AddCircle (2 * π)) :=
    (whiteheadAngleCover.isQuotientMap fun a => Quot.exists_rep a).locallyPathConnectedSpace
  let : Fact (0 < 2 * π) := ⟨by positivity⟩
  let : LocallyPathConnectedSpace DiskEdge :=
    (AddCircle.homeomorphCircle'.trans edgeCircle.symm :
        Real.Angle ≃ₜ DiskEdge).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Real.Angle := by
    change LocallyPathConnectedSpace (AddCircle (2 * π))
    infer_instance
  exact outerProduct.symm.locallyPathConnectedSpace

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

def edgeCollar (q : DiskEdge × CollarTime) : outerBoundary :=
  ⟨c.chart (q.1.val,q.2), (c.boundary q.1.val q.2).2 q.1.property⟩

theorem edgeCollar_isOpenEmbedding : IsOpenEmbedding (edgeCollar c) := by
  let j : DiskEdge × CollarTime → Disk × CollarTime := fun q => (q.1.val,q.2)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hi := c.openEmbedding.isEmbedding.comp hj
  have hcont : Continuous (edgeCollar c) := hi.continuous.subtype_mk _
  have he : IsEmbedding (edgeCollar c) :=
    IsEmbedding.of_comp (f := edgeCollar c) (g := Subtype.val) hcont continuous_subtype_val hi
  refine ⟨he, ?_⟩
  have h : range (edgeCollar c) = Subtype.val ⁻¹' (collar c) := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact mem_range_self (q.1.val,q.2)
    · rintro ⟨⟨z,t⟩,ht⟩
      exact ⟨(⟨z,(c.boundary z t).1 (ht.symm ▸ x.property)⟩,t),Subtype.ext ht⟩
  rw [h]
  exact (collar_isOpen c).preimage continuous_subtype_val

theorem edgeCollar_center (z : DiskEdge) :
    edgeCollar c (z,middle) = boundaryMap c z :=
  Subtype.ext (c.center z.val)

def edgeBand : Set outerBoundary := range (edgeCollar c)

theorem edgeBand_isOpen : IsOpen (edgeBand c) := (edgeCollar_isOpenEmbedding c).isOpen_range

theorem outerCut_isOpen : IsOpen (outerCut d) :=
  (complement_isOpen (d := d)).preimage continuous_subtype_val

theorem outerCut_cover : outerCut d ∪ edgeBand c = univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  by_cases hx : x.val ∈ range d
  · obtain ⟨z,hz⟩ := hx
    have hz' : diskBoundary z := (c.boundary z middle).1 (((c.center z).trans hz).symm ▸ x.property)
    exact Or.inr ⟨(⟨z,hz'⟩,middle),Subtype.ext ((c.center z).trans hz)⟩
  · exact Or.inl hx

def edgeSide (b : Bool) (q : DiskEdge × sideTime b) : outerBoundary :=
  edgeCollar c (q.1, timeInCollar b q.2)

theorem edgeSide_mem_cut (b : Bool) (q : DiskEdge × sideTime b) :
    edgeSide c b q ∈ outerCut d :=
  (chart_mem_complement c _ _).2 (timeInCollar_ne_middle b q.2)

theorem edgeSide_pc (b : Bool) : IsPathConnected (range (edgeSide c b)) := by
  let : PathConnectedSpace DiskEdge := edgeCircle.symm.pathConnectedSpace
  let := sideTime_contractible b
  exact isPathConnected_range ((edgeCollar_isOpenEmbedding c).continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))

theorem outerMark_edgeSide (b : Bool) : outerMark c b ∈ range (edgeSide c b) :=
  ⟨(⟨boundaryPoint,boundaryPoint_onBoundary⟩,markedTime b), rfl⟩

theorem edgeSide_cover : outerCut d ∩ edgeBand c = ⋃ b, range (edgeSide c b) := by
  ext x
  constructor
  · rintro ⟨hx,⟨⟨z,t⟩,rfl⟩⟩
    have ht := (chart_mem_complement c z.val t).1 hx
    have h0 : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact mem_iUnion.mpr ⟨false,(z,⟨t,t.property.1,hn⟩),rfl⟩
    · exact mem_iUnion.mpr ⟨true,(z,⟨t,hp,t.property.2⟩),rfl⟩
  · intro h
    obtain ⟨b,q,rfl⟩ := mem_iUnion.mp h
    exact ⟨edgeSide_mem_cut c b q,mem_range_self _⟩

theorem edgeSide_joined (b : Bool) {x : outerBoundary} (hx : x ∈ range (edgeSide c b)) :
    JoinedIn (outerCut d) (outerMark c b) x := by
  exact ((edgeSide_pc c b).joinedIn _ (outerMark_edgeSide c b) _ hx).mono
    (fun _ ⟨q,hq⟩ => hq ▸ edgeSide_mem_cut c b q)

theorem edgeSide_disjoint :
    Disjoint (range (edgeSide c false)) (range (edgeSide c true)) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨p,rfl⟩ ⟨q,hq⟩
  have h := congrArg (fun z : DiskEdge × CollarTime => (z.2 : ℝ))
    ((edgeCollar_isOpenEmbedding c).injective hq)
  have hn : (p.2 : ℝ) < 0 := p.2.property.2
  have hp : 0 < (q.2 : ℝ) := q.2.property.1
  exact hn.not_ge (h ▸ hp.le)

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
