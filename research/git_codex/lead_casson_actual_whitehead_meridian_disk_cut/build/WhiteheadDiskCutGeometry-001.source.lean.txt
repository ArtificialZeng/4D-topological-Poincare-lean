import WhiteheadDiskCutTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Metric Topology
open ActualSignedRamifiedDesignBridge (Parameters)

def sideTime (b : Bool) : Set ℝ := if b then Ioo 0 1 else Ioo (-1) 0

def timeInCollar (b : Bool) (t : sideTime b) : CollarTime :=
  ⟨t, by
    cases b
    · exact ⟨t.property.1, t.property.2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (-1 : ℝ) < 0).trans t.property.1, t.property.2⟩⟩

theorem timeInCollar_ne_middle (b : Bool) (t : sideTime b) :
    timeInCollar b t ≠ middle := by
  intro h
  have h0 : (t : ℝ) = 0 := congrArg Subtype.val h
  cases b
  · exact t.property.2.ne h0
  · exact t.property.1.ne h0.symm

def markedTime (b : Bool) : sideTime b := by
  cases b
  · exact ⟨-1/2, by norm_num [sideTime]⟩
  · exact ⟨1/2, by norm_num [sideTime]⟩

def boundaryPoint : Disk := ⟨2, mem_closedBall_zero_iff.mpr (by norm_num)⟩

theorem boundaryPoint_onBoundary : diskBoundary boundaryPoint := by
  norm_num [diskBoundary, boundaryPoint]

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

def collar : Set Parameters := range c.chart

def overlap : Set Parameters := complement d ∩ collar c

def sideMap (b : Bool) (q : Disk × sideTime b) : Parameters :=
  c.chart (q.1, timeInCollar b q.2)

def mark (b : Bool) : Parameters := sideMap c b (boundaryPoint, markedTime b)

theorem complement_isOpen : IsOpen (complement d) :=
  (isCompact_range d.continuous).isClosed.isOpen_compl

theorem collar_isOpen : IsOpen (collar c) := c.openEmbedding.isOpen_range

theorem cover : complement d ∪ collar c = univ := by
  ext x
  simp only [mem_union, complement, mem_compl_iff, mem_univ, iff_true]
  by_cases h : x ∈ range d
  · obtain ⟨z,rfl⟩ := h
    exact Or.inr ⟨(z,middle), c.center z⟩
  · exact Or.inl h

theorem chart_mem_complement (z : Disk) (t : CollarTime) :
    c.chart (z,t) ∈ complement d ↔ t ≠ middle := by
  constructor
  · intro h hzero
    subst t
    exact h ⟨z,c.center z |>.symm⟩
  · intro ht ⟨w,hw⟩
    exact ht (congrArg Prod.snd (c.openEmbedding.injective (hw.symm.trans (c.center w).symm)))

theorem sideMap_mem_overlap (b : Bool) (q : Disk × sideTime b) :
    sideMap c b q ∈ overlap c :=
  ⟨(chart_mem_complement c _ _).2 (timeInCollar_ne_middle b q.2), mem_range_self _⟩

def sideInOverlap (b : Bool) : C(Disk × sideTime b, overlap c) :=
  ⟨fun q => ⟨sideMap c b q, sideMap_mem_overlap c b q⟩,
    (c.openEmbedding.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _⟩

theorem overlap_covered (x : overlap c) :
    ∃ b q, sideInOverlap c b q = x := by
  obtain ⟨⟨z,t⟩,h⟩ := x.property.2
  have ht := (chart_mem_complement c z t).1 (h ▸ x.property.1)
  have h0 : (t : ℝ) ≠ 0 := fun h => ht (Subtype.ext h)
  rcases lt_or_gt_of_ne h0 with hn | hp
  · exact ⟨false,(z,⟨t,t.property.1,hn⟩),Subtype.ext h⟩
  · exact ⟨true,(z,⟨t,hp,t.property.2⟩),Subtype.ext h⟩

theorem mark_mem_overlap (b : Bool) : mark c b ∈ overlap c :=
  sideMap_mem_overlap c b _

theorem mark_mem_outer (b : Bool) : mark c b ∈ outerBoundary \ range d :=
  ⟨(c.boundary _ _).2 boundaryPoint_onBoundary, (mark_mem_overlap c b).1⟩

theorem mark_injective : Function.Injective (mark c) := by
  intro b b' h
  have he := congrArg (fun q : Disk × CollarTime => (q.2 : ℝ)) (c.openEmbedding.injective h)
  cases b <;> cases b'
  · rfl
  · norm_num [timeInCollar,markedTime] at he
  · norm_num [timeInCollar,markedTime] at he
  · rfl

theorem disk_contractible : ContractibleSpace Disk :=
  (convex_closedBall (0 : ℂ) 2).contractibleSpace ⟨0, mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 2)⟩

theorem time_contractible : ContractibleSpace CollarTime :=
  (convex_Ioo _ _).contractibleSpace ⟨_, middle.property⟩

theorem sideTime_contractible (b : Bool) : ContractibleSpace (sideTime b) := by
  cases b
  · exact (convex_Ioo _ _).contractibleSpace ⟨_, (markedTime false).property⟩
  · exact (convex_Ioo _ _).contractibleSpace ⟨_, (markedTime true).property⟩

theorem side_contractible (b : Bool) : ContractibleSpace (Disk × sideTime b) := by
  let := disk_contractible
  let := sideTime_contractible b
  infer_instance

def collarHomeomorph : Disk × CollarTime ≃ₜ collar c :=
  c.openEmbedding.isEmbedding.toHomeomorph

theorem collar_simplyConnected : SimplyConnectedSpace (collar c) := by
  let := disk_contractible
  let := time_contractible
  exact (collarHomeomorph c).symm.toHomotopyEquiv.simplyConnectedSpace

theorem ambient_pathConnected : PathConnectedSpace Parameters := by
  let := disk_contractible
  infer_instance

theorem ambient_locallyPathConnected : LocallyPathConnectedSpace Parameters := by
  let : LocallyPathConnectedSpace Disk := (convex_closedBall _ _).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Real.Angle :=
    (whiteheadAngleCover.isQuotientMap (fun a => Quot.exists_rep a)).locallyPathConnectedSpace
  infer_instance

theorem complement_locallyPathConnected : LocallyPathConnectedSpace (complement d) := by
  let := ambient_locallyPathConnected
  exact (complement_isOpen (d := d)).locallyPathConnectedSpace

def markU (b : Bool) : complement d := ⟨mark c b,(mark_mem_overlap c b).1⟩

def markV (b : Bool) : collar c := ⟨mark c b,(mark_mem_overlap c b).2⟩

def markW (b : Bool) : overlap c := ⟨mark c b,mark_mem_overlap c b⟩

theorem side_joined (x : overlap c) : ∃ b, Joined (markW c b) x := by
  obtain ⟨b,q,rfl⟩ := overlap_covered c x
  let := side_contractible b
  exact ⟨b, (PathConnectedSpace.joined (boundaryPoint, markedTime b) q).map
    (sideInOverlap c b).continuous⟩

theorem marks_joined_in_complement
    (h : IsPathConnected (outerBoundary \ range d)) :
    Joined (markU c false) (markU c true) := by
  let : PathConnectedSpace ↑(outerBoundary \ range d) := isPathConnected_iff_pathConnectedSpace.mp h
  let incl : C(↑(outerBoundary \ range d), complement d) :=
    ⟨fun x => ⟨x,x.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  exact (PathConnectedSpace.joined (⟨_,mark_mem_outer c false⟩ : ↑(outerBoundary \ range d))
    ⟨_,mark_mem_outer c true⟩).map incl.continuous

/-- If the two collar sides join in the actual cut, every point of the actual cut
lies in that path component. -/
theorem complement_pathConnected (h : Joined (markU c false) (markU c true)) :
    PathConnectedSpace (complement d) := by
  let := ambient_pathConnected
  let := ambient_locallyPathConnected
  let U := complement d
  let V := collar c
  let a := mark c false
  let C := pathComponentIn U a
  have hU : IsOpen U := complement_isOpen
  have hV : IsOpen V := collar_isOpen c
  have hC : IsOpen C := hU.pathComponentIn _
  have hCW : U ∩ V ⊆ C := by
    intro x hx
    obtain ⟨b,hb⟩ := side_joined c ⟨x,hx⟩
    let incl : C(overlap c, U) :=
      ⟨fun y => ⟨y,y.property.1⟩, continuous_subtype_val.subtype_mk _⟩
    have hj : Joined (markU c false) (⟨x,hx.1⟩ : U) := by
      cases b
      · exact hb.map incl.continuous
      · exact h.trans (hb.map incl.continuous)
    exact (joinedIn_iff_joined (mark_mem_overlap c false).1 hx.1).2 hj
  have hEq : (C ∪ V)ᶜ = ⋃ (x : {x : U // x.val ∉ C}), pathComponentIn U x.val.val := by
    ext y
    constructor
    · intro hy
      have hyV : y ∉ V := fun hv => hy (Or.inr hv)
      have hyU : y ∈ U := by
        have hcover : y ∈ U ∪ V := by rw [cover c]; trivial
        exact hcover.resolve_right hyV
      have hyC : y ∉ C := fun hc => hy (Or.inl hc)
      exact mem_iUnion.mpr ⟨⟨⟨y,hyU⟩,hyC⟩, JoinedIn.refl hyU⟩
    · intro hy
      obtain ⟨x,hxy⟩ := mem_iUnion.mp hy
      rintro (hyC | hyV)
      · exact x.property (hyC.trans hxy.symm)
      · exact x.property ((hCW ⟨hxy.target_mem,hyV⟩).trans hxy.symm)
  have hclopen : IsClopen (C ∪ V) :=
    ⟨isOpen_compl_iff.mp (hEq ▸ isOpen_iUnion (fun x => hU.pathComponentIn x.val.val)),
      hC.union hV⟩
  have hall := hclopen.eq_univ ⟨a,Or.inr (mark_mem_overlap c false).2⟩
  have hUC (x : U) : x.val ∈ C := by
    have hx : x.val ∈ C ∪ V := by rw [hall]; trivial
    exact hx.elim id (fun hv => hCW ⟨x.property,hv⟩)
  have hjoin (x : U) : Joined (markU c false) x :=
    (hUC x : JoinedIn U a x.val).joined_subtype
  exact ⟨⟨markU c false⟩, fun x y => (hjoin x).symm.trans (hjoin y)⟩

theorem intersects_of_simplyConnected (b : Bool) (h : SimplyConnectedSpace (complement d)) :
    Intersects b d := by
  let := h
  let := complement_locallyPathConnected (d := d)
  by_contra hn
  apply signedCore_not_in_simplyConnected_region b
    (⟨Subtype.val,continuous_subtype_val⟩ : C(complement d, Parameters)) IsEmbedding.subtypeVal
  intro u
  exact ⟨⟨_,fun ⟨z,hz⟩ => hn ⟨u,z,hz.symm⟩⟩,rfl⟩

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
