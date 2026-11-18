import WhiteheadPLCutFootprint

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadPLCut
open Set Metric Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open WhiteheadDiskCut (Disk CollarTime BoundaryBicollar middle outerBoundary)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀)

local instance (priority := 2000) {N : ℕ} : DecidableEq (EuclideanSpace ℝ (Fin N)) :=
  Classical.decEq _

abbrev ClosedTime := Icc (-1 : ℝ) 1

def closedMiddle : ClosedTime := ⟨0,by norm_num⟩

/-- A finite relative PL prism over the exact footprint. Only its central
slice is required to lie in the relative interior of its carrier. -/
structure RelativeClosedPLPrism {b : Bool} (T : WhiteheadExteriorTriangulation b)
    (d : C(closedDisk,prototypeExterior b)) where
  carrier : Set (TriangulationAmbient T)
  map : TriangulationAmbient T × ℝ → TriangulationAmbient T
  pl : IsPLHomeomorphOn map (footprint T d ×ˢ ClosedTime) carrier
  stays : carrier ⊆ T.K.space
  center : ∀ x ∈ footprint T d, map (x,0) = x
  boundaryProduct : ∀ x ∈ footprint T d, ∀ t ∈ ClosedTime,
    map (x,t) ∈ T.Bd.space ↔ x ∈ T.Bd.space
  centerInterior : ∀ x : footprint T d, footprintInclusion T d x ∈
    interior ((Subtype.val : T.K.space → TriangulationAmbient T) ⁻¹' carrier)

def CompressionPrismSupplier (b : Bool) (T : WhiteheadExteriorTriangulation b) : Prop :=
  ∀ d : C(closedDisk,prototypeExterior b), IsActualOuterCompression b T d →
    Nonempty (RelativeClosedPLPrism T d)

section ClosedChart

variable {b : Bool} {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk,prototypeExterior b)}
variable (P : RelativeClosedPLPrism T d)

def closedChart (q : Disk × ClosedTime) : T.K.space :=
  ⟨P.map ((footprintRead T d q.1).val,q.2.val),
    P.stays (P.pl.bijOn.mapsTo ⟨(footprintRead T d q.1).property,q.2.property⟩)⟩

theorem closedChart_embedding (h : IsActualOuterCompression b T d) : IsEmbedding (closedChart P) := by
  let read : Disk × ClosedTime → TriangulationAmbient T × ℝ :=
    fun q => ((footprintRead T d q.1).val,q.2.val)
  have hc : Continuous read :=
    (continuous_subtype_val.comp ((footprintRead_continuous T d).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hw : MapsTo read univ (footprint T d ×ˢ ClosedTime) :=
    fun q _ => ⟨(footprintRead T d q.1).property,q.2.property⟩
  have hcont : Continuous (closedChart P) :=
    (P.pl.isPiecewiseAffineOn.continuousOn.comp_continuous hc (fun q => hw (mem_univ q))).subtype_mk _
  apply (hcont.isClosedEmbedding ?_).isEmbedding
  intro x y he
  have hh := P.pl.bijOn.injOn (hw (mem_univ x)) (hw (mem_univ y)) (congrArg Subtype.val he)
  exact Prod.ext (footprintRead_injective T d h (Subtype.ext (congrArg Prod.fst hh)))
    (Subtype.ext (congrArg Prod.snd hh))

theorem closedChart_range :
    range (closedChart P) =
      (Subtype.val : T.K.space → TriangulationAmbient T) ⁻¹' P.carrier := by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact P.pl.bijOn.mapsTo ⟨(footprintRead T d q.1).property,q.2.property⟩
  · intro hx
    obtain ⟨⟨u,t⟩,hut,he⟩ := P.pl.bijOn.surjOn (show x.val ∈ P.carrier from hx)
    obtain ⟨z,hz⟩ := footprintRead_surjective T d ⟨u,hut.1⟩
    refine ⟨(z,⟨t,hut.2⟩),Subtype.ext ?_⟩
    change P.map ((footprintRead T d z).val,t) = x.val
    rw [congrArg Subtype.val hz]
    exact he

theorem closedChart_center (z : Disk) :
    closedChart P (z,closedMiddle) = footprintInclusion T d (footprintRead T d z) :=
  Subtype.ext (P.center _ (footprintRead T d z).property)

theorem closedChart_boundary (h : IsActualOuterCompression b T d) (q : Disk × ClosedTime) :
    (closedChart P q).val ∈ T.Bd.space ↔ WhiteheadDiskCut.diskBoundary q.1 :=
  (P.boundaryProduct _ (footprintRead T d q.1).property _ q.2.property).trans
    (footprintRead_boundary_iff T d h q.1)

end ClosedChart

private def scaledTime (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (t : CollarTime) : ClosedTime :=
  ⟨δ * t.val, by
    have hlt := mul_lt_mul_of_pos_left t.property.1 hδ
    have hgt := mul_lt_mul_of_pos_left t.property.2 hδ
    constructor <;> linarith⟩

private theorem scaledTime_zero (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    scaledTime δ hδ hδ₁ middle = closedMiddle :=
  Subtype.ext (mul_zero δ)

private theorem scaledTime_openEmbedding (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsOpenEmbedding (scaledTime δ hδ hδ₁) := by
  let f := scaledTime δ hδ hδ₁
  let g : ClosedTime → ℝ := Subtype.val
  have hc : Continuous f := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have he : IsEmbedding f := by
    apply IsEmbedding.of_comp (f := f) (g := g) hc continuous_subtype_val
    exact (Homeomorph.smulOfNeZero δ hδ.ne').isEmbedding.comp IsEmbedding.subtypeVal
  have hr : range f = g ⁻¹' Ioo (-δ) δ := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      change -δ < δ * x.val ∧ δ * x.val < δ
      constructor
      · simpa only [mul_neg, mul_one] using mul_lt_mul_of_pos_left x.property.1 hδ
      · simpa only [mul_one] using mul_lt_mul_of_pos_left x.property.2 hδ
    · intro ht
      change -δ < t.val ∧ t.val < δ at ht
      refine ⟨⟨t.val / δ,?_⟩,Subtype.ext ?_⟩
      · constructor
        · exact (lt_div_iff₀ hδ).mpr (by simpa only [neg_mul,one_mul] using ht.1)
        · exact (div_lt_iff₀ hδ).mpr (by simpa only [one_mul] using ht.2)
      · change δ * (t.val / δ) = t.val
        field_simp [hδ.ne']
  exact ⟨he, hr.symm ▸ isOpen_Ioo.preimage continuous_subtype_val⟩

private theorem exists_uniform_scaledTime {G : Set (Disk × ClosedTime)} (hG : IsOpen G)
    (hmid : ∀ z : Disk, (z,closedMiddle) ∈ G) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1),
      ∀ z t, (z,scaledTime δ hδ hδ₁ t) ∈ G := by
  have hs : (univ : Set Disk) ×ˢ {(closedMiddle : ClosedTime)} ⊆ G := by
    rintro ⟨z,t⟩ ⟨-,ht⟩
    have he : t = closedMiddle := ht
    subst t
    exact hmid z
  obtain ⟨U,V,_,hV,hUsub,hVsub,hUV⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton hG hs
  obtain ⟨r,hr,hVr⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hVsub (mem_singleton _)))
  let δ := min r 1 / 2
  have hd : 0 < δ := half_pos (lt_min hr zero_lt_one)
  have hd₁ : δ ≤ 1 := (half_le_self (lt_min hr zero_lt_one).le).trans (min_le_right _ _)
  have hdr : δ ≤ r := (half_le_self (lt_min hr zero_lt_one).le).trans (min_le_left _ _)
  refine ⟨δ,hd,hd₁,fun z t => hUV ⟨hUsub (mem_univ z),hVr ?_⟩⟩
  change dist (δ * t.val) (0 : ℝ) < r
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hd]
  have ht : |t.val| < 1 := abs_lt.mpr t.property
  exact (by simpa only [mul_one] using mul_lt_mul_of_pos_left ht hd : δ * |t.val| < δ).trans_le hdr

private theorem exterior_to_parent_openEmbedding {X : Type} [TopologicalSpace X] {b : Bool}
    {f : X → prototypeExterior b} (hf : IsOpenEmbedding f)
    (havoid : ∀ x, (f x).val ∉ range (signedTubeParam₀ b)) :
    IsOpenEmbedding (Subtype.val ∘ f : X → Parameters) := by
  let U : Set Parameters := (range (signedTubeParam₀ b))ᶜ
  have hU : IsOpen U := (isCompact_range (continuous_signedTubeParam₀ b)).isClosed.isOpen_compl
  obtain ⟨W,hW,hWV⟩ := isOpen_induced_iff.mp hf.isOpen_range
  have he : range (Subtype.val ∘ f : X → Parameters) = W ∩ U := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨show f x ∈ Subtype.val ⁻¹' W from hWV.symm ▸ mem_range_self x,havoid x⟩
    · rintro ⟨hWy,hUy⟩
      let yy : prototypeExterior b := ⟨y,fun hy => hUy (interior_subset hy)⟩
      have hw : yy ∈ range f := hWV ▸ (show yy ∈ Subtype.val ⁻¹' W from hWy)
      obtain ⟨x,he⟩ := hw
      exact ⟨x,congrArg Subtype.val he⟩
  exact ⟨IsEmbedding.subtypeVal.comp hf.isEmbedding,he.symm ▸ hW.inter hU⟩

/-- Shrink the supplied closed relative prism uniformly, keeping the exact
centre and moving into the open complement of the entire closed child. -/
theorem actualBoundaryBicollar_of_relativeClosedPLPrism {b : Bool}
    {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk,prototypeExterior b)}
    (h : IsActualOuterCompression b T d) (P : RelativeClosedPLPrism T d) :
    Nonempty (BoundaryBicollar (parentDisk d)) := by
  let C := closedChart P
  have he : IsEmbedding C := closedChart_embedding P h
  let parent : T.K.space → Parameters := fun x => (T.homeo x).val
  have hp : Continuous parent := continuous_subtype_val.comp T.homeo.continuous
  let U := (range (signedTubeParam₀ b))ᶜ
  have hU : IsOpen U := (isCompact_range (continuous_signedTubeParam₀ b)).isClosed.isOpen_compl
  let Good := interior (range C) ∩ parent ⁻¹' U
  let G := C ⁻¹' Good
  have hG : IsOpen G := (isOpen_interior.inter (hU.preimage hp)).preimage he.continuous
  have hGmid (z : Disk) : (z,closedMiddle) ∈ G := by
    change C (z,closedMiddle) ∈ Good
    rw [show C (z,closedMiddle) = footprintInclusion T d (footprintRead T d z) from closedChart_center P z]
    refine ⟨?_,?_⟩
    · rw [show range C = _ from closedChart_range P]
      exact P.centerInterior _
    · change (T.homeo (footprintInclusion T d (footprintRead T d z))).val ∈ U
      rw [footprintRead_read]
      exact parentDisk_avoids_child h z
  obtain ⟨δ,hδ,hδ₁,hmem⟩ := exists_uniform_scaledTime hG hGmid
  let k : Disk × CollarTime → Disk × ClosedTime := Prod.map id (scaledTime δ hδ hδ₁)
  have hk : IsOpenEmbedding k := IsOpenEmbedding.id.prodMap (scaledTime_openEmbedding δ hδ hδ₁)
  have hgood (x : Disk × CollarTime) : C (k x) ∈ Good := hmem x.1 x.2
  have hKC : IsOpenEmbedding (C ∘ k) := by
    refine ⟨he.comp hk.isEmbedding,?_⟩
    obtain ⟨O,hO,hOr⟩ := he.isInducing.image_eq_isOpen_inter_range hk.isOpen_range
    have hsub : O ∩ range C ⊆ interior (range C) := by
      rw [← hOr]
      rintro x ⟨_,⟨q,rfl⟩,rfl⟩
      exact (hgood q).1
    have hEq : O ∩ range C = O ∩ interior (range C) :=
      Subset.antisymm (fun _ hx => ⟨hx.1,hsub hx⟩) (inter_subset_inter_right _ interior_subset)
    rw [range_comp,hOr,hEq]
    exact hO.inter isOpen_interior
  have hXt : IsOpenEmbedding (T.homeo ∘ C ∘ k) := T.homeo.isOpenEmbedding.comp hKC
  have hav (x : Disk × CollarTime) : (T.homeo (C (k x))).val ∉ range (signedTubeParam₀ b) := (hgood x).2
  refine ⟨⟨Subtype.val ∘ T.homeo ∘ C ∘ k,exterior_to_parent_openEmbedding hXt hav,?_,?_⟩⟩
  · intro z
    change (T.homeo (C (z,scaledTime δ hδ hδ₁ middle))).val = parentDisk d z
    rw [scaledTime_zero, show C (z,closedMiddle) = footprintInclusion T d (footprintRead T d z)
      from closedChart_center P z, footprintRead_read]
    rfl
  · intro z t
    let q := (z,scaledTime δ hδ hδ₁ t)
    have hnot : T.homeo (C q) ∉ prototypeInnerFace b := hav (z,t)
    have hbd : T.homeo (C q) ∈ prototypeBoundaryFaces b ↔
        WhiteheadDiskCut.diskBoundary z :=
      (T.boundary (C q)).symm.trans (closedChart_boundary P h q)
    change T.homeo (C q) ∈ prototypeOuterFace b ↔ _
    change (T.homeo (C q) ∈ prototypeOuterFace b ∨
      T.homeo (C q) ∈ prototypeInnerFace b) ↔ _ at hbd
    exact (or_iff_left hnot).symm.trans hbd

theorem compressionBicollarSupplier_of_prisms {b : Bool}
    (T : WhiteheadExteriorTriangulation b) (hp : CompressionPrismSupplier b T) :
    CompressionBicollarSupplier b T := by
  intro d h
  obtain ⟨P⟩ := hp d h
  exact actualBoundaryBicollar_of_relativeClosedPLPrism h P

end Poincare4D.ActualDesignDatum.WhiteheadPLCut
