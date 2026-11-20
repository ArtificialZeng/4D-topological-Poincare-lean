import H7SOrient
import OneChunkSanity

/-! Transport of an intrinsic side-free certified product along a cylinder embedding.
Used to construct the three actual bands of the finite sanity chain. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S.Model

open Section10Skeleton Section10H6
open Section10H6.Sanity (emptyHomeo emptyMap)

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {U : Opens P} {V : Opens Q}
  {f : W V → W U} (hf : IsEmbedding f)

include hf in
theorem mem_image_embed (s : Set (W V)) (x : W V) :
    f x ∈ f '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact hf.injective he ▸ hy
  · exact mem_image_of_mem f

theorem image_inv_val (s : Set (W V)) (x : f '' s) :
    f ((hf.homeomorphImage s).symm x).val = x.val :=
  congrArg Subtype.val ((hf.homeomorphImage s).apply_symm_apply x)

abbrev pushTriad (Z : RelTriad V) (hs : Z.side = ∅) : RelTriad U where
  carrier := f '' Z.carrier
  lower := f '' Z.lower
  upper := f '' Z.upper
  side := ∅
  edge := ∅
  boundary := f '' Z.boundary
  compact := Z.compact.image hf.continuous
  lower_compact := Z.lower_compact.image hf.continuous
  upper_compact := Z.upper_compact.image hf.continuous
  side_compact := isCompact_empty
  lower_in := image_mono Z.lower_in
  upper_in := image_mono Z.upper_in
  side_in := empty_subset _
  boundary_eq := by rw [Z.boundary_eq, hs]; simp only [image_union, union_empty]
  edge_eq := (empty_inter _).symm
  side_chart := emptyHomeo _ _
  side_lower x := x.property.elim
  side_upper x := x.property.elim

private theorem pull_source {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (h : A ≃ₜ B) (e : OpenPartialHomeomorph A C) (x : B) :
    x ∈ (h.symm.toOpenPartialHomeomorph.trans e).source ↔ h.symm x ∈ e.source := by
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨fun hx => hx.2, fun hx => ⟨mem_univ _, hx⟩⟩

def pushCollar {Z : RelTriad V} {hs : Z.side = ∅} {F : Set (W V)}
    (c : FaceCollar Z F) : FaceCollar (pushTriad hf Z hs) (f '' F) := by
  let ec := hf.homeomorphImage Z.carrier
  let ef := hf.homeomorphImage F
  let liftDomain := ef.symm.prodCongr (Homeomorph.refl unitInterval)
  let g : C((f '' F) × unitInterval, (pushTriad hf Z hs).carrier) :=
    ⟨fun q => ec (c.map (liftDomain q)),
      ec.continuous.comp (c.map.continuous.comp liftDomain.continuous)⟩
  refine ⟨g, ec.isEmbedding.comp (c.embedding.comp liftDomain.isEmbedding), ?_, ?_, ?_⟩
  · intro x
    change f (c.map (ef.symm x, 0)).val = x.val
    rw [c.zero, image_inv_val hf F x]
  · intro q
    change f (c.map (ef.symm q.1, q.2)).val ∈ f '' F ↔ q.2 = 0
    rw [mem_image_embed hf, c.face_iff]
  · have he : g '' {q | (q.2 : ℝ) < 1} =
        ec '' (c.map '' {q | (q.2 : ℝ) < 1}) := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨c.map (ef.symm q.1, q.2), ⟨(ef.symm q.1, q.2), hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨(ef q.1, q.2), hq, ?_⟩
        change ec (c.map (ef.symm (ef q.1), q.2)) = _
        rw [ef.symm_apply_apply]
    rw [he]
    exact ec.isOpenMap _ c.open_image

def emptyFaceCollar (Z : RelTriad U) (F : Set (W U)) (h : F = ∅) : FaceCollar Z F := by
  haveI : IsEmpty F := by rw [h]; infer_instance
  haveI : IsEmpty (F × unitInterval) := inferInstance
  refine ⟨emptyMap _ _, ?_, fun x => isEmptyElim x, fun q => isEmptyElim q, ?_⟩
  · exact IsEmbedding.of_subsingleton _
  · rw [Set.eq_empty_of_isEmpty {q : F × unitInterval | (q.2 : ℝ) < 1}, image_empty]
    exact isOpen_empty

def pushCertificate [T2Space P] {Z : RelTriad V} {hs : Z.side = ∅} (c : TopCertificate Z) :
    TopCertificate (pushTriad hf Z hs) where
  closed_embedding := (Z.compact.image hf.continuous).isClosed.isClosedEmbedding_subtypeVal
  ends_disjoint := by
    rw [Set.disjoint_left]
    intro w h hs'
    obtain ⟨x, hx, rfl⟩ := h
    exact Disjoint.notMem_of_mem_left c.ends_disjoint hx ((mem_image_embed hf _ _).mp hs')
  manifold := by
    intro x
    let ec := hf.homeomorphImage Z.carrier
    obtain ⟨e, hx, he⟩ := c.manifold (ec.symm x)
    refine ⟨ec.symm.toOpenPartialHomeomorph.trans e, (pull_source ec e x).mpr hx, ?_⟩
    intro y hy
    have hy' := (pull_source ec e y).mp hy
    change (e (ec.symm y)).2.val 0 = 0 ↔ y.val ∈ f '' Z.boundary
    rw [he _ hy', ← image_inv_val hf Z.carrier y, mem_image_embed hf]
  lower_manifold := by
    intro x _
    let eL := hf.homeomorphImage Z.lower
    obtain ⟨e, hx, _⟩ := c.lower_manifold (eL.symm x) (by simp [hs])
    exact ⟨eL.symm.toOpenPartialHomeomorph.trans e, (pull_source eL e x).mpr hx,
      fun _ _ h => h⟩
  upper_manifold := by
    intro x _
    let eU := hf.homeomorphImage Z.upper
    obtain ⟨e, hx, _⟩ := c.upper_manifold (eU.symm x) (by simp [hs])
    exact ⟨eU.symm.toOpenPartialHomeomorph.trans e, (pull_source eU e x).mpr hx,
      fun _ _ h => h⟩
  edge_manifold := fun x => x.property.elim
  lowerCollar := pushCollar hf c.lowerCollar
  upperCollar := pushCollar hf c.upperCollar
  sideCollar := emptyFaceCollar _ _ rfl
  lower_collar_side := by intro q; simp [pushTriad]
  upper_collar_side := by intro q; simp [pushTriad]
  side_collar_lower := fun q => q.1.property.elim
  side_collar_upper := fun q => q.1.property.elim

def pushProduct {Z : RelTriad V} {hs : Z.side = ∅} (p : TriadProduct Z) :
    TriadProduct (pushTriad hf Z hs) where
  e := (hf.homeomorphImage Z.carrier).symm.trans
    (p.e.trans ((hf.homeomorphImage Z.lower).prodCongr (Homeomorph.refl unitInterval)))
  lower := by
    intro x
    let y := (hf.homeomorphImage Z.lower).symm x
    let eC := hf.homeomorphImage Z.carrier
    have h : eC.symm ⟨x.val, (pushTriad hf Z hs).lower_in x.property⟩ =
        ⟨y.val, Z.lower_in y.property⟩ := by
      apply eC.injective
      rw [eC.apply_symm_apply]
      exact Subtype.ext (image_inv_val hf Z.lower x).symm
    change (((hf.homeomorphImage Z.lower) (p.e (eC.symm _)).1), (p.e (eC.symm _)).2) = _
    rw [h, p.lower y]
    exact Prod.ext ((hf.homeomorphImage Z.lower).apply_symm_apply x) rfl
  upper := by
    intro x
    let y := (hf.homeomorphImage Z.carrier).symm x
    change x.val ∈ f '' Z.upper ↔ (p.e y).2 = 1
    rw [← image_inv_val hf Z.carrier x, mem_image_embed hf, p.upper]
  side := fun x => x.property.elim

end Poincare4D.H7S.Model
