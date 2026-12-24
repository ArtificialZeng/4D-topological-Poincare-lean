import Submission.P4D.Port436
import Submission.P4D.LocalHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Genuine raw local restrictions for every index. All four coordinates of
an original h:U→X may mix. The proper-boundary condition is manufactured by
fixed attaching walls, global injectivity and connectedness, not assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdwardsKirbyUniformHandle
open Set Topology Function Metric
open scoped ContinuousMap Classical

abbrev OriginalEmbeddings {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) (V : Set X) :=
  {h : C(U,X) // Injective h ∧ ∀x : U,(x : X) ∈ V → h x = (x : X)}

def originalInclusion {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) (V : Set X) : OriginalEmbeddings U V :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,Subtype.val_injective,fun _ _ => rfl⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  (k : Index) (c : OpenPartialHomeomorph E4 X)
  (hc : closedBall (0 : E4) 5 ⊆ c.source)
  (U : TopologicalSpace.Opens X) (hcU : MapsTo c (closedBall (0 : E4) 5) U) (V : Set X)
local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

include hc in
omit [T2Space X] [LocallyCompactSpace X] in
private theorem source_in_chart (x : Source k) : x.val ∈ c.source :=
  hc (by simpa only [mem_closedBall,dist_zero_right] using (source_norm_le_four k x).trans (by norm_num : (4 : ℝ) ≤ 5))

def physicalHandle : C(Source k,X) :=
  ⟨fun x => c x.val,c.continuousOn.comp_continuous continuous_subtype_val (source_in_chart k c hc)⟩

def domainHandle : C(Source k,U) :=
  ⟨fun x => ⟨physicalHandle k c hc x,hcU (by
      simpa only [mem_closedBall,dist_zero_right] using (source_norm_le_four k x).trans (by norm_num : (4 : ℝ) ≤ 5))⟩,
    (physicalHandle k c hc).continuous.subtype_mk _⟩

omit [LocallyCompactSpace X] in
theorem isClosedEmbedding_physicalHandle : IsClosedEmbedding (physicalHandle k c hc) := by
  apply (physicalHandle k c hc).continuous.isClosedEmbedding
  intro x y he
  exact Subtype.ext (c.injOn (source_in_chart k c hc x) (source_in_chart k c hc y) he)

private def originalRestriction : C(OriginalEmbeddings U V × Source k,X) :=
  ⟨fun q => q.1.val (domainHandle k c hc U hcU q.2),
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((domainHandle k c hc U hcU).continuous.comp continuous_snd))⟩

def rangeNeighborhood : TopologicalSpace.Opens (OriginalEmbeddings U V) :=
  ⟨{p | MapsTo ((originalRestriction k c hc U hcU V).curry p) univ c.target},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ c.open_target).preimage
      (originalRestriction k c hc U hcU V).curry.continuous⟩

theorem originalInclusion_mem_rangeNeighborhood : originalInclusion U V ∈ rangeNeighborhood k c hc U hcU V := by
  intro x _
  exact c.map_source (source_in_chart k c hc x)

private def rawCoordinates : C(rangeNeighborhood k c hc U hcU V × Source k,E4) :=
  ⟨fun q => c.symm (q.1.val.val (domainHandle k c hc U hcU q.2)),
    c.symm.continuousOn.comp_continuous
      ((originalRestriction k c hc U hcU V).continuous.comp
        (continuous_subtype_val.prodMap continuous_id))
      (fun q => q.1.property (mem_univ q.2))⟩

private theorem raw_inclusion (x : Source k) : rawCoordinates k c hc U hcU V
    (⟨originalInclusion U V,originalInclusion_mem_rangeNeighborhood k c hc U hcU V⟩,x) = x.val :=
  c.left_inv (source_in_chart k c hc x)

private def rawError : C(rangeNeighborhood k c hc U hcU V × Source k,E4) :=
  rawCoordinates k c hc U hcU V - ⟨fun q => q.2.val,continuous_subtype_val.comp continuous_snd⟩

def smallNeighborhood : TopologicalSpace.Opens (rangeNeighborhood k c hc U hcU V) :=
  ⟨{p | MapsTo ((rawError k c hc U hcU V).curry p) univ (ball 0 (1/4))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_ball).preimage
      (rawError k c hc U hcU V).curry.continuous⟩

theorem originalInclusion_mem_smallNeighborhood :
    (⟨originalInclusion U V,originalInclusion_mem_rangeNeighborhood k c hc U hcU V⟩ : rangeNeighborhood k c hc U hcU V)
      ∈ smallNeighborhood k c hc U hcU V := by
  intro x _
  change rawCoordinates k c hc U hcU V (_,x) - x.val ∈ ball 0 (1/4)
  rw [raw_inclusion]
  simp

private theorem raw_error (p : smallNeighborhood k c hc U hcU V) (x : Source k) :
    ‖rawCoordinates k c hc U hcU V (p.val,x) - x.val‖ < 1/4 := by
  have he := p.property (mem_univ x)
  change rawCoordinates k c hc U hcU V (p.val,x) - x.val ∈ ball 0 (1/4) at he
  simpa only [mem_ball,dist_zero_right] using he

private theorem raw_free_bound (p : smallNeighborhood k c hc U hcU V) (x : Source k) :
    freeSize k (rawCoordinates k c hc U hcU V (p.val,x)) < 5 := by
  have he := (norm_freeProjection_le k (rawCoordinates k c hc U hcU V (p.val,x) - x.val)).trans_lt
    (raw_error k c hc U hcU V p x)
  rw [map_sub] at he
  have hx := ((mem_sourceSet_iff_sizes k x.val).mp x.property).2
  have hn := norm_le_norm_sub_add
    (freeProjection k (rawCoordinates k c hc U hcU V (p.val,x))) (freeProjection k x.val)
  change ‖freeProjection k x.val‖ ≤ 4 at hx
  change ‖freeProjection k (rawCoordinates k c hc U hcU V (p.val,x))‖ < 5
  linarith

private theorem chart_raw (p : rangeNeighborhood k c hc U hcU V) (x : Source k) :
    c (rawCoordinates k c hc U hcU V (p,x)) = p.val.val (domainHandle k c hc U hcU x) :=
  c.right_inv (p.property (mem_univ x))

variable (hattach : ∀v : Target k,attaching k v.val → freeSize k v.val ≤ 5 → c v.val ∈ V)

include hattach in
private theorem raw_fixed_sides (p : smallNeighborhood k c hc U hcU V) (x : Source k)
    (hx : attaching k x.val) : rawCoordinates k c hc U hcU V (p.val,x) = x.val := by
  have hv : physicalHandle k c hc x ∈ V := hattach (inclusion k x) hx
    ((((mem_sourceSet_iff_sizes k x.val).mp x.property).2).trans (by norm_num))
  change c.symm (p.val.val.val (domainHandle k c hc U hcU x)) = _
  rw [p.val.val.property.2 (domainHandle k c hc U hcU x) hv]
  exact c.left_inv (source_in_chart k c hc x)

include hattach in
private theorem raw_wall (p : smallNeighborhood k c hc U hcU V) (x : Source k)
    (hw : sideSize k (rawCoordinates k c hc U hcU V (p.val,x)) = 1) : attaching k x.val := by
  let v := rawCoordinates k c hc U hcU V (p.val,x)
  have hvtarget : v ∈ targetSet k := (mem_targetSet_iff_sideSize k v).mpr hw.le
  have hvball : v ∈ closedBall (0 : E4) 5 := by
    rw [mem_closedBall,dist_zero_right,norm_eq_max_sizes k v]
    exact max_le (hw.le.trans (by norm_num)) (raw_free_bound k c hc U hcU V p x).le
  have hvV : c v ∈ V := hattach ⟨v,hvtarget⟩
    ((attaching_iff_sideSize k v hvtarget).mpr hw) (raw_free_bound k c hc U hcU V p x).le
  let y : U := ⟨c v,hcU hvball⟩
  have hy : p.val.val.val y = c v := p.val.val.property.2 y hvV
  have he : physicalHandle k c hc x = c v := congrArg Subtype.val
    (p.val.val.property.1 ((chart_raw k c hc U hcU V p.val x).symm.trans hy.symm))
  have hcxe : x.val = v := c.injOn (source_in_chart k c hc x) (hc hvball) he
  have hxt : x.val ∈ targetSet k := (inclusion k x).property
  exact (attaching_iff_sideSize k x.val hxt).mpr (hcxe ▸ hw)

private def sideInteriorSet (k : Index) : Set E4 := {v | sideSize k v < 1 ∧ freeSize k v ≤ 4}
private def interiorToSource (k : Index) : C(sideInteriorSet k,Source k) :=
  ⟨fun v => ⟨v.val,(mem_sourceSet_iff_sizes k v.val).mpr ⟨v.property.1.le,v.property.2⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
private def centerInterior (k : Index) : sideInteriorSet k := ⟨0,by
  change sideSize k (0 : E4) < 1 ∧ freeSize k (0 : E4) ≤ 4
  simp [sideSize,freeSize]⟩

private theorem raw_center_inside (p : smallNeighborhood k c hc U hcU V) :
    sideSize k (rawCoordinates k c hc U hcU V (p.val,interiorToSource k (centerInterior k))) < 1 := by
  have he := raw_error k c hc U hcU V p (interiorToSource k (centerInterior k))
  change ‖rawCoordinates k c hc U hcU V (p.val,interiorToSource k (centerInterior k)) - 0‖ < 1/4 at he
  rw [sub_zero] at he
  exact (norm_sideProjection_le k _).trans_lt (he.trans (by norm_num))

include hattach in
private theorem raw_inside (p : smallNeighborhood k c hc U hcU V) (x : sideInteriorSet k) :
    sideSize k (rawCoordinates k c hc U hcU V (p.val,interiorToSource k x)) < 1 := by
  let f : C(sideInteriorSet k,E4) := (rawCoordinates k c hc U hcU V).comp
    ⟨fun v => (p.val,interiorToSource k v),continuous_const.prodMk (interiorToSource k).continuous⟩
  let : PreconnectedSpace (sideInteriorSet k) :=
    Subtype.preconnectedSpace (convex_sideInterior k).isPreconnected
  have hav : range f ⊆ {v | sideSize k v < 1} ∪ {v | 1 < sideSize k v} := by
    rintro v ⟨y,rfl⟩
    by_cases hy : sideSize k (f y) < 1
    · exact Or.inl hy
    · have hn : sideSize k (f y) ≠ 1 := by
        intro he
        have hb := raw_wall k c hc U hcU V hattach p (interiorToSource k y) he
        have hs := (attaching_iff_sideSize k y.val
          ((mem_targetSet_iff_sideSize k y.val).mpr y.property.1.le)).mp hb
        exact y.property.1.ne hs
      exact Or.inr (lt_of_le_of_ne (le_of_not_gt hy) (Ne.symm hn))
  have hdis : Disjoint {v : E4 | sideSize k v < 1} {v | 1 < sideSize k v} := by
    apply disjoint_left.mpr
    intro v hv hw
    change sideSize k v < 1 at hv
    change 1 < sideSize k v at hw
    linarith
  have hsub := IsPreconnected.subset_left_of_subset_union
    (isOpen_lt (continuous_sideSize k) continuous_const)
    (isOpen_lt continuous_const (continuous_sideSize k)) hdis hav
    ⟨f (centerInterior k),⟨centerInterior k,rfl⟩,raw_center_inside k c hc U hcU V p⟩
    (isPreconnected_range f.continuous)
  exact hsub ⟨x,rfl⟩

include hattach in
private theorem raw_properties (p : smallNeighborhood k c hc U hcU V) (x : Source k) :
    rawCoordinates k c hc U hcU V (p.val,x) ∈ targetSet k ∧
    (attaching k (rawCoordinates k c hc U hcU V (p.val,x)) ↔ attaching k x.val) := by
  by_cases hx : attaching k x.val
  · rw [raw_fixed_sides k c hc U hcU V hattach p x hx]
    exact ⟨(inclusion k x).property,Iff.rfl⟩
  · have hs := ((mem_sourceSet_iff_sizes k x.val).mp x.property).1
    have hn : sideSize k x.val ≠ 1 := fun h => hx
      ((attaching_iff_sideSize k x.val (inclusion k x).property).mpr h)
    let y : sideInteriorSet k := ⟨x.val,lt_of_le_of_ne hs hn,
      ((mem_sourceSet_iff_sizes k x.val).mp x.property).2⟩
    have hy : interiorToSource k y = x := rfl
    have hi := raw_inside k c hc U hcU V hattach p y
    rw [hy] at hi
    have ht := (mem_targetSet_iff_sideSize k _).mpr hi.le
    exact ⟨ht,iff_of_false (fun hb => hi.ne
      ((attaching_iff_sideSize k _ ht).mp hb)) hx⟩

private def smallRaw : C(smallNeighborhood k c hc U hcU V × Source k,E4) :=
  (rawCoordinates k c hc U hcU V).comp
    ⟨fun q => (q.1.val,q.2),continuous_subtype_val.prodMap continuous_id⟩
private def rawMap : C(smallNeighborhood k c hc U hcU V × Source k,Target k) :=
  ⟨fun q => ⟨smallRaw k c hc U hcU V q,(raw_properties k c hc U hcU V hattach q.1 q.2).1⟩,
    (smallRaw k c hc U hcU V).continuous.subtype_mk _⟩

private theorem rawMap_injective (p : smallNeighborhood k c hc U hcU V) :
    Injective (fun x => rawMap k c hc U hcU V hattach (p,x)) := by
  intro x y he
  have hr := congrArg Subtype.val he
  apply (isClosedEmbedding_physicalHandle k c hc).injective
  have hh : domainHandle k c hc U hcU x = domainHandle k c hc U hcU y := by
    apply p.val.val.property.1
    rw [← chart_raw k c hc U hcU V p.val x,← chart_raw k c hc U hcU V p.val y]
    exact congrArg c hr
  exact congrArg Subtype.val hh

private theorem rawMap_fixed (p : smallNeighborhood k c hc U hcU V) (x : Source k)
    (hx : attaching k x.val) : rawMap k c hc U hcU V hattach (p,x) = inclusion k x :=
  Subtype.ext (raw_fixed_sides k c hc U hcU V hattach p x hx)

/-- The raw embedding is manufactured from the same original h, for every k. -/
def rawEntry : C(smallNeighborhood k c hc U hcU V,Emb k) :=
  ⟨fun p => ⟨(rawMap k c hc U hcU V hattach).curry p,
      rawMap_injective k c hc U hcU V hattach p,
      fun x => (raw_properties k c hc U hcU V hattach p x).2,
      rawMap_fixed k c hc U hcU V hattach p⟩,
    (rawMap k c hc U hcU V hattach).curry.continuous.subtype_mk _⟩

theorem rawEntry_chart (p : smallNeighborhood k c hc U hcU V) (x : Source k) :
    c ((rawEntry k c hc U hcU V hattach p).val x).val = p.val.val.val (domainHandle k c hc U hcU x) :=
  chart_raw k c hc U hcU V p.val x

theorem rawEntry_inclusion : rawEntry k c hc U hcU V hattach
    ⟨⟨originalInclusion U V,originalInclusion_mem_rangeNeighborhood k c hc U hcU V⟩,
      originalInclusion_mem_smallNeighborhood k c hc U hcU V⟩ = inclusionEmbedding k := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (raw_inclusion k c hc U hcU V x)

private def originalParameter : C(smallNeighborhood k c hc U hcU V,OriginalEmbeddings U V) :=
  ⟨fun p => p.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
private theorem originalParameter_open : IsOpenEmbedding (originalParameter k c hc U hcU V) :=
  (rangeNeighborhood k c hc U hcU V).isOpenEmbedding'.comp
    (smallNeighborhood k c hc U hcU V).isOpenEmbedding'

include hattach in
/-- A genuine original-topology neighborhood supplies the actual raw local
input in ANY prescribed standard neighborhood. No raw Emb/local image/proper
boundary or desired map is a hypothesis. -/
theorem exists_original_raw_entry (Q : TopologicalSpace.Opens (Emb k))
    (hQ : inclusionEmbedding k ∈ Q) :
    ∃(P : TopologicalSpace.Opens (OriginalEmbeddings U V))(hi : originalInclusion U V ∈ P)
      (e : C(P,Q)),
      (∀p x,c ((e p).val.val x).val = p.val.val (domainHandle k c hc U hcU x)) ∧
      (e ⟨originalInclusion U V,hi⟩).val = inclusionEmbedding k := by
  let R : TopologicalSpace.Opens (smallNeighborhood k c hc U hcU V) :=
    ⟨(rawEntry k c hc U hcU V hattach) ⁻¹' Q,Q.isOpen.preimage (rawEntry k c hc U hcU V hattach).continuous⟩
  let h0 : smallNeighborhood k c hc U hcU V :=
    ⟨⟨originalInclusion U V,originalInclusion_mem_rangeNeighborhood k c hc U hcU V⟩,
      originalInclusion_mem_smallNeighborhood k c hc U hcU V⟩
  have hh0 : h0 ∈ R := by
    change rawEntry k c hc U hcU V hattach h0 ∈ Q
    rw [rawEntry_inclusion]
    exact hQ
  let j : C(R,OriginalEmbeddings U V) :=
    (originalParameter k c hc U hcU V).comp ⟨Subtype.val,continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := (originalParameter_open k c hc U hcU V).comp R.isOpenEmbedding'
  let P : TopologicalSpace.Opens (OriginalEmbeddings U V) := ⟨range j,hj.isOpen_range⟩
  let eqv : R ≃ₜ P := hj.isEmbedding.toHomeomorph
  have hi : originalInclusion U V ∈ P := ⟨⟨h0,hh0⟩,rfl⟩
  let e : C(P,Q) :=
    ⟨fun p => ⟨rawEntry k c hc U hcU V hattach (eqv.symm p).val,(eqv.symm p).property⟩,
      ((rawEntry k c hc U hcU V hattach).continuous.comp
        (continuous_subtype_val.comp eqv.symm.continuous)).subtype_mk _⟩
  refine ⟨P,hi,e,?_,?_⟩
  · intro p x
    have hp : (eqv.symm p).val.val.val = p.val := congrArg Subtype.val (eqv.apply_symm_apply p)
    change c ((rawEntry k c hc U hcU V hattach (eqv.symm p).val).val x).val = _
    rw [rawEntry_chart,hp]
  · have hh : eqv.symm ⟨originalInclusion U V,hi⟩ = ⟨h0,hh0⟩ := by
      apply eqv.injective
      rw [eqv.apply_symm_apply]
      rfl
    change rawEntry k c hc U hcU V hattach (eqv.symm _).val = _
    rw [hh]
    exact rawEntry_inclusion k c hc U hcU V hattach

include hc in
omit [T2Space X] [LocallyCompactSpace X] in
private theorem physicalInterior_source : physicalInterior k ⊆ c.source := by
  intro v hv
  apply hc
  rw [mem_closedBall,dist_zero_right,norm_eq_max_sizes k v]
  exact max_le (hv.1.le.trans (by norm_num)) (hv.2.le.trans (by norm_num))

include hc in
omit [T2Space X] [LocallyCompactSpace X] in
private theorem physicalInterior_image : c '' physicalInterior k ⊆ range (physicalHandle k c hc) := by
  rintro y ⟨v,hv,rfl⟩
  exact ⟨⟨v,(mem_sourceSet_iff_sizes k v).mpr ⟨hv.1.le,hv.2.le⟩⟩,rfl⟩

omit [T2Space X] [LocallyCompactSpace X] in
/-- Actual full frontier control, including k0 and k4, comes from the
expanded ambient chart and the strict physical interior. -/
theorem physicalHandle_frontier (x : Source k)
    (hx : physicalHandle k c hc x ∈ frontier (range (physicalHandle k c hc))) :
    x ∈ sourceBoundary k := by
  by_contra hxb
  have hg := (source_not_boundary_iff k x).mp hxb
  have ho := c.isOpen_image_of_subset_source (physicalInterior_open k)
    (physicalInterior_source k c hc)
  have hm : physicalHandle k c hc x ∈ c '' physicalInterior k := ⟨x.val,hg,rfl⟩
  have hi : physicalHandle k c hc x ∈ interior (range (physicalHandle k c hc)) :=
    (interior_mono (physicalInterior_image k c hc)) (by rwa [ho.interior_eq])
  exact hx.2 hi

omit [LocallyCompactSpace X] in
theorem isClosedEmbedding_domainHandle : IsClosedEmbedding (domainHandle k c hc U hcU) := by
  apply (domainHandle k c hc U hcU).continuous.isClosedEmbedding
  intro x y h
  exact (isClosedEmbedding_physicalHandle k c hc).injective (congrArg Subtype.val h)

omit [T2Space X] [LocallyCompactSpace X] in
theorem domainHandle_frontier (x : Source k)
    (hx : domainHandle k c hc U hcU x ∈ frontier (range (domainHandle k c hc U hcU))) :
    x ∈ sourceBoundary k := by
  have hr : range (domainHandle k c hc U hcU) =
      (Subtype.val : U → X) ⁻¹' range (physicalHandle k c hc) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,Subtype.ext hz⟩
  apply physicalHandle_frontier k c hc x
  have he := U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val (range (physicalHandle k c hc))
  have hh : domainHandle k c hc U hcU x ∈
      (Subtype.val : U → X) ⁻¹' frontier (range (physicalHandle k c hc)) := by
    rw [he,← hr]
    exact hx
  exact hh

end EdwardsKirbyUniformHandle
