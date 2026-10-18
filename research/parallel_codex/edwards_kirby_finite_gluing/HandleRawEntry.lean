import IndexTwoHandleAddition
import Mathlib.Analysis.Normed.Module.Connected

/-! Raw near-inclusion handle restrictions in an actual ambient open chart.
The compact-open neighborhood, coordinate range and proper-boundary condition
are constructed, not supplied as a local embedding certificate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdwardsKirbyFiniteGluing
open Set Topology Function Metric
open EdwardsKirbyMultiHandle EdwardsKirbyRelativeHandle
open scoped ContinuousMap Classical

abbrev HandleAmbient := Fin 4 → ℝ
abbrev FixedGlobalEmbeddings {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) (V : Set X) :=
  {h : C(U,X) // Injective h ∧ ∀x : U,(x : X) ∈ V → h x = (x : X)}

def fixedGlobalInclusion {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) (V : Set X) : FixedGlobalEmbeddings U V :=
  ⟨⟨Subtype.val,continuous_subtype_val⟩,Subtype.val_injective,fun _ _ => rfl⟩

def handleCoordinates : C(Source2,HandleAmbient) :=
  ⟨fun x => (indexTwoBlockHomeomorph (inclusion2 x)).val,
    continuous_subtype_val.comp (indexTwoBlockHomeomorph.continuous.comp inclusion2.continuous)⟩

private theorem coordinates_norm (x : Source2) : ‖handleCoordinates x‖ ≤ 4 := by
  change ‖indexTwoCoordinates (((x.1.1 : ℝ),(x.1.2 : ℝ)),x.2.val)‖ ≤ 4
  rw [indexTwoCoordinates.norm_map,Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have ha := abs_le.mpr x.1.1.property
  have hb := abs_le.mpr x.1.2.property
  have hc : ‖x.2.val‖ ≤ 4 := by simpa only [mem_closedBall,dist_zero_right] using x.2.property
  exact max_le (max_le (by linarith) (by linarith)) hc

private theorem injective_handleCoordinates : Injective handleCoordinates :=
  Subtype.val_injective.comp (indexTwoBlockHomeomorph.injective.comp inclusionEmbedding2.property.1)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  (c : OpenPartialHomeomorph HandleAmbient X)
  (hc : closedBall (0 : HandleAmbient) 5 ⊆ c.source)

include hc in
omit [T2Space X] [LocallyCompactSpace X] in
private theorem coordinates_source (x : Source2) : handleCoordinates x ∈ c.source :=
  hc (by simpa only [mem_closedBall,dist_zero_right] using (coordinates_norm x).trans (by norm_num : (4 : ℝ) ≤ 5))

/-- The actual original compact handle in the same ambient space. -/
def chartHandle : C(Source2,X) :=
  ⟨fun x => c (handleCoordinates x),
    c.continuousOn.comp_continuous handleCoordinates.continuous (coordinates_source c hc)⟩

omit [LocallyCompactSpace X] in
theorem isClosedEmbedding_chartHandle : IsClosedEmbedding (chartHandle c hc) := by
  apply (chartHandle c hc).continuous.isClosedEmbedding
  intro x y h
  exact injective_handleCoordinates (c.injOn (coordinates_source c hc x) (coordinates_source c hc y) h)

variable (U : TopologicalSpace.Opens X)
  (hcU : MapsTo c (closedBall (0 : HandleAmbient) 5) U) (V : Set X)

local instance : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

/-- The compact handle really lies in the ORIGINAL domain U. -/
def domainChartHandle : C(Source2,U) :=
  ⟨fun x => ⟨chartHandle c hc x,hcU (by
      simpa only [mem_closedBall,dist_zero_right] using
        (coordinates_norm x).trans (by norm_num : (4 : ℝ) ≤ 5))⟩,
    (chartHandle c hc).continuous.subtype_mk _⟩

private def originalRestriction : C(FixedGlobalEmbeddings U V × Source2,X) :=
  ⟨fun p => p.1.val (domainChartHandle c hc U hcU p.2),
    continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((domainChartHandle c hc U hcU).continuous.comp continuous_snd))⟩

/-- This is an actual compact-open range condition, open at the inclusion. -/
def chartRangeNeighborhood : TopologicalSpace.Opens (FixedGlobalEmbeddings U V) :=
  ⟨{h | MapsTo ((originalRestriction c hc U hcU V).curry h) univ c.target},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ c.open_target).preimage
      (originalRestriction c hc U hcU V).curry.continuous⟩

theorem inclusion_mem_chartRangeNeighborhood :
    fixedGlobalInclusion U V ∈ chartRangeNeighborhood c hc U hcU V := by
  intro x _
  exact c.map_source (coordinates_source c hc x)

private def rawCoordinates : C(chartRangeNeighborhood c hc U hcU V × Source2,HandleAmbient) :=
  ⟨fun p => c.symm (p.1.val.val (domainChartHandle c hc U hcU p.2)),
    c.symm.continuousOn.comp_continuous
      ((originalRestriction c hc U hcU V).continuous.comp
        (continuous_subtype_val.prodMap continuous_id))
      (fun p => p.1.property (mem_univ p.2))⟩

private theorem rawCoordinates_inclusion (x : Source2) :
    rawCoordinates c hc U hcU V
      (⟨fixedGlobalInclusion U V,inclusion_mem_chartRangeNeighborhood c hc U hcU V⟩,x) =
      handleCoordinates x := c.left_inv (coordinates_source c hc x)

private def coordinateError : C(chartRangeNeighborhood c hc U hcU V × Source2,HandleAmbient) :=
  rawCoordinates c hc U hcU V - handleCoordinates.comp ContinuousMap.snd

/-- An open condition in the ORIGINAL global embedding topology, with a real
inclusion witness. It controls all four pulled-back coordinates. -/
def coordinateSmallNeighborhood : TopologicalSpace.Opens (chartRangeNeighborhood c hc U hcU V) :=
  ⟨{h | MapsTo ((coordinateError c hc U hcU V).curry h) univ (ball 0 (1/4))},
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_ball).preimage
      (coordinateError c hc U hcU V).curry.continuous⟩

theorem inclusion_mem_coordinateSmallNeighborhood :
    (⟨fixedGlobalInclusion U V,inclusion_mem_chartRangeNeighborhood c hc U hcU V⟩ : chartRangeNeighborhood c hc U hcU V)
      ∈ coordinateSmallNeighborhood c hc U hcU V := by
  intro x _
  change rawCoordinates c hc U hcU V (_,x) - handleCoordinates x ∈ ball 0 (1/4)
  rw [rawCoordinates_inclusion]
  simp

private def tailCoordinates : C(HandleAmbient,Spatial2) :=
  ⟨fun v => ![v 2,v 3], by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun v : HandleAmbient => v 2)
      exact continuous_apply 2
    · change Continuous (fun v : HandleAmbient => v 3)
      exact continuous_apply 3⟩

private theorem norm_tail_le (v : HandleAmbient) : ‖tailCoordinates v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i
  · exact norm_le_pi_norm v 2
  · exact norm_le_pi_norm v 3

private theorem tail_input (x : Source2) : tailCoordinates (handleCoordinates x) = x.2.val := by
  funext i
  fin_cases i <;> rfl

private theorem raw_error (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2) :
    ‖rawCoordinates c hc U hcU V (p.val,x) - handleCoordinates x‖ < 1/4 := by
  have he := p.property (mem_univ x)
  change rawCoordinates c hc U hcU V (p.val,x) - handleCoordinates x ∈ ball 0 (1/4) at he
  simpa only [mem_ball,dist_zero_right] using he

private theorem raw_tail_bound (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2) :
    ‖tailCoordinates (rawCoordinates c hc U hcU V (p.val,x))‖ < 5 := by
  have he := (norm_tail_le (rawCoordinates c hc U hcU V (p.val,x) - handleCoordinates x)).trans_lt
    (raw_error c hc U hcU V p x)
  have hh : tailCoordinates (rawCoordinates c hc U hcU V (p.val,x) - handleCoordinates x) =
      tailCoordinates (rawCoordinates c hc U hcU V (p.val,x)) - x.2.val := by
    funext i
    fin_cases i <;> rfl
  rw [hh] at he
  have hx : ‖x.2.val‖ ≤ 4 := by simpa only [mem_closedBall,dist_zero_right] using x.2.property
  have ht := norm_le_norm_sub_add (tailCoordinates (rawCoordinates c hc U hcU V (p.val,x))) x.2.val
  linarith

private theorem chart_raw (p : chartRangeNeighborhood c hc U hcU V) (x : Source2) :
    c (rawCoordinates c hc U hcU V (p,x)) = p.val.val (domainChartHandle c hc U hcU x) :=
  c.right_inv (p.property (mem_univ x))

variable (hattach : ∀b : SidePair,sideBoundary b → ∀z : Spatial2,‖z‖ ≤ 5 →
  c (indexTwoCoordinates (((b.1 : ℝ),(b.2 : ℝ)),z)) ∈ V)

include hattach in
private theorem raw_fixed_sides (p : coordinateSmallNeighborhood c hc U hcU V)
    (x : Source2) (hx : sideBoundary x.1) :
    rawCoordinates c hc U hcU V (p.val,x) = handleCoordinates x := by
  have hv : chartHandle c hc x ∈ V := hattach x.1 hx x.2.val
    ((by simpa only [mem_closedBall,dist_zero_right] using x.2.property : ‖x.2.val‖ ≤ 4).trans (by norm_num))
  change c.symm (p.val.val.val (domainChartHandle c hc U hcU x)) = _
  rw [p.val.val.property.2 (domainChartHandle c hc U hcU x) hv]
  exact c.left_inv (coordinates_source c hc x)

include hattach in
/-- A point cannot cross an attaching wall: at an apparent wall image the
same global embedding already fixes that image point. Global injectivity
therefore forces the original point to be on the original wall. -/
private theorem raw_wall (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2)
    (h0 : |rawCoordinates c hc U hcU V (p.val,x) 0| ≤ 1)
    (h1 : |rawCoordinates c hc U hcU V (p.val,x) 1| ≤ 1)
    (hb : |rawCoordinates c hc U hcU V (p.val,x) 0| = 1 ∨
      |rawCoordinates c hc U hcU V (p.val,x) 1| = 1) : sideBoundary x.1 := by
  let v := rawCoordinates c hc U hcU V (p.val,x)
  let b : SidePair := (⟨v 0,abs_le.mp h0⟩,⟨v 1,abs_le.mp h1⟩)
  have hv : indexTwoCoordinates (((b.1 : ℝ),(b.2 : ℝ)),tailCoordinates v) = v := by
    funext i
    fin_cases i <;> rfl
  have hs : v ∈ c.source := by
    apply hc
    rw [mem_closedBall,dist_zero_right,← hv,indexTwoCoordinates.norm_map,
      Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (max_le (h0.trans (by norm_num)) (h1.trans (by norm_num)))
      (raw_tail_bound c hc U hcU V p x).le
  have hcv : c v ∈ V := by
    rw [← hv]
    exact hattach b hb (tailCoordinates v) (raw_tail_bound c hc U hcU V p x).le
  have hvball : v ∈ closedBall (0 : HandleAmbient) 5 := by
    rw [mem_closedBall,dist_zero_right,← hv,indexTwoCoordinates.norm_map,
      Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (max_le (h0.trans (by norm_num)) (h1.trans (by norm_num)))
      (raw_tail_bound c hc U hcU V p x).le
  let y : U := ⟨c v,hcU hvball⟩
  have hf : p.val.val.val y = c v := p.val.val.property.2 y hcv
  have he : chartHandle c hc x = c v := congrArg Subtype.val
    (p.val.val.property.1 ((chart_raw c hc U hcU V p.val x).symm.trans hf.symm))
  have hcoord : handleCoordinates x = v :=
    c.injOn (coordinates_source c hc x) hs he
  rcases hb with hb | hb
  · have he : (x.1.1 : ℝ) = v 0 := congrArg (fun w : HandleAmbient => w 0) hcoord
    exact Or.inl (by rw [he]; exact hb)
  · have he : (x.1.2 : ℝ) = v 1 := congrArg (fun w : HandleAmbient => w 1) hcoord
    exact Or.inr (by rw [he]; exact hb)

private def sideInteriorDomain : Set ((ℝ × ℝ) × Spatial2) :=
  (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ closedBall 0 4

private def interiorToSource : C(sideInteriorDomain,Source2) :=
  ⟨fun x => ((⟨x.val.1.1,⟨x.property.1.1.1.le,x.property.1.1.2.le⟩⟩,
      ⟨x.val.1.2,⟨x.property.1.2.1.le,x.property.1.2.2.le⟩⟩),⟨x.val.2,x.property.2⟩),by
    apply Continuous.prodMk
    · exact (((continuous_fst.comp continuous_fst).comp continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_snd.comp continuous_fst).comp continuous_subtype_val).subtype_mk _)
    · exact ((continuous_snd.comp continuous_subtype_val).subtype_mk _)⟩

private theorem interiorToSource_not_boundary (x : sideInteriorDomain) :
    ¬sideBoundary (interiorToSource x).1 := by
  change ¬(|x.val.1.1| = 1 ∨ |x.val.1.2| = 1)
  have ha : |x.val.1.1| < 1 := abs_lt.mpr x.property.1.1
  have hb : |x.val.1.2| < 1 := abs_lt.mpr x.property.1.2
  exact not_or.mpr ⟨ha.ne,hb.ne⟩

private def sideInteriorImage : Set HandleAmbient := {v | |v 0| < 1 ∧ |v 1| < 1}
private def sideExteriorImage : Set HandleAmbient := {v | 1 < |v 0| ∨ 1 < |v 1|}
private theorem sideInteriorImage_open : IsOpen sideInteriorImage :=
  (isOpen_lt ((continuous_apply 0).abs) continuous_const).inter
    (isOpen_lt ((continuous_apply 1).abs) continuous_const)
private theorem sideExteriorImage_open : IsOpen sideExteriorImage :=
  (isOpen_lt continuous_const ((continuous_apply 0).abs)).union
    (isOpen_lt continuous_const ((continuous_apply 1).abs))

private def centerInterior : sideInteriorDomain :=
  ⟨((0,0),0),⟨⟨by norm_num,by norm_num⟩,by simp⟩⟩

private theorem raw_center_inside (p : coordinateSmallNeighborhood c hc U hcU V) :
    rawCoordinates c hc U hcU V (p.val,interiorToSource centerInterior) ∈ sideInteriorImage := by
  have he := raw_error c hc U hcU V p (interiorToSource centerInterior)
  have hz : handleCoordinates (interiorToSource centerInterior) = 0 := by
    funext i
    fin_cases i <;> rfl
  rw [hz,sub_zero] at he
  exact ⟨(norm_le_pi_norm _ 0).trans_lt (he.trans (by norm_num)),
    (norm_le_pi_norm _ 1).trans_lt (he.trans (by norm_num))⟩

include hattach in
private theorem raw_inside (p : coordinateSmallNeighborhood c hc U hcU V)
    (x : sideInteriorDomain) :
    rawCoordinates c hc U hcU V (p.val,interiorToSource x) ∈ sideInteriorImage := by
  let f : C(sideInteriorDomain,HandleAmbient) :=
    (rawCoordinates c hc U hcU V).comp
      ⟨fun q => (p.val,interiorToSource q),continuous_const.prodMk interiorToSource.continuous⟩
  have hd : IsPreconnected sideInteriorDomain :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).prod
      (isConnected_closedBall (by norm_num : (0 : ℝ) ≤ 4)).isPreconnected
  let : PreconnectedSpace sideInteriorDomain := Subtype.preconnectedSpace hd
  have hav : range f ⊆ sideInteriorImage ∪ sideExteriorImage := by
    rintro v ⟨y,rfl⟩
    by_cases h0 : |f y 0| < 1
    · by_cases h1 : |f y 1| < 1
      · exact Or.inl ⟨h0,h1⟩
      · have hn : |f y 1| ≠ 1 := by
          intro he
          exact interiorToSource_not_boundary y
            (raw_wall c hc U hcU V hattach p (interiorToSource y) h0.le he.le (Or.inr he))
        exact Or.inr (Or.inr (lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hn)))
    · by_cases h1 : |f y 1| ≤ 1
      · have hn : |f y 0| ≠ 1 := by
          intro he
          exact interiorToSource_not_boundary y
            (raw_wall c hc U hcU V hattach p (interiorToSource y) he.le h1 (Or.inl he))
        exact Or.inr (Or.inl (lt_of_le_of_ne (le_of_not_gt h0) (Ne.symm hn)))
      · exact Or.inr (Or.inr (lt_of_not_ge h1))
  have hdis : Disjoint sideInteriorImage sideExteriorImage := by
    apply disjoint_left.mpr
    intro v hv hw
    rcases hw with hw | hw <;> linarith [hv.1,hv.2]
  have hsub := IsPreconnected.subset_left_of_subset_union sideInteriorImage_open
    sideExteriorImage_open hdis hav
    ⟨f centerInterior,⟨centerInterior,rfl⟩,raw_center_inside c hc U hcU V p⟩
    (isPreconnected_range f.continuous)
  exact hsub ⟨x,rfl⟩

include hattach in
private theorem raw_side_properties (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2) :
    (|rawCoordinates c hc U hcU V (p.val,x) 0| ≤ 1 ∧ |rawCoordinates c hc U hcU V (p.val,x) 1| ≤ 1) ∧
    ((|rawCoordinates c hc U hcU V (p.val,x) 0| = 1 ∨ |rawCoordinates c hc U hcU V (p.val,x) 1| = 1)
      ↔ sideBoundary x.1) := by
  by_cases hx : sideBoundary x.1
  · rw [raw_fixed_sides c hc U hcU V hattach p x hx]
    exact ⟨⟨abs_le.mpr x.1.1.property,abs_le.mpr x.1.2.property⟩,Iff.rfl⟩
  · have h0 : |(x.1.1 : ℝ)| < 1 := lt_of_le_of_ne (abs_le.mpr x.1.1.property)
      (fun he => hx (Or.inl he))
    have h1 : |(x.1.2 : ℝ)| < 1 := lt_of_le_of_ne (abs_le.mpr x.1.2.property)
      (fun he => hx (Or.inr he))
    let y : sideInteriorDomain := ⟨(((x.1.1 : ℝ),(x.1.2 : ℝ)),x.2.val),
      ⟨⟨abs_lt.mp h0,abs_lt.mp h1⟩,x.2.property⟩⟩
    have hy : interiorToSource y = x := rfl
    have hi := raw_inside c hc U hcU V hattach p y
    rw [hy] at hi
    exact ⟨⟨hi.1.le,hi.2.le⟩,iff_of_false
      (not_or.mpr ⟨hi.1.ne,hi.2.ne⟩) hx⟩

private def smallRawCoordinates : C(coordinateSmallNeighborhood c hc U hcU V × Source2,HandleAmbient) :=
  (rawCoordinates c hc U hcU V).comp
    ⟨fun p => (p.1.val,p.2),continuous_subtype_val.prodMap continuous_id⟩

private def rawHandleMap : C(coordinateSmallNeighborhood c hc U hcU V × Source2,Space2) :=
  ⟨fun p => ((⟨smallRawCoordinates c hc U hcU V p 0,
      abs_le.mp (raw_side_properties c hc U hcU V hattach p.1 p.2).1.1⟩,
      ⟨smallRawCoordinates c hc U hcU V p 1,
      abs_le.mp (raw_side_properties c hc U hcU V hattach p.1 p.2).1.2⟩),
      tailCoordinates (smallRawCoordinates c hc U hcU V p)),
    ((((continuous_apply 0).comp (smallRawCoordinates c hc U hcU V).continuous).subtype_mk _).prodMk
      (((continuous_apply 1).comp (smallRawCoordinates c hc U hcU V).continuous).subtype_mk _)).prodMk
      (tailCoordinates.continuous.comp (smallRawCoordinates c hc U hcU V).continuous)⟩

private theorem rawHandleMap_coordinates (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2) :
    (indexTwoBlockHomeomorph (rawHandleMap c hc U hcU V hattach (p,x))).val =
      rawCoordinates c hc U hcU V (p.val,x) := by
  funext i
  fin_cases i <;> rfl

private theorem rawHandleMap_injective (p : coordinateSmallNeighborhood c hc U hcU V) :
    Injective (fun x => rawHandleMap c hc U hcU V hattach (p,x)) := by
  intro x y he
  have hr := congrArg (fun z : Space2 => (indexTwoBlockHomeomorph z).val) he
  rw [rawHandleMap_coordinates,rawHandleMap_coordinates] at hr
  apply (isClosedEmbedding_chartHandle c hc).injective
  have he : domainChartHandle c hc U hcU x = domainChartHandle c hc U hcU y := by
    apply p.val.val.property.1
    rw [← chart_raw c hc U hcU V p.val x,← chart_raw c hc U hcU V p.val y,hr]
  exact congrArg Subtype.val he

private theorem rawHandleMap_fixed (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2)
    (hx : sideBoundary x.1) : rawHandleMap c hc U hcU V hattach (p,x) = inclusion2 x := by
  apply indexTwoBlockHomeomorph.injective
  apply Subtype.ext
  exact (rawHandleMap_coordinates c hc U hcU V hattach p x).trans
    (raw_fixed_sides c hc U hcU V hattach p x hx)

/-- The raw map into Emb2 is now manufactured from the original global map,
with proper boundary derived by the fixed-collar barrier. -/
def rawIndexTwoEntry : C(coordinateSmallNeighborhood c hc U hcU V,Emb2) :=
  ⟨fun p => ⟨(rawHandleMap c hc U hcU V hattach).curry p,
      rawHandleMap_injective c hc U hcU V hattach p,
      (fun x => (raw_side_properties c hc U hcU V hattach p x).2),
      rawHandleMap_fixed c hc U hcU V hattach p⟩,
    (rawHandleMap c hc U hcU V hattach).curry.continuous.subtype_mk _⟩

theorem rawIndexTwoEntry_chart (p : coordinateSmallNeighborhood c hc U hcU V) (x : Source2) :
    c ((indexTwoBlockHomeomorph ((rawIndexTwoEntry c hc U hcU V hattach p).val x)).val) =
      p.val.val.val (domainChartHandle c hc U hcU x) := by
  rw [show (indexTwoBlockHomeomorph ((rawIndexTwoEntry c hc U hcU V hattach p).val x)).val =
    rawCoordinates c hc U hcU V (p.val,x) from rawHandleMap_coordinates c hc U hcU V hattach p x]
  exact chart_raw c hc U hcU V p.val x

theorem rawIndexTwoEntry_inclusion :
    rawIndexTwoEntry c hc U hcU V hattach
      ⟨⟨fixedGlobalInclusion U V,inclusion_mem_chartRangeNeighborhood c hc U hcU V⟩,
        inclusion_mem_coordinateSmallNeighborhood c hc U hcU V⟩ = inclusionEmbedding2 := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  apply indexTwoBlockHomeomorph.injective
  apply Subtype.ext
  exact (rawHandleMap_coordinates c hc U hcU V hattach _ x).trans
    (rawCoordinates_inclusion c hc U hcU V x)

private def originalSmallParameter : C(coordinateSmallNeighborhood c hc U hcU V,FixedGlobalEmbeddings U V) :=
  ⟨fun p => p.val.val,continuous_subtype_val.comp continuous_subtype_val⟩

private theorem isOpenEmbedding_originalSmallParameter : IsOpenEmbedding (originalSmallParameter c hc U hcU V) :=
  (chartRangeNeighborhood c hc U hcU V).isOpenEmbedding'.comp
    (coordinateSmallNeighborhood c hc U hcU V).isOpenEmbedding'

include hattach in
/-- Near the original global inclusion, the raw local restriction is actually
manufactured inside any prescribed open standard Emb2 neighborhood. The only
geometric input is the genuine expanded ambient chart and the original fixed
attaching collar; no local embedding, image or proper-boundary certificate is
input. -/
theorem exists_raw_indexTwo_restriction (Q : TopologicalSpace.Opens Emb2)
    (hQ : inclusionEmbedding2 ∈ Q) :
    ∃ (P : TopologicalSpace.Opens (FixedGlobalEmbeddings U V))
      (hi : fixedGlobalInclusion U V ∈ P) (e : C(P,Q)),
      (∀p x,c ((indexTwoBlockHomeomorph ((e p).val.val x)).val) =
        p.val.val (domainChartHandle c hc U hcU x)) ∧
      (e ⟨fixedGlobalInclusion U V,hi⟩).val = inclusionEmbedding2 := by
  let R : TopologicalSpace.Opens (coordinateSmallNeighborhood c hc U hcU V) :=
    ⟨(rawIndexTwoEntry c hc U hcU V hattach) ⁻¹' Q,
      Q.isOpen.preimage (rawIndexTwoEntry c hc U hcU V hattach).continuous⟩
  let h0 : coordinateSmallNeighborhood c hc U hcU V :=
    ⟨⟨fixedGlobalInclusion U V,inclusion_mem_chartRangeNeighborhood c hc U hcU V⟩,
      inclusion_mem_coordinateSmallNeighborhood c hc U hcU V⟩
  have hh0 : h0 ∈ R := by
    change rawIndexTwoEntry c hc U hcU V hattach h0 ∈ Q
    rw [rawIndexTwoEntry_inclusion]
    exact hQ
  let k : C(R,FixedGlobalEmbeddings U V) :=
    (originalSmallParameter c hc U hcU V).comp ⟨Subtype.val,continuous_subtype_val⟩
  have hk : IsOpenEmbedding k :=
    (isOpenEmbedding_originalSmallParameter c hc U hcU V).comp R.isOpenEmbedding'
  let P : TopologicalSpace.Opens (FixedGlobalEmbeddings U V) := ⟨range k,hk.isOpen_range⟩
  let eqv : R ≃ₜ P := hk.isEmbedding.toHomeomorph
  have hi : fixedGlobalInclusion U V ∈ P := ⟨⟨h0,hh0⟩,rfl⟩
  let e : C(P,Q) :=
    ⟨fun p => ⟨rawIndexTwoEntry c hc U hcU V hattach (eqv.symm p).val,(eqv.symm p).property⟩,
      ((rawIndexTwoEntry c hc U hcU V hattach).continuous.comp
        (continuous_subtype_val.comp eqv.symm.continuous)).subtype_mk _⟩
  refine ⟨P,hi,e,?_,?_⟩
  · intro p x
    have hp : (eqv.symm p).val.val.val = p.val :=
      congrArg Subtype.val (eqv.apply_symm_apply p)
    change c ((indexTwoBlockHomeomorph
      ((rawIndexTwoEntry c hc U hcU V hattach (eqv.symm p).val).val x)).val) = _
    rw [rawIndexTwoEntry_chart,hp]
  · have hh : eqv.symm ⟨fixedGlobalInclusion U V,hi⟩ = ⟨h0,hh0⟩ := by
      apply eqv.injective
      rw [eqv.apply_symm_apply]
      rfl
    change rawIndexTwoEntry c hc U hcU V hattach (eqv.symm _).val = _
    rw [hh]
    exact rawIndexTwoEntry_inclusion c hc U hcU V hattach

private def coordinateHandleInterior : Set HandleAmbient :=
  {v | (|v 0| < 1 ∧ |v 1| < 1) ∧ ‖tailCoordinates v‖ < 4}
private theorem coordinateHandleInterior_open : IsOpen coordinateHandleInterior :=
  sideInteriorImage_open.inter (isOpen_lt tailCoordinates.continuous.norm continuous_const)

include hc in
omit [T2Space X] [LocallyCompactSpace X] in
private theorem coordinateHandleInterior_source : coordinateHandleInterior ⊆ c.source := by
  intro v hv
  apply hc
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
  intro i
  fin_cases i
  · exact hv.1.1.le.trans (by norm_num)
  · exact hv.1.2.le.trans (by norm_num)
  · have h := (norm_le_pi_norm (tailCoordinates v) 0).trans_lt hv.2
    exact h.le.trans (by norm_num)
  · have h := (norm_le_pi_norm (tailCoordinates v) 1).trans_lt hv.2
    exact h.le.trans (by norm_num)

include hc in
omit [T2Space X] [LocallyCompactSpace X] in
private theorem coordinateHandleInterior_image : c '' coordinateHandleInterior ⊆ range (chartHandle c hc) := by
  rintro y ⟨v,hv,rfl⟩
  let x : Source2 := ((⟨v 0,abs_le.mp hv.1.1.le⟩,⟨v 1,abs_le.mp hv.1.2.le⟩),
    ⟨tailCoordinates v,by simpa only [mem_closedBall,dist_zero_right] using hv.2.le⟩)
  refine ⟨x,?_⟩
  apply congrArg c
  change indexTwoCoordinates (((x.1.1 : ℝ),(x.1.2 : ℝ)),x.2.val) = v
  funext i
  fin_cases i <;> rfl

omit [T2Space X] [LocallyCompactSpace X] in
/-- The ambient frontier condition required for identity extension is proved
from the genuine open chart, not inserted as another handle certificate. -/
theorem chartHandle_frontier (x : Source2)
    (hx : chartHandle c hc x ∈ frontier (range (chartHandle c hc))) :
    x ∈ sourceBoundary2 := by
  by_contra hxb
  have hside : ¬sideBoundary x.1 := fun hs => hxb (Or.inl hs)
  have hfree : ‖x.2.val‖ ≠ 4 := fun hf => hxb (Or.inr hf)
  have hs0 : |(x.1.1 : ℝ)| < 1 := lt_of_le_of_ne (abs_le.mpr x.1.1.property)
    (fun he => hside (Or.inl he))
  have hs1 : |(x.1.2 : ℝ)| < 1 := lt_of_le_of_ne (abs_le.mpr x.1.2.property)
    (fun he => hside (Or.inr he))
  have hnorm : ‖x.2.val‖ < 4 := lt_of_le_of_ne
    (by simpa only [mem_closedBall,dist_zero_right] using x.2.property) hfree
  have hg : handleCoordinates x ∈ coordinateHandleInterior :=
    ⟨⟨hs0,hs1⟩,by rw [tail_input]; exact hnorm⟩
  have ho := c.isOpen_image_of_subset_source coordinateHandleInterior_open
    (coordinateHandleInterior_source c hc)
  have hm : chartHandle c hc x ∈ c '' coordinateHandleInterior := ⟨handleCoordinates x,hg,rfl⟩
  have hi : chartHandle c hc x ∈ interior (range (chartHandle c hc)) :=
    (interior_mono (coordinateHandleInterior_image c hc)) (by rwa [ho.interior_eq])
  exact hx.2 hi

omit [LocallyCompactSpace X] in
theorem isClosedEmbedding_domainChartHandle : IsClosedEmbedding (domainChartHandle c hc U hcU) := by
  apply (domainChartHandle c hc U hcU).continuous.isClosedEmbedding
  intro x y h
  exact (isClosedEmbedding_chartHandle c hc).injective (congrArg Subtype.val h)

omit [T2Space X] [LocallyCompactSpace X] in
theorem domainChartHandle_frontier (x : Source2)
    (hx : domainChartHandle c hc U hcU x ∈ frontier (range (domainChartHandle c hc U hcU))) :
    x ∈ sourceBoundary2 := by
  have hr : range (domainChartHandle c hc U hcU) =
      (Subtype.val : U → X) ⁻¹' range (chartHandle c hc) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,Subtype.ext hz⟩
  apply chartHandle_frontier c hc x
  have he := U.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val (range (chartHandle c hc))
  have hh : domainChartHandle c hc U hcU x ∈
      (Subtype.val : U → X) ⁻¹' frontier (range (chartHandle c hc)) := by
    rw [he,← hr]
    exact hx
  exact hh

include hattach in
/-- A real single index-two handle can now be added to the same original
embedding. The raw e, source reparametrization, extension, global deformation
and arbitrary-neighborhood control are all produced. The expanded chart and
its old fixed attaching collar remain explicit original geometric input. -/
theorem exists_actual_indexTwo_handle_step
    (D : Set U)
    (hD : ∀x,domainChartHandle c hc U hcU x ∈ D → x ∈ sourceBoundary2)
    (Q : TopologicalSpace.Opens C(U,X)) (hQ : (fixedGlobalInclusion U V).val ∈ Q) :
    ∃ (P : TopologicalSpace.Opens (FixedGlobalEmbeddings U V))
      (hi : fixedGlobalInclusion U V ∈ P) (Ψ : C(P × unitInterval,C(U,X))),
      (∀p,Ψ (p,0) = p.val.val) ∧
      (∀p t,Injective (Ψ (p,t))) ∧
      (∀p t x,x ∉ interior (range (domainChartHandle c hc U hcU)) →
        Ψ (p,t) x = p.val.val x) ∧
      (∀p t x,x ∈ D → Ψ (p,t) x = p.val.val x) ∧
      (∀p x,‖x.2.val‖ ≤ 1 → Ψ (p,1) (domainChartHandle c hc U hcU x) = chartHandle c hc x) ∧
      (∀t,Ψ (⟨fixedGlobalInclusion U V,hi⟩,t) = (fixedGlobalInclusion U V).val) ∧
      (∀p t,Ψ (p,t) ∈ Q) := by
  obtain ⟨P₀,hi₀,e,he,heincl⟩ := exists_raw_indexTwo_restriction c hc U hcU V hattach
    originalIndexTwoNeighborhood inclusion_mem_originalIndexTwoNeighborhood
  let h : C(P₀ × U,X) :=
    ⟨fun q => q.1.val.val q.2,
      continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  let μ : Space2 → X := fun y => c ((indexTwoBlockHomeomorph y).val)
  have hlocal (p : P₀) (x : Source2) :
      h (p,domainChartHandle c hc U hcU x) = μ ((e p).val.val x) := (he p x).symm
  obtain ⟨R,G,_,_,_,_,_,_,hGinj,hG0,hGout,hGD,_,hGcentral,hGincl⟩ :=
    exists_indexTwo_handle_addition h (fun p => p.val.property.1)
      (domainChartHandle c hc U hcU) (isClosedEmbedding_domainChartHandle c hc U hcU)
      (domainChartHandle_frontier c hc U hcU) μ e hlocal D hD
  let F : C(P₀ × unitInterval,C(U,X)) := G.curry
  let S : TopologicalSpace.Opens P₀ :=
    ⟨{p | MapsTo (F.curry p) univ Q},
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ Q.isOpen).preimage F.curry.continuous⟩
  have hF0 (p : P₀) : F (p,0) = p.val.val := by
    apply ContinuousMap.ext
    exact hG0 p
  have hFident (t : unitInterval) : F (⟨fixedGlobalInclusion U V,hi₀⟩,t) =
      (fixedGlobalInclusion U V).val := by
    apply ContinuousMap.ext
    exact (hGincl ⟨fixedGlobalInclusion U V,hi₀⟩ heincl t).2
  have hS : (⟨fixedGlobalInclusion U V,hi₀⟩ : P₀) ∈ S := by
    intro t _
    change F (_,t) ∈ Q
    rw [hFident]
    exact hQ
  let P : TopologicalSpace.Opens (FixedGlobalEmbeddings U V) :=
    ⟨Subtype.val '' (S : Set P₀),P₀.isOpenEmbedding'.isOpenMap _ S.isOpen⟩
  have hi : fixedGlobalInclusion U V ∈ P := ⟨⟨fixedGlobalInclusion U V,hi₀⟩,hS,rfl⟩
  have hsub : (P : Set (FixedGlobalEmbeddings U V)) ⊆ P₀ := by
    rintro p ⟨q,_,rfl⟩
    exact q.property
  let base : C(P,P₀) := ⟨fun p => ⟨p.val,hsub p.property⟩,continuous_subtype_val.subtype_mk _⟩
  let Ψ : C(P × unitInterval,C(U,X)) :=
    F.comp ⟨fun q => (base q.1,q.2),(base.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨P,hi,Ψ,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p
    exact hF0 (base p)
  · intro p t
    exact hGinj (base p) t
  · intro p t x hx
    exact hGout (base p) t x hx
  · intro p t x hx
    exact hGD (base p) t x hx
  · intro p x hx
    exact hGcentral (base p) x hx
  · intro t
    have hb : base ⟨fixedGlobalInclusion U V,hi⟩ = ⟨fixedGlobalInclusion U V,hi₀⟩ := rfl
    change F (base _,t) = _
    rw [hb,hFident]
  · intro p t
    obtain ⟨q,hq,hqp⟩ := p.property
    have hb : base p = q := Subtype.ext hqp.symm
    change F (base p,t) ∈ Q
    rw [hb]
    exact hq (mem_univ t)

end EdwardsKirbyFiniteGluing
