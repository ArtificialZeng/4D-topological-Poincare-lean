import ActualAntichainExpansionChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier.AntichainExpansion
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (PrototypeAmbient)
open ActualDepthDesign (continuous_stdPath)

variable {T : LevelTree} (E : AntichainExpansion T)

def closedDisk (r : ℝ) : Set Parameters :=
  E.collarChart '' ((Subtype.val : E.chartGuard → PrototypeAmbient) ⁻¹' rawRadialClosedDisk r)

def openDisk (r : ℝ) : Set Parameters :=
  E.collarChart '' ((Subtype.val : E.chartGuard → PrototypeAmbient) ⁻¹' rawRadialOpenDisk r)

theorem openDisk_open (r : ℝ) : IsOpen (E.openDisk r) :=
  E.collarChart_openEmbedding.isOpenMap _ ((rawRadialOpenDisk_open r).preimage continuous_subtype_val)

theorem closedDisk_compact (r : ℝ) (hr : rawRadialClosedDisk r ⊆ E.chartGuard) :
    IsCompact (E.closedDisk r) := by
  let f : rawRadialClosedDisk r → E.chartGuard := fun p => ⟨p.val,hr p.property⟩
  let : CompactSpace (rawRadialClosedDisk r) :=
    isCompact_iff_compactSpace.mp (rawRadialClosedDisk_compact r)
  have hc : Continuous (E.collarChart ∘ f) :=
    E.collarChart.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he : E.closedDisk r = range (E.collarChart ∘ f) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p.val,hp⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨f p,p.property,rfl⟩
  rw [he]
  exact isCompact_range hc

theorem closedDisk_subset_openDisk {r s : ℝ} (h : r < s) : E.closedDisk r ⊆ E.openDisk s := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,lt_of_le_of_lt hp h,rfl⟩

theorem mem_closedDisk_iff (p : E.chartGuard) (r : ℝ) :
    E.collarChart p ∈ E.closedDisk r ↔ ‖p.val.2‖ ≤ r := by
  constructor
  · rintro ⟨q,hq,he⟩
    rwa [← E.collarChart_openEmbedding.injective he]
  · exact fun h => ⟨p,h,rfl⟩

theorem mem_openDisk_iff (p : E.chartGuard) (r : ℝ) :
    E.collarChart p ∈ E.openDisk r ↔ ‖p.val.2‖ < r := by
  constructor
  · rintro ⟨q,hq,he⟩
    rwa [← E.collarChart_openEmbedding.injective he]
  · exact fun h => ⟨p,h,rfl⟩

theorem mem_frontier_iff (p : E.chartGuard) :
    E.collarChart p ∈ frontier E.tube ↔ ‖p.val.2‖ = 2 := by
  rw [frontier,E.tube_closed.closure_eq,mem_sdiff,E.collarChart_tube_iff,
    E.collarChart_tubeInterior_iff,not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

theorem closedDisk_two : E.closedDisk 2 = E.tube := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (E.collarChart_tube_iff p).mpr hp
  · intro hx
    obtain ⟨p,rfl⟩ := E.tube_subset_collarChart_range hx
    exact ⟨p,(E.collarChart_tube_iff p).mp hx,rfl⟩

def internalTubes : Set Parameters :=
  ⋃ j, portChildTube T (E.depth+1) E.vertex j

theorem internalTubes_compact : IsCompact E.internalTubes := by
  apply isCompact_iUnion
  intro j
  exact isCompact_range (continuous_stdPath T (E.depth+1+1) (portChild T (E.depth+1) E.vertex j))

theorem internalTubes_subset_interior : E.internalTubes ⊆ interior E.tube := by
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact portChildTube_subset_parent T (E.depth+1) E.vertex j hj

/-- One uniform strict inner margin above every complete closed child disk.
The empty family is included. -/
theorem exists_rawInnerRadius :
    ∃ r : ℝ, 0 < r ∧ r < 2 ∧ E.internalTubes ⊆ E.openDisk r := by
  by_cases h : E.internalTubes.Nonempty
  · let A := E.internalTubes
    let c := E.collarChart
    let e := E.collarChart_openEmbedding.isEmbedding.toHomeomorph
    let f : A → range c := fun x => ⟨x.val,E.tube_subset_collarChart_range
      (interior_subset (E.internalTubes_subset_interior x.property))⟩
    let g : A → E.chartGuard := e.symm ∘ f
    have hg : Continuous g := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hread (x : A) : c (g x) = x.val :=
      congrArg Subtype.val (e.apply_symm_apply (f x))
    let ρ : A → ℝ := fun x => ‖(g x).val.2‖
    have hρ : Continuous ρ := (continuous_snd.comp (continuous_subtype_val.comp hg)).norm
    have hlt (x : A) : ρ x < 2 := by
      apply (E.collarChart_tubeInterior_iff (g x)).mp
      change c (g x) ∈ interior E.tube
      rw [hread]
      exact E.internalTubes_subset_interior x.property
    let : CompactSpace A := isCompact_iff_compactSpace.mp E.internalTubes_compact
    obtain ⟨a,ha⟩ := h
    have hne : (univ : Set A).Nonempty := ⟨⟨a,ha⟩,mem_univ _⟩
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn hne hρ.continuousOn
    let r := (ρ x + 2) / 2
    have hrpos : 0 < r := by dsimp [r]; linarith [norm_nonneg (g x).val.2]
    have hrlt : r < 2 := by dsimp [r]; linarith [hlt x]
    refine ⟨r,hrpos,hrlt,?_⟩
    intro y hy
    let z : A := ⟨y,hy⟩
    refine ⟨g z,?_,hread z⟩
    change ρ z < r
    have hz : ρ z ≤ ρ x := hx (mem_univ z)
    dsimp [r]
    linarith [hlt x]
  · refine ⟨1,by norm_num,by norm_num,?_⟩
    exact fun x hx => False.elim (h ⟨x,hx⟩)

structure RadialWindow where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_lt : lower < 2
  upper_lt : 2 < upper
  upper_inside : rawRadialClosedDisk upper ⊆ E.chartGuard
  children_inside : E.internalTubes ⊆ E.openDisk lower

theorem exists_radialWindow : Nonempty E.RadialWindow := by
  obtain ⟨lower,hpos,hlo,hchildren⟩ := E.exists_rawInnerRadius
  obtain ⟨upper,hup,hchart⟩ := exists_larger_rawRadialClosedDisk_subset
    E.chartGuard_open E.rawClosedTwo_subset_guard
  exact ⟨⟨lower,upper,hpos,hlo,hup,hchart,hchildren⟩⟩

theorem lower_inside (W : E.RadialWindow) : rawRadialClosedDisk W.lower ⊆ E.chartGuard :=
  fun _ h => W.upper_inside (le_trans h (le_trans W.lower_lt.le W.upper_lt.le))

theorem collar_avoids_children (W : E.RadialWindow) (p : E.chartGuard) (h : W.lower ≤ ‖p.val.2‖) :
    E.collarChart p ∉ E.internalTubes := by
  intro hp
  exact (not_lt_of_ge h) ((E.mem_openDisk_iff p W.lower).mp (W.children_inside hp))

theorem collar_in_prefix_iff (p : E.chartGuard) :
    E.collarChart p ∈ E.oldShell ↔ 2 ≤ ‖p.val.2‖ := by
  constructor
  · intro hp
    apply le_of_not_gt
    intro h
    exact hp.2 (mem_iUnion.mpr ⟨E.address,mem_iUnion.mpr ⟨E.selected,
      (E.collarChart_tubeInterior_iff p).mpr h⟩⟩)
  · intro hp
    have hg := E.collarChart_inside p
    refine ⟨interior_subset hg.1,?_⟩
    intro h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    obtain ⟨haL,haX⟩ := mem_iUnion.mp ha
    by_cases he : a = E.address
    · subst a
      exact not_lt_of_ge hp ((E.collarChart_tubeInterior_iff p).mp haX)
    · exact hg.2 (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨haL,mem_iUnion.mpr ⟨he,interior_subset haX⟩⟩⟩)

theorem collar_in_total_of_lower (W : E.RadialWindow) (p : E.chartGuard) (h : W.lower ≤ ‖p.val.2‖) :
    E.collarChart p ∈ E.total := by
  by_cases hr : 2 ≤ ‖p.val.2‖
  · exact Or.inl ((E.collar_in_prefix_iff p).mpr hr)
  · refine Or.inr ⟨(E.collarChart_tube_iff p).mpr (lt_of_not_ge hr).le,?_⟩
    intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact E.collar_avoids_children W p h (mem_iUnion.mpr ⟨j,interior_subset hj⟩)

theorem total_avoids_child_interiors {x : Parameters} (hx : x ∈ E.total) :
    x ∉ ⋃ j, interior (portChildTube T (E.depth+1) E.vertex j) := by
  rcases hx with hx | hx
  · intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hx.2 (mem_iUnion.mpr ⟨E.address,mem_iUnion.mpr ⟨E.selected,
      E.internalTubes_subset_interior (mem_iUnion.mpr ⟨j,interior_subset hj⟩)⟩⟩)
  · exact hx.2

end Poincare4D.ActualFrontier.AntichainExpansion
