import B4XRelative
import GPLRow3FaceRim
import GPLRow3ResidentFace
import GPLRow3ResidentChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.Row4Design.B4X
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open PlacementContractR3
open Thm51Rows34 Thm51Rows34.R2
open CassonDesignRealization.ArbitraryTree
  (region nodeEmbedding region_layer_cover region_nested disjoint_regions nodeBlock node_overlap block)

private theorem stage_or_depthTwo (Q : LevelTree) (x : Handle Q) :
    x ∈ stageSet Q 2 ∨ x ∈ ⋃ w : Vertex Q 2, region Q 2 w := by
  have hx : x ∈ region Q 0 (rootVertex Q) := ⟨x,rfl⟩
  rw [region_layer_cover] at hx
  rcases hx with ⟨p,rfl⟩ | hx
  · exact Or.inl (blockIn Q 2 0 (by decide) (rootVertex Q) p).property
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  let v := (Q.children 0).symm ⟨rootVertex Q,k⟩
  change x ∈ region Q 1 v at hk
  rw [region_layer_cover] at hk
  rcases hk with ⟨p,rfl⟩ | hk
  · exact Or.inl (blockIn Q 2 1 one_le_two v p).property
  obtain ⟨j,hj⟩ := mem_iUnion.mp hk
  exact Or.inr (mem_iUnion.mpr ⟨(Q.children 1).symm ⟨v,j⟩,hj⟩)

private theorem misses_depthTwo (Q : LevelTree) (v : Vertex Q 1) (p : Block (Q.sign 1 v))
    (hout : ∀ (count : Fin (Q.kinkCount 1 v) → ℕ) (j : Fin (Q.kinkCount 1 v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 v) count j)) :
    nodeBlock Q 1 v p ∉ ⋃ w : Vertex Q 2, region Q 2 w := by
  intro hp
  obtain ⟨w,hw⟩ := mem_iUnion.mp hp
  by_cases hv : v = (Q.children 1 w).1
  · subst v
    exact hout _ (Q.children 1 w).2 ((node_overlap Q 1 w p).mp hw)
  · exact Set.disjoint_left.mp (disjoint_regions Q 1 hv)
      ⟨block (Q.sign 1 v) p,rfl⟩ (region_nested Q 1 w hw)

private theorem root_interior_of_misses_depthTwo (Q : LevelTree) (x : Handle Q)
    (hx : x ∉ ⋃ w : Vertex Q 2, region Q 2 w) :
    x ∈ interior (stageSet Q 2) := by
  have hc : IsClosed (⋃ w : Vertex Q 2, region Q 2 w) :=
    isClosed_iUnion_of_finite fun w => (isCompact_range (nodeEmbedding Q 2 w).continuous).isClosed
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hx)
    (fun y hy => (stage_or_depthTwo Q y).resolve_right hy)

private theorem port_nonempty (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    Nonempty (PortIndex Q 1) := by
  let v := (Q.children 0).symm ⟨rootVertex Q,⟨0,hQ 0 (by decide) (rootVertex Q)⟩⟩
  exact ⟨⟨v,⟨0,hQ 1 one_le_two v⟩⟩⟩

/-- The forced depth-one torus has a resident rim point in the root-handle
boundary. It is outside all depth-two caps, so the root and finite-stage
topologies agree near it. The everywhere regular torus field cannot hold. -/
theorem row3Geometry_isEmpty_of_lowNonterminal (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    IsEmpty (Row3Geometry Q) := by
  constructor
  intro E
  obtain ⟨a⟩ := port_nonempty Q hQ
  let w : S1 := one
  obtain ⟨u,hout⟩ := row3Rim_exists_misses_attach (Q.sign 1 a.1) a.2 w
  have hin := row3Rim_not_blockOutside (Q.sign 1 a.1) a.2 u w
  have hres := row3Rim_resident_of_misses_seams a u w hin hout
  obtain ⟨R⟩ := r2_row3OutputTarget_holds Q hQ
  let x := E.torus a (u,w)
  have hread : row3InwardStripMap Q a (row3StripTorusPoint u w) = x := by
    rw [row3InwardStrip_torus_read R a u w]
    exact Subtype.ext ((R.torus_eq _ _ _).trans (E.torus_eq _ _).symm)
  have hval : intoRoot Q x = nodeBlock Q 1 a.1
      (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
        (torusPatch (Q.sign 1 a.1 a.2) (u,w))) := by
    exact congrArg Subtype.val (E.torus_eq a (u,w))
  have hx : intoRoot Q x ∈ rootOpenComplement Q := by
    refine ⟨root_interior_of_misses_depthTwo Q _ (hval ▸ misses_depthTwo Q a.1 _ hout),?_⟩
    rintro ⟨y,hy,he⟩
    exact x.property ((Subtype.ext he : y = x.val) ▸ hy)
  have hregular : (u,w) ∈ (E.torus_immersion a).source.regular := by
    rw [E.torus_regular]
    exact mem_univ _
  have hxreg : intoRoot Q x ∈ E.charts.regular :=
    (E.torus_immersion a).image_regular (u,w) hregular
  let c := E.charts.chart (intoRoot Q x)
  let hne : Nonempty (rootOpenComplement Q) := ⟨⟨intoRoot Q x,hx⟩⟩
  have hc : intoRoot Q x ∈ c.source := E.charts.mem_source _ hxreg
  have hxChart : x ∈ (relativeChart Q hne c).symm.target :=
    relativeChart_mem_source Q hne c x hx hc
  exact row3Rim_no_open_chart_of_resident a u w hres (relativeChart Q hne c).symm
    (hread.symm ▸ hxChart)

/-- The original, hypothesis-free B4b statement, with its frozen type. -/
theorem geometricDualNegligibleTarget_holds : geometricDualNegligibleTarget := by
  intro Q hQ E M
  exact ((row3Geometry_isEmpty_of_lowNonterminal Q hQ).false E).elim

end Poincare4D.Row4Design.B4X
