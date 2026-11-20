import A9XRepairContract
import B4XRelative
import GPLRow3ResidentFace
import GPLRow3FaceRim
import GPLRow3ResidentChart

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design.B4X (intoRoot rootOpenComplement relativeChart relativeChart_mem_source)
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

private theorem outside_depthTwo {Q : LevelTree} (v : Vertex Q 1) (p : Block (Q.sign 1 v))
    (ho : ∀ (count : Fin (Q.kinkCount 1 v) → ℕ) (j : Fin (Q.kinkCount 1 v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 v) count j)) :
    nodeBlock Q 1 v p ∉ ⋃ w : Vertex Q 2, region Q 2 w := by
  intro hp
  obtain ⟨w,hw⟩ := mem_iUnion.mp hp
  by_cases hv : v = (Q.children 1 w).1
  · subst v
    exact ho _ (Q.children 1 w).2 ((node_overlap Q 1 w p).mp hw)
  · exact Set.disjoint_left.mp (disjoint_regions Q 1 hv)
      ⟨block (Q.sign 1 v) p,rfl⟩ (region_nested Q 1 w hw)

private theorem interior_stage_of_outside_depthTwo {Q : LevelTree} {x : Handle Q}
    (h : x ∉ ⋃ w : Vertex Q 2, region Q 2 w) : x ∈ interior (stageSet Q 2) := by
  have hc : IsClosed (⋃ w : Vertex Q 2, region Q 2 w) :=
    isClosed_iUnion_of_finite fun w => (isCompact_range (nodeEmbedding Q 2 w).continuous).isClosed
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (hc.isOpen_compl.mem_nhds h)
    (fun y hy => (stage_or_depthTwo Q y).resolve_right hy)

/-- The no-open-chart obstruction in the containing handle already follows
from one actual marked torus and its Row 3 read. No geometry record is used. -/
theorem rootRim_no_open_chart {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1, ∀ c : OpenPartialHomeomorph (Handle Q) FourSpace,
      intoRoot Q (R.torus a.1 a.2 (u,w)) ∉ c.source := by
  obtain ⟨u,ho⟩ := row3Rim_exists_misses_attach (Q.sign 1 a.1) a.2 w
  have hi := row3Rim_not_blockOutside (Q.sign 1 a.1) a.2 u w
  have hres := row3Rim_resident_of_misses_seams a u w hi ho
  let x := R.torus a.1 a.2 (u,w)
  have hread := row3InwardStrip_torus_read R a u w
  have hval : intoRoot Q x = nodeBlock Q 1 a.1
      (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
        (torusPatch (Q.sign 1 a.1 a.2) (u,w))) := by
    exact congrArg Subtype.val (R.torus_eq a.1 a.2 (u,w))
  have hx : intoRoot Q x ∈ rootOpenComplement Q := by
    refine ⟨interior_stage_of_outside_depthTwo (hval ▸ outside_depthTwo a.1 _ ho),?_⟩
    rintro ⟨y,hy,he⟩
    exact x.property ((Subtype.ext he : y = x.val) ▸ hy)
  refine ⟨u,?_⟩
  intro c hc
  let hn : Nonempty (rootOpenComplement Q) := ⟨⟨intoRoot Q x,hx⟩⟩
  exact row3Rim_no_open_chart_of_resident a u w hres (relativeChart Q hn c).symm
    (hread.symm ▸ relativeChart_mem_source Q hn c x hx hc)

/-- Any instance of the frozen universal bridge has an empty index set
of compression spheres, even away from the pinned positive-depth slice. -/
theorem frozen_bridge_no_ports {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q) :
    IsEmpty (PortIndex Q 1) := by
  constructor
  intro a
  obtain ⟨u,hu⟩ := rootRim_no_open_chart R a 1
  let x := E.torus a (u,1)
  have htorus : x = R.torus a.1 a.2 (u,1) :=
    Subtype.ext ((E.torus_eq _ _).trans (R.torus_eq _ _ _).symm)
  have hr : (u,(1 : S1)) ∈ (E.torus_immersion a).source.regular := by
    rw [E.torus_regular]
    exact mem_univ _
  have hx : intoRoot Q x ∈ E.charts.regular := (E.torus_immersion a).image_regular (u,1) hr
  have hc := E.charts.mem_source (intoRoot Q x) hx
  exact hu _ (htorus ▸ hc)

/-- Even after discarding the impossible torus-immersion field, preserving
the exact marked side forbids a full-regular Euclidean sphere atlas in Handle Q. -/
theorem markedSphere_no_fullRegular {Q : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (a : PortIndex Q 1)
    (C : OrientedCharts FourSpace (Handle Q)) {f : C(CylinderSphere,Complement Q)}
    (hrel : (R.compression a.1 a.2).sphere.HomotopyRel f (TorusCompression.piece true)) :
    ¬ ∃ S : ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C) f,
      S.source.regular = univ := by
  rintro ⟨S,hS⟩
  let w := (R.compression a.1 a.2).phase
  obtain ⟨u,hu⟩ := rootRim_no_open_chart R a w
  let p := compressionMeridian u false 0
  have hp : p ∈ TorusCompression.piece true := compressionMeridian_side u false le_rfl
  have hval : f p = R.torus a.1 a.2 (u,w) := by
    calc
      f p = (R.compression a.1 a.2).sphere p :=
        (hrel.map_one_left p).symm.trans (hrel.prop' 1 p hp)
      _ = _ := by
        unfold p
        rw [compressionMeridian_torus _ _ _ le_rfl (by norm_num)]
        change R.torus a.1 a.2 (u,compressionPhase w (-0 / 2)) = _
        simp [compressionPhase]
  have hreg : p ∈ S.source.regular := by rw [hS]; exact mem_univ _
  have hx : intoRoot Q (f p) ∈ C.regular := S.image_regular p hreg
  exact hu _ (hval ▸ C.mem_source _ hx)

end Poincare4D.A9X
