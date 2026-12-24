import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_NormalExit4D
import Submission.P4D.Poincare4DModern.Core.OAIV3RegularLatitudeProducer4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Clearance actually available from the full V3 geometry and the
transverse-copy factory. It separates the meridional guide frames from
every dual frame and the copy open caps from every old body. It does
not make the whole transverse-copy stage exterior to the old body. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

section Geometry
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

theorem sepHeight2_childA_caps_subset_original
    (G : SmoothModelHeight2Grope4D b) (j : Fin G.stage1.toThickened.genus) :
    SmoothModelGrope4D.capsCarrier (h := 1) (G.toSmoothModelGrope2.childA j) ⊆
      G.toEmbeddedCappedGrope4D.capsCarrier := by
  intro x hx
  change x ∈ (⋃ i, range (G.capAA j i).framing) ∪ (⋃ i, range (G.capAB j i).framing) at hx
  rcases hx with h|h
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact height2CapDisc_range_subset_caps G ⟨.inl j,.inl i⟩ hi
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact height2CapDisc_range_subset_caps G ⟨.inl j,.inr i⟩ hi

theorem sepHeight2_childA_openCaps_disjoint_originalBody
    (G : SmoothModelHeight2Grope4D b) (j : Fin G.stage1.toThickened.genus) :
    Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) (G.toSmoothModelGrope2.childA j))
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
  change Disjoint
    ((⋃ i, (G.capAA j i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
     (⋃ i, (G.capAB j i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    G.toEmbeddedCappedGrope4D.bodyCarrier
  exact Disjoint.union_left
    (disjoint_iUnion_left.mpr fun i => height2CapDisc_open_avoids_body G ⟨.inl j,.inl i⟩)
    (disjoint_iUnion_left.mpr fun i => height2CapDisc_open_avoids_body G ⟨.inl j,.inr i⟩)

end Geometry

section V3
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Every dual frame misses every root torus. For the diagonal dual,
outside its patch this follows from old-body clearance; inside the
patch the actual product coordinates are strictly off all punctures. -/
theorem sepV3_rootTorus_disjoint_dual
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k l : OG.κ)
    (j : Fin (G_W k).stage1.toThickened.genus) :
    Disjoint ((G_W k).stage1.torusMap j '' modelPuncturedTorus4D)
      (range (Q.dual l).framing) := by
  by_cases hkl : k = l
  · subst l
    let S := (G_W k).stage1
    rw [Set.disjoint_left]
    rintro x hx ⟨p,hp⟩
    by_cases h : p.1 ∈ range (Q.patch k)
    · obtain ⟨u,hu⟩ := h
      have he : x = S.baseMap (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • p.2.1,u.1)) := by
        rw [← hp,← Q.product_patch k u p.2,hu]
      let a := Q.hitBase k + Q.patchRadius k • p.2.1
      have ha := Q.patchBase_strict k p.2
      let w : StandardHandle := (⟨a,mem_closedBall_zero_iff.mpr ha.1.le⟩,u)
      have hw : w ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun i =>
        (ha.2 i).le
      have hmem : x ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨_,⟨w,hw,rfl⟩,he.symm⟩,hx⟩
      rw [S.base_inter_torus j] at hmem
      obtain ⟨_,⟨q,hq,rfl⟩,hqeq⟩ := hmem
      have hEq := S.injOn_base
        ⟨q,punctureSeam_subset_puncturedDiscBase S.genus_pos j hq,rfl⟩
        ⟨w,hw,rfl⟩ (hqeq.trans he)
      have hqw := isEmbedding_handleToEuc4.injective hEq
      subst q
      exact (ne_of_lt (ha.2 j)) hq.symm
    · exact Set.disjoint_left.mp (Q.dual_outside_patch_clear k)
        ⟨p,h,hp⟩ (sepHeight2_rootTorus_subset_body (G_W k) j hx)
  · exact ((Q.dual_foreign_body_clear l k (fun h => hkl h.symm)).symm).mono_left
      (sepHeight2_rootTorus_subset_body (G_W k) j)

/-- Exact factory output showing all positive clearances available
directly from the V3 handoff. The guide seams are nevertheless inside
the old root body, and no disjointness of different copies' caps is
asserted. -/
theorem sepV3_factory_caps_and_guides_clear
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hCross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (k : OG.κ) (N : Set M)
    (hFactory : HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 N)
    (j : Fin (G_W k).stage1.toThickened.genus) (m : ℕ) :
    ∃ (b_par : Fin m → FramedDiskBoundary M OG.obstacleW)
      (T : ∀ i, SmoothModelGrope4D (b_par i) 1)
      (D : ∀ i, SmoothCap4D (b_par i)),
      Pairwise (fun i l => Disjoint (SmoothModelGrope4D.bodyCarrier (h := 1) (T i))
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T l))) ∧
      Pairwise (fun i l => Disjoint (range (D i).disc.framing) (range (D l).disc.framing)) ∧
      (∀ i, SmoothModelGrope4D.carrier (h := 1) (T i) ⊆ N) ∧
      (∀ i, range (D i).disc.framing ⊆ N) ∧
      (∀ i l, Disjoint (range (D i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ i l, Disjoint (SmoothModelGrope4D.capsCarrier (h := 1) (T i))
        (range (Q.dual l).framing)) ∧
      (∀ i l, Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) (T i))
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ i, range (b_par i).map ⊆ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) := by
  let G := G_W k
  obtain ⟨α,ρ,hα0,hα,hρ0,hρ,T₀,_hTB,hTC,hTO,hD₀,
    β,s,hβ,hs0,hs32,T,D,_hBody,hCaps,hOpen,hD,hTpw,hDpw,hTN,hDN⟩ :=
    hFactory j m
  let hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
  let b_link := linkAnnMeridBdry G.stage1 j hα0 hα16 hρ0 hρ
  let D₀ := linkAnnMeridCap G.stage1 j hα0 hα16 hρ0 hρ
  let b_par (i : Fin m) := b_link.subDisc
    (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32
  have hSub (i : Fin m) : SmoothModelGrope4D.capsCarrier (h := 1) (T i) ⊆
      G.toEmbeddedCappedGrope4D.capsCarrier :=
    (hCaps i).trans (hTC.trans (sepHeight2_childA_caps_subset_original G j))
  have hOC (i : Fin m) : SmoothModelGrope4D.openCapsCarrier (h := 1) (T i) ⊆
      SmoothModelGrope4D.capsCarrier (h := 1) (T i) :=
    union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
      (iUnion_mono fun _ => image_subset_range _ _)
  refine ⟨b_par,T,D,hTpw,hDpw,hTN,hDN,?_,?_,?_,?_⟩
  · intro i l
    exact (sepV3_rootTorus_disjoint_dual Q k l j).mono_left ((hD i).trans hD₀)
  · intro i l
    exact (Q.dual_caps_clear l k).symm.mono_left (hSub i)
  · intro i l
    by_cases h : k = l
    · subst l
      exact (sepHeight2_childA_openCaps_disjoint_originalBody G j).mono_left ((hOpen i).trans hTO)
    · exact (hCross k l h).mono_left ((hOC i).trans (hSub i))
  · intro i
    exact (sepHeight2_factoryGuide_boundary_in_body G j D₀.1 (D i) hD₀ (hD i)).2

/-- The actual open-cap parts of every finite transverse copy can
be kept inside the fully protected surgery region. Its meridional
attaching seam, by contrast, is still in the excluded old body.
Thus the obstacle is specifically the exit and gluing, not the
availability of copy top-cap material. -/
theorem sepV3_factory_openCaps_in_surgeryOpen
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hNdisj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hNsmall : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNouter : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (hNother : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (hCross : ∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (k : OG.κ) (N : Set M) (hNsub : N ⊆ N₀ k)
    (hFactory : HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 N)
    (j : Fin (G_W k).stage1.toThickened.genus) (m : ℕ) :
    ∃ (b_par : Fin m → FramedDiskBoundary M OG.obstacleW)
      (T : ∀ i, SmoothModelGrope4D (b_par i) 1)
      (D : ∀ i, SmoothCap4D (b_par i)),
      Pairwise (fun i l => Disjoint (SmoothModelGrope4D.bodyCarrier (h := 1) (T i))
        (SmoothModelGrope4D.bodyCarrier (h := 1) (T l))) ∧
      Pairwise (fun i l => Disjoint (range (D i).disc.framing) (range (D l).disc.framing)) ∧
      (∀ i, SmoothModelGrope4D.openCapsCarrier (h := 1) (T i) ⊆ sepSurgeryOpen Q k) ∧
      (∀ i l, Disjoint (range (D i).disc.framing) (range (Q.dual l).framing)) ∧
      (∀ i, range (b_par i).map ⊆ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) := by
  obtain ⟨b_par,T,D,hTpw,hDpw,hTN,_hDN,hDD,hCD,hCB,hSeam⟩ :=
    sepV3_factory_caps_and_guides_clear Q hCross k N hFactory j m
  refine ⟨b_par,T,D,hTpw,hDpw,?_,hDD,hSeam⟩
  intro i x hx
  have hOC : SmoothModelGrope4D.openCapsCarrier (h := 1) (T i) ⊆
      SmoothModelGrope4D.capsCarrier (h := 1) (T i) :=
    union_subset_union (iUnion_mono fun _ => image_subset_range _ _)
      (iUnion_mono fun _ => image_subset_range _ _)
  have hxN : x ∈ N₀ k := hNsub (hTN i (Or.inr (hOC hx)))
  have hNoSeam : x ∉ range (OG.b_W k).map := by
    intro h
    exact Set.disjoint_left.mp (hCB i k) hx
      (((G_W k).stage1.toThickened.bdry_subset.trans
        (subset_union_left.trans subset_union_left)) h)
  have hb : N₀ k ⊆ r ⁻¹' sepShellBand δ_out (sepGropeShell OG k) :=
    small_set_subset_sepShellBand (hNsmall k) (hGW k (sepGropeAnchor_mem_carrier G_W k))
  refine ⟨⟨hb hxN,grope_nhd_sdiff_seam_subset_exterior OG N₀ hNdisj hNouter hNother k
    ⟨hxN,hNoSeam⟩⟩,?_⟩
  rintro (h|h)
  · obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hCB i l) hx hl
  · obtain ⟨l,hl⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hCD i l) (hOC hx) hl

end V3
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.sepHeight2_childA_caps_subset_original
#print axioms Poincare4DModern.Core.sepHeight2_childA_openCaps_disjoint_originalBody
#print axioms Poincare4DModern.Core.sepV3_rootTorus_disjoint_dual
#print axioms Poincare4DModern.Core.sepV3_factory_caps_and_guides_clear

#print axioms Poincare4DModern.Core.sepV3_factory_openCaps_in_surgeryOpen
