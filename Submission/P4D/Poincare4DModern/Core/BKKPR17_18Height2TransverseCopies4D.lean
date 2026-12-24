import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TMinus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled parallel punctured transverse gropes, constructed from the
actual height-two smooth model by the existing Fig. 17.2 operation.
The separated objects are their bodies and the local meridian discs,
not the top caps of different copies. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

private lemma torus_disjoint_bdy_transverseCopies
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    Disjoint (S.torusMap j '' modelPuncturedTorus4D) (Set.range b.map) := by
  rw [Set.disjoint_left]
  rintro _ hT ⟨q, rfl⟩
  have hq_punc : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j' => by
    by_contra hlt; push Not at hlt
    have h1 := punctureBall_norm_lt_quarter S.genus_pos j' hlt.le
    have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    linarith
  have hmem : b.map q ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_punc, rfl⟩, S.agrees_b q⟩, hT⟩
  rcases hmem with ⟨_, ⟨p, hp_seam, rfl⟩, hEqB⟩
  rw [← S.agrees_b q] at hEqB
  have hEqE := S.injOn_base ⟨p, punctureSeam_subset_puncturedDiscBase S.genus_pos j hp_seam, rfl⟩ ⟨q.1, hq_punc, rfl⟩ hEqB
  have huEq : (p.1 : Euc 2) = q.1.1 := congrArg (fun p0 : StandardHandle => (p0.1 : Euc 2)) (isEmbedding_handleToEuc4.injective hEqE)
  have h1 := punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp_seam)
  have h2 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [huEq] at h1; linarith

/-- The full framed image of a cap avoids a closed attaching seam if both
its open-base fibers and its attaching boundary avoid that seam. -/
private lemma cap_range_disjoint_of_open_and_boundary
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b) {Z : Set M}
    (hopen : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z)
    (hboundary : Disjoint (range b.map) Z) : Disjoint (range C.disc.framing) Z := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ hz
  by_cases hp : (p.1 : Euc2) ∈ OpenD2
  · exact Set.disjoint_left.mp hopen ⟨p,hp,rfl⟩ hz
  · have hpn : ‖(p.1 : Euc2)‖ = 1 := le_antisymm
      (mem_closedBall_zero_iff.mp p.1.2)
      (le_of_not_gt (fun h => hp (mem_ball_zero_iff.mpr h)))
    let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hpn⟩
    exact Set.disjoint_left.mp hboundary ⟨q,(C.disc.agrees_boundary q).symm⟩ hz

/-- The entire height-one child cap carrier is closed and misses that
child's attaching seam: interior fibers miss the parent, while the cap
boundaries lie on the child's own tori, away from its attaching seam. -/
private theorem heightTwo_childA_caps_disjoint_seam
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 2)
    (j : Fin G.stage.toThickened.genus) :
    Disjoint (SmoothModelGrope4D.capsCarrier (h := 1) (G.childA j)) (range (G.stage.toThickened.basisA j).map) := by
  let A : SmoothModelGrope4D (G.stage.toThickened.basisA j) 1 := G.childA j
  let B := G.stage.toThickened.basisA j
  have hBsub : range B.map ⊆ G.stage.toThickened.thickening := G.stage.toThickened.basisA_subset j
  have hAcapOpen : Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) A) (range B.map) :=
    (G.child_openCaps_disj_body (.inl j)).mono_right
      (hBsub.trans (subset_union_left.trans subset_union_left))
  change Disjoint (SmoothModelGrope4D.capsCarrier (h := 1) A) (range B.map)
  apply Disjoint.union_left
  · apply disjoint_iUnion_left.mpr
    intro l
    apply cap_range_disjoint_of_open_and_boundary (A.childA l)
    · exact hAcapOpen.mono_left ((subset_iUnion
        (fun q => SmoothModelGrope4D.openCapsCarrier (h := 0) (A.childA q)) l).trans subset_union_left)
    · exact (torus_disjoint_bdy_transverseCopies A.stage l).mono_left
        ((A.stage.basisA_subset_bdry l).trans sdiff_subset)
  · apply disjoint_iUnion_left.mpr
    intro l
    apply cap_range_disjoint_of_open_and_boundary (A.childB l)
    · exact hAcapOpen.mono_left ((subset_iUnion
        (fun q => SmoothModelGrope4D.openCapsCarrier (h := 0) (A.childB q)) l).trans subset_union_right)
    · exact (torus_disjoint_bdy_transverseCopies A.stage l).mono_left
        ((A.stage.basisB_subset_bdry l).trans sdiff_subset)

/-- For any specified root handle of a genuine height-two smooth grope,
construct the punctured transverse height-one grope of Fig. 17.2 and
arbitrarily many parallel body copies, with mutually disjoint local
meridian-disc framings, keeping every piece in the supplied neighborhood.
The theorem retains the precise meridian boundary and common mother of the
copies; the top cap carriers may still intersect one another. -/
theorem SmoothModelGrope4D.exists_heightTwo_transverse_copies
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 2) {N : Set M}
    (hGN : G.carrier ⊆ N) (hGint : G.carrier \ range b.map ⊆ interior N)
    (hNK : Disjoint N K) (j : Fin G.stage.toThickened.genus) (m : ℕ) :
    ∃ (α ρ : ℝ) (hα0 : 0 < α) (hα : α ≤ gropeShiftBound 1)
      (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4),
      let hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
      let b_link := linkAnnMeridBdry G.stage j hα0 hα16 hρ0 hρ
      let D₀ := linkAnnMeridCap G.stage j hα0 hα16 hρ0 hρ
      ∃ T₀ : SmoothModelGrope4D b_link 1,
        (SmoothModelGrope4D.bodyCarrier (h := 1) T₀) ⊆ N ∧
        (SmoothModelGrope4D.capsCarrier (h := 1) T₀) ⊆ (SmoothModelGrope4D.capsCarrier (h := 1) (G.childA j)) ∧
        (SmoothModelGrope4D.openCapsCarrier (h := 1) T₀) ⊆ (SmoothModelGrope4D.openCapsCarrier (h := 1) (G.childA j)) ∧
        range D₀.1.disc.framing ⊆ G.stage.torusMap j '' modelPuncturedTorus4D ∧
        ∃ (β : Fin m → ℝ) (s : ℝ) (hβ : ∀ i, |β i| ≤ gropeShiftBound 1)
          (hs0 : 0 < s) (hs32 : s ≤ 1 / 32)
          (T : ∀ i, SmoothModelGrope4D (b_link.subDisc
            (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32) 1)
          (D : ∀ i, SmoothCap4D (b_link.subDisc
            (((hβ i).trans (gropeShiftBound_le_200 1)).trans (by norm_num)) hs0 hs32)),
          (∀ i, (SmoothModelGrope4D.bodyCarrier (h := 1) (T i)) ⊆ (SmoothModelGrope4D.bodyCarrier (h := 1) T₀)) ∧
          (∀ i, (SmoothModelGrope4D.capsCarrier (h := 1) (T i)) ⊆ (SmoothModelGrope4D.capsCarrier (h := 1) T₀)) ∧
          (∀ i, (SmoothModelGrope4D.openCapsCarrier (h := 1) (T i)) ⊆ (SmoothModelGrope4D.openCapsCarrier (h := 1) T₀)) ∧
          (∀ i, range (D i).disc.framing ⊆ range D₀.1.disc.framing) ∧
          Pairwise (fun i i' => Disjoint (SmoothModelGrope4D.bodyCarrier (h := 1) (T i)) (SmoothModelGrope4D.bodyCarrier (h := 1) (T i'))) ∧
          Pairwise (fun i i' => Disjoint (range (D i).disc.framing) (range (D i').disc.framing)) ∧
          (∀ i, (SmoothModelGrope4D.carrier (h := 1) (T i)) ⊆ N) ∧
          (∀ i, range (D i).disc.framing ⊆ N) := by
  classical
  let S := G.stage
  let A : SmoothModelGrope4D (G.stage.toThickened.basisA j) 1 := G.childA j
  let B := S.toThickened.basisA j
  have hSbody : S.toThickened.thickening ⊆ G.bodyCarrier :=
    subset_union_left.trans subset_union_left
  have hA_body : (SmoothModelGrope4D.bodyCarrier (h := 1) A) ⊆ G.bodyCarrier :=
    (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (h := 1) (G.childA l)) j).trans
      (subset_union_right.trans subset_union_left)
  have hA_caps : (SmoothModelGrope4D.capsCarrier (h := 1) A) ⊆ G.capsCarrier :=
    (subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (h := 1) (G.childA l)) j).trans subset_union_left
  have hBsub : range B.map ⊆ S.toThickened.thickening := S.toThickened.basisA_subset j
  have hBtor : range B.map ⊆ S.torusMap j '' modelPuncturedTorus4D :=
    (S.basisA_subset_bdry j).trans sdiff_subset
  have hTorS : S.torusMap j '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun l => S.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right
  have hBint : range B.map ⊆ interior N := fun x hx => hGint
    ⟨(hBsub.trans (hSbody.trans subset_union_left)) hx,
      fun hx' => Set.disjoint_left.mp (torus_disjoint_bdy_transverseCopies S j) (hBtor hx) hx'⟩
  have hAopen : Disjoint (SmoothModelGrope4D.openCapsCarrier (h := 1) A) (S.toThickened.thickening ∪ (SmoothModelGrope4D.bodyCarrier (h := 1) A)) :=
    (G.child_openCaps_disj_body (.inl j)).mono_right (union_subset hSbody hA_body)
  have hAcapSep : Disjoint (SmoothModelGrope4D.capsCarrier (h := 1) A) (range B.map) := heightTwo_childA_caps_disjoint_seam G j
  have hAoc : (SmoothModelGrope4D.openCapsCarrier (h := 1) A) ⊆ (SmoothModelGrope4D.capsCarrier (h := 1) A) := by
    apply union_subset_union
    · exact iUnion_mono fun l => image_subset_range _ _
    · exact iUnion_mono fun l => image_subset_range _ _
  let V := interior N \ (SmoothModelGrope4D.capsCarrier (h := 1) A)
  have hVo : IsOpen V := isOpen_interior.sdiff (SmoothModelGrope4D.isCompact_capsCarrier (h := 1) A).isClosed
  have hVseam : range B.map ⊆ V := fun x hx =>
    ⟨hBint hx,fun h => Set.disjoint_left.mp hAcapSep h hx⟩
  have hVN : V ⊆ N := sdiff_subset.trans interior_subset
  have hVC : Disjoint V (SmoothModelGrope4D.openCapsCarrier (h := 1) A) := Set.disjoint_left.mpr fun x hx hy => hx.2 (hAoc hy)
  let α := gropeShiftBound 1 / 2
  have hα0 : 0 < α := by unfold α gropeShiftBound; positivity
  have hα : α ≤ gropeShiftBound 1 := by
    dsimp only [α]
    have hp : 0 < gropeShiftBound 1 := by unfold gropeShiftBound; positivity
    linarith
  have hα16 : α ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 1)).trans (by norm_num)
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  let ρ := Real.sin α / 8
  have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have hρ : ρ ≤ Real.sin α / 4 := by dsimp [ρ]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by dsimp [ρ]; have hh := Real.sin_le hα0.le; linarith
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  obtain ⟨T₀,hTbody,hTcaps,hTopen⟩ := puncturedSphereLikeGrope S j A
    (G.childA_inter_stage j) hAopen hα0 hα hρ0 hρ V hVo hVseam (hNK.mono_left hVN) hVC
  let D₀ := linkAnnMeridCap S j hα0 hα16 hρ0 hρ
  have hAnn : (S.torusMap j '' (modelLinkingAnnulus4D α ρ ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ⊆
      S.torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_, modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32 hz.1 hz.2.1 hz.2.2.2,rfl⟩
  have hTorN : S.torusMap j '' modelPuncturedTorus4D ⊆ N :=
    hTorS.trans (hSbody.trans (subset_union_left.trans hGN))
  have hT_N : (SmoothModelGrope4D.bodyCarrier (h := 1) T₀) ⊆ N := hTbody.trans
    (union_subset (union_subset (hAnn.trans hTorN)
      (hA_body.trans (subset_union_left.trans hGN))) hVN)
  have hDtor : range D₀.1.disc.framing ⊆ S.torusMap j '' modelPuncturedTorus4D := by
    rw [D₀.2.2.1]
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    let u : Euc2 := (euc4ToEuc2Prod z).1
    have hu1 : ‖u‖ - ‖torusAntiE0‖ ≤ ‖u - torusAntiE0‖ := norm_sub_norm_le _ _
    have hu2 : ‖torusAntiE0‖ - ‖u‖ ≤ ‖u - torusAntiE0‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    rw [norm_torusAntiE0] at hu1 hu2
    have hz1 : ‖u - torusAntiE0‖ ≤ 1 / 4 := hz.1
    exact ⟨_,modelLinkingAnnulus4D_mem_torus hαabs hρ0 hρ32
      (show 1 / 2 ≤ ‖u‖ by linarith) (show ‖u‖ ≤ 3 / 2 by linarith) hz.2,rfl⟩
  obtain ⟨β,s,hβ,hs0,hs32,T,D,hTB,hTC,hTO,hDR,hTPW,hDPW⟩ :=
    puncturedSphereLikeGrope_parallelCopies T₀ D₀.1 D₀.2.1 m
  refine ⟨α,ρ,hα0,hα,hρ0,hρ,T₀,hT_N,hTcaps,hTopen,hDtor,
    β,s,hβ,hs0,hs32,T,D,hTB,hTC,hTO,hDR,hTPW,hDPW,?_,?_⟩
  · intro i
    exact union_subset ((hTB i).trans hT_N)
      ((hTC i).trans (hTcaps.trans (hA_caps.trans (subset_union_right.trans hGN))))
  · intro i
    exact (hDR i).trans (hDtor.trans hTorN)

/-- Passage from the frozen height-two model's control carrier to the
recursive smooth model with which the genuine Fig. 17.2 operation works. -/
lemma SmoothModelHeight2Grope4D.toSmoothModelGrope2_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    (SmoothModelGrope4D.carrier (h := 2) G.toSmoothModelGrope2) ⊆ G.toEmbeddedCappedGrope4D.carrier := by
  let F : SmoothModelGrope4D b 2 := G.toSmoothModelGrope2
  have hstage {b' : FramedDiskBoundary M K} (S : SmoothModelGrope4D b' 1) :
      S.bodyCarrier ⊆ S.stage.toThickened.thickening := by
    exact union_subset (union_subset Subset.rfl (iUnion_subset S.stage.toThickened.basisA_subset))
      (iUnion_subset S.stage.toThickened.basisB_subset)
  have hS : F.stage.toThickened.thickening ⊆ G.toEmbeddedCappedGrope4D.carrier :=
    subset_union_left.trans subset_union_left
  have hA (j : Fin F.stage.toThickened.genus) :
      (SmoothModelGrope4D.bodyCarrier (h := 1) (F.childA j)) ⊆ G.toEmbeddedCappedGrope4D.carrier := by
    apply (hstage (F.childA j)).trans
    intro x hx
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,Or.inl (Or.inl hx)⟩))
  have hB (j : Fin F.stage.toThickened.genus) :
      (SmoothModelGrope4D.bodyCarrier (h := 1) (F.childB j)) ⊆ G.toEmbeddedCappedGrope4D.carrier := by
    apply (hstage (F.childB j)).trans
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨j,Or.inl (Or.inl hx)⟩)
  have hCA (j : Fin F.stage.toThickened.genus) :
      (SmoothModelGrope4D.capsCarrier (h := 1) (F.childA j)) ⊆ G.toEmbeddedCappedGrope4D.carrier := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hl⟩))⟩))
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,Or.inr (mem_iUnion.mpr ⟨l,hl⟩)⟩))
  have hCB (j : Fin F.stage.toThickened.genus) :
      (SmoothModelGrope4D.capsCarrier (h := 1) (F.childB j)) ⊆ G.toEmbeddedCappedGrope4D.carrier := by
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨j,Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hl⟩))⟩)
    · obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨j,Or.inr (mem_iUnion.mpr ⟨l,hl⟩)⟩)
  exact union_subset (union_subset (union_subset hS (iUnion_subset hA)) (iUnion_subset hB))
    (union_subset (iUnion_subset hCA) (iUnion_subset hCB))

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelGrope4D.exists_heightTwo_transverse_copies
#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.toSmoothModelGrope2_carrier_subset
